import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s16161 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1071957875511640072) (lf 155653) (lf 155653)) (lf 855785096552530070) (lf 131407143526599) (lf 1026930672914726952)) (node (node (lf 1812127763) (lf 936849888300892192) (lf 1812127763) (lf 1812127763)) (lf 97926090784102505085681668) (lf 2105533) (lf 7822320307239519846454)) (node (lf 18143888236557) (lf 44535388921869) (lf 3162443) (lf 9150593983432754987092)) (node (lf 26940786663461) (lf 66526963769369) (lf 1053965468308340760) (lf 134701315194918))) (node (node (node (lf 4630618117) (lf 828755799320117260) (lf 4630618117) (lf 4630618117)) (lf 102816351084699) (lf 827433) (lf 1117015860944044072)) (node (node (lf 117108257235091) (lf 828759099599880230) (lf 117108257235091) (lf 117108257235091)) (lf 7822338331541218279556) (lf 2105593) (lf 1008922877246570580)) (node (lf 2214846487) (lf 5302214727) (lf 3457393) (lf 9150621011627589025888)) (node (lf 128654404575394) (lf 15101305051) (lf 900822190525055004) (lf 1507416))) (node (node (node (lf 9740205152082650513412) (lf 6494019607249497178132) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 12953575607) (lf 15906726117) (lf 1117012565899018284)) (node (node (lf 12282175639) (lf 114361558040656) (lf 12282175639) (lf 12282175639)) (lf 44535120453641) (lf 3162383) (lf 9150539929242110165056)) (node (lf 2617548835) (lf 1728659) (lf 864774695634141208) (lf 1103478675124649996)) (node (lf 8707709976289488486540) (lf 1585320401457315920) (lf 8412724189696705167388) (lf 7674476113383164837896))) (node (node (node (lf 112710479093893) (lf 101165136805910) (lf 112710479093893) (lf 112710479093893)) (lf 4765294659) (lf 2007219) (lf 1035937872303685684)) (node (lf 101715631349897) (lf 110514207752328) (lf 3522869) (lf 1053965471529566280)) (node (lf 125905692565667) (lf 14967005335) (lf 1035930179077980184) (lf 1103490770289606676)) (node (lf 12550824099) (lf 15772442787) (lf 15703900200) (lf 6493992579054663139336)))) (node (node (node (node (lf 1335429) (lf 882780299661443080) (lf 1335429) (lf 1335429)) (lf 106115288719513) (lf 130857387704518) (lf 119860995194920)) (node (node (lf 14161191059) (lf 936836689329520672) (lf 14161191059) (lf 14161191059)) (lf 117111747289283) (lf 1941725) (lf 119859653853248)) (node (lf 1279038238836817932) (lf 114912724082885) (lf 3391829) (lf 1053968770869805140)) (node (lf 3288670247) (lf 122610379350219) (lf 1117021360649863192) (lf 1103492971191943216))) (node (node (node (lf 10000375941) (lf 792710506137124876) (lf 10000375941) (lf 10000375941)) (lf 846779546229620890) (lf 598057) (lf 128658296324136)) (node (node (lf 117108525670533) (lf 828759099868315690) (lf 117108525670533) (lf 117108525670533)) (lf 12027628456416746422278) (lf 17248821441) (lf 125358956822628)) (node (lf 1318945) (lf 6510223433) (lf 3424633) (lf 1117021365884354662)) (node (lf 26941055131661) (lf 15101305045) (lf 8412580074508629049372) (lf 134703462678598))) (node (node (node (lf 106507) (lf 101165002588180) (lf 106507) (lf 106507)) (lf 35738356162593) (lf 15906676909) (lf 1117021361992040492)) (node (lf 18143619768329) (lf 5973286981) (lf 3391773) (lf 9150593972437638709312)) (node (lf 12013838499) (lf 48933972254741) (lf 1026904284635398168) (lf 1103490769752735756)) (node (lf 4228243495) (lf 1013431976714698912) (lf 1053967667600064540) (lf 828744803935240200))) (node (node (node (lf 9961593105864873558022) (lf 936849887898239002) (lf 9961593105864873558022) (lf 9961593105864873558022)) (lf 13624713411) (lf 134155586912434) (lf 1035944469373550644)) (node (lf 828750302635278472) (lf 12175202411205714526218) (lf 3350935) (lf 9150620998433449492552)) (node (lf 125355399856260) (lf 14899888278) (lf 9150449835259330035736) (lf 96767761055776)) (node (lf 20669964308) (lf 195719848296484) (lf 116560715481128) (lf 8781388844198808289288)))) (node (node (node (node (lf 1597603) (lf 7453151215494289850380) (lf 1597603) (lf 1597603)) (lf 105565532897432) (lf 843877) (lf 1117009263874179112)) (node (node (lf 14161240211) (lf 8781397866791225835556) (lf 14161240211) (lf 14161240211)) (lf 125907840344261) (lf 17248936159) (lf 119860190724168)) (node (lf 121506572230805) (lf 114912724033677) (lf 3408225) (lf 1035953273251348580)) (node (lf 2751766537) (lf 122610245066907) (lf 1026906483658653724) (lf 1103512762401538096))) (node (node (node (lf 13221666949) (lf 936849886958714892) (lf 13221666949) (lf 13221666949)) (lf 12685107357) (lf 131407411962027) (lf 7379517379178834346028)) (node (node (lf 954848892909928580) (lf 882806693846089776) (lf 954848892909928580) (lf 954848892909928580)) (lf 127007083520195) (lf 3211529) (lf 1117018064396681316)) (node (lf 53330676293657) (lf 15101206729) (lf 3219847) (lf 1103472077786349576)) (node (lf 1351106279510458380) (lf 14832803997) (lf 8412616103305648078876) (lf 1103512764549021776))) (node (node (node (lf 9887652997285959254020) (lf 6051252714582900473878) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 106115691421881) (lf 16040943847) (lf 14631256116)) (node (lf 48929945329673) (lf 5973286921) (lf 3391789) (lf 9150503904843137646664)) (node (lf 15235080355) (lf 117112149942421) (lf 900803493190074392) (lf 87970862596116)) (node (lf 3288703017) (lf 15504023779) (lf 1117021360918298652) (lf 7231844327605877866504))) (node (node (node (lf 1712269) (lf 7674584212968361459744) (lf 1712269) (lf 1712269)) (lf 14161600707) (lf 2039929) (lf 1026943867054456884)) (node (lf 120407060603027) (lf 129207314768067) (lf 3506497) (lf 9150593979034708475980)) (node (lf 56628540153895) (lf 53332287332425) (lf 8412634115505134338072) (lf 1103478676735262756)) (node (lf 170428463505446) (lf 1099008066820260036) (lf 136351925076008) (lf 6494019600652427411464)))) (node (node (node (node (lf 1409359877) (lf 828750301761896460) (lf 1409359877) (lf 1409359877)) (lf 136352328261784) (lf 843817) (lf 15705260072)) (node (node (lf 46731190542357) (lf 8191147092427720228900) (lf 46731190542357) (lf 46731190542357)) (lf 125908377247941) (lf 17181819102) (lf 128656283746376)) (node (lf 8117414157133615939732) (lf 8707854107422429315212) (lf 3457381) (lf 136355147104376)) (node (lf 129204227498147) (lf 999920078253867162) (lf 918820090991247388) (lf 134703731900490))) (node (node (node (lf 319495) (lf 828750302298767380) (lf 319495) (lf 319495)) (lf 864795044787617948) (lf 1071986469458690218) (lf 9150449846254446313516)) (node (node (lf 10256524826167014998022) (lf 909834889216999492) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1646665) (lf 3178765) (lf 8486403099391829803072)) (node (lf 15100813469) (lf 14295916739) (lf 8412417942723020161048) (lf 1103492968507588616)) (node (lf 103915460010125) (lf 15101321435) (lf 9150503880653881835548) (lf 6493884492663606050824))) (node (node (node (lf 11611119757) (lf 738672808166719510) (lf 11611119757) (lf 11611119757)) (lf 9445602264933595545776) (lf 663601) (lf 900825483422728244)) (node (lf 84122774184073) (lf 114912455598217) (lf 3391797) (lf 9150539933640156676168)) (node (lf 29140078370853) (lf 1098995421161226388) (lf 900822190256619544) (lf 96766955749396)) (node (lf 12886352044) (lf 15772475619) (lf 14630158376) (lf 720650713075810312))) (node (node (node (lf 1450145) (lf 747685504979615776) (lf 1450145) (lf 1450145)) (lf 8338874188302428700867) (lf 16712106168) (lf 136355146301492)) (node (lf 119857237680274) (lf 1053962173263995074) (lf 3162439) (lf 1117012568583372884)) (node (lf 15436406946) (lf 48933972287513) (lf 9150539907251877609496) (lf 1103492970386636836)) (node (lf 105015777091735) (lf 1099008066820014244) (lf 1026926274868150312) (lf 8781442887394336833544))))) (node (node (node (node (node (lf 548869) (lf 7305793433487435923464) (lf 548869) (lf 548869)) (lf 828762948696850582) (lf 131407143526567) (lf 1035937872303685672)) (node (node (lf 10134659219) (lf 101165807894560) (lf 10134659219) (lf 10134659219)) (lf 97926681079912863791333380) (lf 2007277) (lf 1053952276181876790)) (node (lf 18143888187405) (lf 42336231399437) (lf 3244363) (lf 8486529211176512684116)) (node (lf 22542605918217) (lf 66526426767385) (lf 9150593950447406153752) (lf 134702523875376))) (node (node (node (lf 10000343173) (lf 765688908372852748) (lf 10000343173) (lf 10000343173)) (lf 855787295844221098) (lf 8120999977) (lf 1035953265466703912)) (node (node (lf 117108525670547) (lf 1071957877524906022) (lf 117108525670547) (lf 117108525670547)) (lf 8412634141899923931268) (lf 2105569) (lf 1026937275756085332)) (node (lf 4228128799) (lf 6375989323) (lf 3482023) (lf 1117021365481701472)) (node (lf 128655344099490) (lf 14832853205) (lf 119859250954268) (lf 15973417070))) (node (node (node (lf 79791760605869319544422404) (lf 828759098391920660) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 12819325111) (lf 15906726093) (lf 9150593961442522431532)) (node (node (lf 12282159251) (lf 891820484265033796) (lf 12282159251) (lf 12282159251)) (lf 5973286983) (lf 3162391) (lf 1117012567241195584)) (node (lf 2886000675) (lf 14698569923) (lf 954846689523728408) (lf 96766418878476)) (node (lf 8707709974640019669132) (lf 1585320401457315872) (lf 1053965468576776220) (lf 6493920521460625080328))) (node (node (node (lf 112711552835717) (lf 747682206444732442) (lf 112711552835717) (lf 112711552835717)) (lf 5033730115) (lf 1859795) (lf 1117002666804314164)) (node (lf 720660063086346376) (lf 114362699792520) (lf 3359031) (lf 9150593976835685220424)) (node (lf 125905692565637) (lf 14161600663) (lf 1116994972370796568) (lf 134702523662358)) (node (lf 12550824083) (lf 8634112179769926238370) (lf 136347495333928) (lf 828752500516749320)))) (node (node (node (node (lf 1597573) (lf 891787498916200456) (lf 1597573) (lf 1597573)) (lf 136902151184567) (lf 130857387704486) (lf 1008922871206674472)) (node (node (lf 10403111059) (lf 1071944679627096096) (lf 10403111059) (lf 10403111059)) (lf 125907840311491) (lf 1941693) (lf 1116998273187381312)) (node (lf 1279039888305586188) (lf 112713566560397) (lf 3490133) (lf 9150621005030519259220)) (node (lf 2751782921) (lf 122610379350171) (lf 102265050693660) (lf 1103496269726875696))) (node (node (node (lf 11074117765) (lf 882806691430170636) (lf 11074117765) (lf 11074117765)) (lf 855786745484361882) (lf 131407546245291) (lf 1117019159478976552)) (node (node (lf 702645114753925252) (lf 792726998811541546) (lf 702645114753925252) (lf 702645114753925252)) (lf 98531217785703672605851654) (lf 3449251) (lf 15705260218)) (node (lf 35736342732825) (lf 123709085556937) (lf 3449251) (lf 2007224)) (node (lf 24741897609229) (lf 15101305037) (lf 1053947876390469660) (lf 1103496271471706186))) (node (node (node (lf 614411) (lf 7453367392674450538516) (lf 614411) (lf 614411)) (lf 175926223028272) (lf 15906480301) (lf 102266795638836)) (node (lf 48930482233367) (lf 4899512329) (lf 3440925) (lf 9150611986836148224064)) (node (lf 15235063971) (lf 186922882998340) (lf 1035911484024356888) (lf 1103492968776024076)) (node (lf 7449468967) (lf 1153045214564941984) (lf 9150611967044938924060) (lf 6051252706886319079432))) (node (node (node (lf 1155209) (lf 6493992592248802672672) (lf 1155209) (lf 1155209)) (lf 14161584323) (lf 2040053) (lf 1117009263874179124)) (node (lf 828750302635262088) (lf 120410282221763) (lf 3408193) (lf 1117021363871088712)) (node (lf 1026915284114751620) (lf 14094483606) (lf 7822320290746845429784) (lf 134702523744288)) (node (lf 169328347742228) (lf 130307497681061) (lf 123157785346088) (lf 6494001586253917896712)))) (node (node (node (node (lf 106663500726404) (lf 7674512144379207122956) (lf 106663500726404) (lf 106663500726404)) (lf 136352328261814) (lf 8121016421) (lf 123159932829736)) (node (node (lf 7748434236364146507923) (lf 765702102512386084) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 125908377215173) (lf 17248936127) (lf 1008916280176803912)) (node (lf 121506572230797) (lf 8117504253868195217548) (lf 3440993) (lf 128658163056740)) (node (lf 3288670217) (lf 122610245001371) (lf 1116978477548240924) (lf 134702926594110))) (node (node (node (lf 13221798021) (lf 909804096448970764) (lf 13221798021) (lf 13221798021)) (lf 12953559213) (lf 131407411765419) (lf 900822191598796844)) (node (node (lf 954848893111279748) (lf 936849889374634032) (lf 954848893111279748) (lf 954848893111279748)) (lf 15503794375) (lf 3227913) (lf 1117019163908309094)) (node (lf 10805813401) (lf 123159329734856) (lf 3416479) (lf 1103478674856214536)) (node (lf 1351106279510409228) (lf 14832738461) (lf 1053952274437046300) (lf 5903588682303826657288))) (node (node (node (lf 9887797121270128132100) (lf 6125039690877872898070) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 106115691389105) (lf 16040935654) (lf 125356808634420)) (node (lf 48930482233353) (lf 114912455614661) (lf 3440941) (lf 8265096218100487585864)) (node (lf 12013887651) (lf 121510330671253) (lf 1026904284635496472) (lf 1103472078591655956)) (node (lf 4362477613) (lf 15772459235) (lf 1026915279751708712) (lf 7305631303900850290696))) (node (node (node (lf 1319049) (lf 738678305724858400) (lf 1319049) (lf 1319049)) (lf 15235342531) (lf 25233924184) (lf 1117015860944044084)) (node (lf 120409073885339) (lf 119860459299010) (lf 3522881) (lf 9150611993433217990732)) (node (lf 88858040197222780681601030) (lf 66526963769429) (lf 9150503878454858579992) (lf 96768029491236)) (node (lf 170428463505430) (lf 1099008066820260004) (lf 900825483422728232) (lf 828759097586614280)))) (node (node (node (node (lf 2483101701) (lf 7674566187574735667212) (lf 2483101701) (lf 2483101701)) (lf 105015911276715) (lf 8121016361) (lf 136354072559656)) (node (node (lf 46732801155093) (lf 8781442902787499622436) (lf 46732801155093) (lf 46732801155093)) (lf 117111747289221) (lf 17181819070) (lf 1117002671233892424)) (node (lf 8117414157133615939724) (lf 8707854109071898083468) (lf 3539301) (lf 8486529217773582450784)) (node (lf 129205167038635) (lf 999920078253801626) (lf 1026906483658752028) (lf 134704134553680))) (node (node (node (lf 581639) (lf 6272631656766815633428) (lf 581639) (lf 581639)) (lf 1564735) (lf 1071986469458493610) (lf 9150503889449974857772)) (node (node (lf 10256632915856673923078) (lf 936856486981271620) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 44535120453701) (lf 3195149) (lf 1053952276852965440)) (node (lf 12953329817) (lf 14295916691) (lf 8486204919017992585240) (lf 1103496267042521096)) (node (lf 6936768500368374268044) (lf 1843423) (lf 8486457122796149047324) (lf 828739306377019400))) (node (node (node (lf 13758603405) (lf 7231916392896497319958) (lf 13758603405) (lf 13758603405)) (lf 9445602264933595545760) (lf 202317522141232) (lf 1026926274868150324)) (node (lf 101715094462613) (lf 114362699792580) (lf 3424565) (lf 1035947774485250120)) (node (lf 55528357437477) (lf 9003002017000365523092) (lf 954865385785163800) (lf 134702523645972)) (node (lf 12550856883) (lf 15504007363) (lf 123151745187880) (lf 8781370829800298774536))) (node (node (node (lf 1712289) (lf 8191102054232423186464) (lf 1712289) (lf 1712289)) (lf 1613893) (lf 2105589) (lf 1116994974384062518)) (node (lf 119859250954395) (lf 128657491845314) (lf 3211591) (lf 8412724220483030745172)) (node (lf 126456052375714) (lf 66526426865689) (lf 1117012564556840984) (lf 1103496268921569316)) (node (lf 105015642841239) (lf 1892455) (lf 1035933474257109032) (lf 891813890416492552))))) (node (node (node (node (node (lf 548883) (lf 7453367386077380771848) (lf 548883) (lf 548883)) (lf 855785096552431766) (lf 127008828350631) (lf 1117002666804314152)) (node (node (lf 10403094675) (lf 7674737335355692335136) (lf 10403094675) (lf 10403094675)) (lf 117111478853827) (lf 2007261) (lf 9150503894947532996662)) (node (lf 1279039888305635348) (lf 44535388872717) (lf 3342667) (lf 1053967671358160980)) (node (lf 2751782949) (lf 12691900403601361141784) (lf 8486529178191163850776) (lf 12349472816))) (node (node (node (lf 11074084997) (lf 828759097855049740) (lf 11074084997) (lf 11074084997)) (lf 855787295844221082) (lf 991305) (lf 128658162090024)) (node (node (lf 117108525703317) (lf 882796792335859750) (lf 117108525703317) (lf 117108525703317)) (lf 8412670170696942895236) (lf 2105537) (lf 1117009268303659092)) (node (lf 2080595991) (lf 5436448841) (lf 3252619) (lf 9150621013826612281444)) (node (lf 1417261) (lf 14832853197) (lf 1116994972639232028) (lf 134702925807678))) (node (node (node (lf 13490135177) (lf 7010555462912068419604) (lf 13490135177) (lf 13490135177)) (lf 105565935583414) (lf 15906726061) (lf 9150611975841031946284)) (node (lf 100065759912082) (lf 48933166964745) (lf 3277079) (lf 8412724209487914467392)) (node (lf 11208532131) (lf 14698569875) (lf 119856968302616) (lf 134702523580428)) (node (lf 8707709976289488437388) (lf 1585320401054597152) (lf 9150593952646429409308) (lf 828743704423596040))) (node (node (node (lf 112711552966797) (lf 7231916395095520575514) (lf 112711552966797) (lf 112711552966797)) (lf 5033746499) (lf 1859763) (lf 1117004865827602484)) (node (lf 828750302635278484) (lf 114362699776136) (lf 3408183) (lf 8486529204579442917448)) (node (lf 94569074278532) (lf 14966907031) (lf 8412580072309605793816) (lf 1103472078994309146)) (node (lf 837769598262853778) (lf 1876069) (lf 1026920777309929512) (lf 738665111585325064)))) (node (node (node (node (lf 1335443) (lf 7674755336560062316552) (lf 1335443) (lf 1335443)) (lf 136901614297241) (lf 127008761233574) (lf 1026937269984591912)) (node (node (lf 12013723795) (lf 6494001601647080685604) (lf 12013723795) (lf 12013723795)) (lf 125908377182403) (lf 1810621) (lf 918844287629230152)) (node (lf 121506840682651) (lf 121510062301381) (lf 3277145) (lf 1117021364676395092)) (node (lf 26940786647049) (lf 121510733439131) (lf 864776894657396764) (lf 114361021104176))) (node (node (node (lf 13221601413) (lf 891813890684928012) (lf 13221601413) (lf 13221601413)) (lf 12953559227) (lf 130307900137643) (lf 136355146301480)) (node (node (lf 954848893111279762) (lf 891813892698193962) (lf 954848893111279762) (lf 954848893111279762)) (lf 12027736546106405347334) (lf 3482023) (lf 136354073100408)) (node (lf 53328528777241) (lf 14027432137) (lf 3539321) (lf 1103458883646619656)) (node (lf 26941055082509) (lf 15101304989) (lf 9150449837458353291292) (lf 134704133767248))) (node (node (node (lf 1155085) (lf 7674728321559367811092) (lf 1155085) (lf 1155085)) (lf 175926223028256) (lf 1067481769849749676) (lf 900819985864507444)) (node (lf 48929945346057) (lf 48933703852041) (lf 3490077) (lf 9150620994035402981440)) (node (lf 11476983971) (lf 186922882998292) (lf 1116976278524985368) (lf 1103496267310956556)) (node (lf 1450033) (lf 1153045214564843680) (lf 1053968767111708700) (lf 6125039683181291503624))) (node (node (node (lf 1319053) (lf 828752502127362080) (lf 1319053) (lf 1319053)) (lf 15235326147) (lf 2007269) (lf 15705260084)) (node (lf 1269787) (lf 129206375243971) (lf 3440961) (lf 9150539935839179931724)) (node (lf 125355869642884) (lf 14899789974) (lf 8265042148516679974936) (lf 114359947362336)) (node (lf 169328347742228) (lf 125909316706469) (lf 125356808634408) (lf 828753600028393480)))) (node (node (node (node (lf 1089541) (lf 6051252709085342334988) (lf 1089541) (lf 1089541)) (lf 136351858475160) (lf 991335) (lf 125358956118056)) (node (node (lf 1220629) (lf 828759099465662500) (lf 1220629) (lf 1220629)) (lf 117111478853765) (lf 17248805055) (lf 1026930678686318664)) (node (lf 6936696433977169445004) (lf 8707800064226900869260) (lf 3514795) (lf 1117018066544164964)) (node (lf 1400875) (lf 120410684874907) (lf 9150359765465805717532) (lf 134703329247300))) (node (node (node (lf 73735) (lf 6493929535256949604372) (lf 73735) (lf 73735)) (lf 12953559197) (lf 129207851638955) (lf 1116994973712973868)) (node (node (lf 1237015) (lf 101166881636400) (lf 1237015) (lf 1237015)) (lf 15503777987) (lf 3260681) (lf 136355146842232)) (node (lf 106113677893785) (lf 1745107) (lf 3383707) (lf 134702523547656)) (node (lf 97318390292645) (lf 8265136760400524181660) (lf 9150485866255372320796) (lf 6051162634893771505672))) (node (node (node (lf 11610988677) (lf 828750302432985110) (lf 11610988677) (lf 11610988677)) (lf 106115691389089) (lf 909393) (lf 126456320278580)) (node (lf 10330573015638421438472) (lf 110514274869385) (lf 3457325) (lf 8412670170690432434248)) (node (lf 15235113123) (lf 1098999269653364932) (lf 1035911484024455192) (lf 91269397528596)) (node (lf 4362477609) (lf 15369789635) (lf 1116987273641295912) (lf 7453205256490795139080))) (node (node (node (lf 1450121) (lf 7231871362397781671968) (lf 1450121) (lf 1450121)) (lf 14161633475) (lf 17181909236) (lf 1117018059967332404)) (node (lf 120409073868947) (lf 128656552321218) (lf 3547567) (lf 9150621000632472748108)) (node (lf 127005875298467) (lf 53332287332377) (lf 8265096191712208519192) (lf 134702523777060)) (node (lf 101717107957911) (lf 1099004218327990436) (lf 954868679756480552) (lf 7231916385199915925512)))) (node (node (node (node (lf 1409392645) (lf 738667310608580620) (lf 1409392645) (lf 1409392645)) (lf 105015911276699) (lf 991333) (lf 1026943867054456872)) (node (node (lf 46732801187861) (lf 8191246171619522560036) (lf 46732801187861) (lf 46732801187861)) (lf 125907840311429) (lf 17181687998) (lf 1117004870257147980)) (node (lf 8117414155484147122316) (lf 5436465227) (lf 3285391) (lf 9150612004428334268512)) (node (lf 129205167022243) (lf 990912328639266970) (lf 1035913683047710748) (lf 13960151120))) (node (node (node (lf 40134926082057) (lf 6493992585651732906004) (lf 40134926082057) (lf 40134926082057)) (lf 106115691405495) (lf 1062978719843958954) (lf 9150539918246993887276)) (node (node (lf 100615582834835) (lf 1071965575314260038) (lf 100615582834835) (lf 100615582834835)) (lf 4899528773) (lf 3244301) (lf 9150485886046581620800)) (node (lf 15101075617) (lf 1794259) (lf 1053928084912439320) (lf 81373255860236)) (node (lf 8707709976289488486564) (lf 1827035) (lf 9150539909450900865052) (lf 7231754255613330292744))) (node (node (node (lf 13758734477) (lf 792716003695263766) (lf 13758734477) (lf 13758734477)) (lf 9445602264933595480224) (lf 2007267) (lf 1116998268757737524)) (node (lf 101715094462601) (lf 936859236700815496) (lf 3473717) (lf 128657491820616)) (node (lf 55528894308389) (lf 1098999269653250196) (lf 1008908581313708056) (lf 12349243412)) (node (lf 12282388643) (lf 15504007331) (lf 125351036878888) (lf 6125057697579801018376))) (node (node (node (lf 1712305) (lf 882806692772347936) (lf 1712305) (lf 1712305)) (lf 46734412161093) (lf 2105581) (lf 7379562420672666271798)) (node (lf 119859250946194) (lf 1679437) (lf 3227975) (lf 8486511196778003169364)) (node (lf 15436529831) (lf 66526963769417) (lf 8412724187497681911832) (lf 134701180977188)) (node (lf 105015642742935) (lf 7449927719) (lf 1116998268757737512) (lf 936849886690279432))))) (node (node (node (node (node (lf 1204357) (lf 7674728314962298044424) (lf 1204357) (lf 1204357)) (lf 855784546461073558) (lf 131407143297191) (lf 1117004865827602472)) (node (node (lf 12013707411) (lf 891800693055733792) (lf 12013707411) (lf 12013707411)) (lf 125907571876035) (lf 2007229) (lf 900825491073204288)) (node (lf 1279039888305635340) (lf 1495239061920104516) (lf 3391821) (lf 9150611997831264501844)) (node (lf 26940786663433) (lf 12691900407449987383320) (lf 9150611964845915668504) (lf 1103490772168654896))) (node (node (node (lf 13221568645) (lf 7231916387398939181068) (lf 13221568645) (lf 13221568645)) (lf 855787295844155546) (lf 991273) (lf 1117018059967332392)) (node (node (lf 117108257235077) (lf 936839987864404006) (lf 117108257235077) (lf 117108257235077)) (lf 8412670172895966150788) (lf 17249018049) (lf 123159933567072)) (node (lf 4228112411) (lf 6510223437) (lf 3408249) (lf 1117021365750136932)) (node (lf 26941055131685) (lf 14832853149) (lf 7379562406379015110684) (lf 1103496271203270726))) (node (node (node (lf 109961364447364) (lf 936849887495585812) (lf 109961364447364) (lf 109961364447364)) (lf 1581121) (lf 15906676941) (lf 9150620983040286703660)) (node (lf 1253401) (lf 4899528713) (lf 3522841) (lf 1053965470992695360)) (node (lf 11476967587) (lf 1744981) (lf 1008889885857480728) (lf 12349177868)) (node (lf 3154468903) (lf 1153045214564942032) (lf 8486529180390187106332) (lf 6051207670890045292552))) (node (node (node (lf 918828892453707908) (lf 792718202718519322) (lf 918828892453707908) (lf 918828892453707908)) (lf 13356277955) (lf 1728691) (lf 1026937269984591924)) (node (lf 828746454143238280) (lf 1663051) (lf 3424567) (lf 9150611991234194735176)) (node (lf 125355869642914) (lf 14899888326) (lf 1053947876122034200) (lf 1103472079396962336)) (node (lf 20669964324) (lf 6778560549) (lf 109963645616168) (lf 8191093033839028895752)))) (node (node (node (node (lf 1597587) (lf 7231790286609372577804) (lf 1597587) (lf 1597587)) (lf 136902151184537) (lf 1071983720075411622) (lf 1035944469373550632)) (node (node (lf 12013756563) (lf 828753601907441700) (lf 12013756563) (lf 12013756563)) (lf 117111747322053) (lf 1153055660864929980) (lf 954873084648259656)) (node (lf 86322065875085) (lf 130306155323589) (lf 3342681) (lf 128657894621280)) (node (lf 3288670245) (lf 122610245066955) (lf 1008892084880736284) (lf 134701986283568))) (node (node (node (lf 11074183301) (lf 909828289194442764) (lf 11074183301) (lf 11074183301)) (lf 12685107373) (lf 131407411962059) (lf 1116987273641361452)) (node (node (lf 954846693886673028) (lf 1071957877793341482) (lf 954846693886673028) (lf 954846693886673028)) (lf 13490512067) (lf 3178761) (lf 1117015865373425760)) (node (lf 53330676293661) (lf 15101206733) (lf 3187075) (lf 1103463281693196296)) (node (lf 1351106279510458404) (lf 14832804045) (lf 8265042150715703230492) (lf 13959364688))) (node (node (node (lf 42334217805837) (lf 7674755343157132083220) (lf 42334217805837) (lf 42334217805837)) (lf 175926222913568) (lf 1957999) (lf 109963645616180)) (node (lf 48930482233365) (lf 5436416009) (lf 3162407) (lf 1117021363334217792)) (node (lf 12013854883) (lf 186922681532436) (lf 9150359763266782461976) (lf 114358605185036)) (node (lf 35737416605737) (lf 1153045214430625952) (lf 9150620974244193681436) (lf 828750301493461000))) (node (node (node (lf 1450125) (lf 7231862355198526914592) (lf 1450125) (lf 1450125)) (lf 13624729795) (lf 2007253) (lf 136354072559668)) (node (lf 102814874558611) (lf 129207314784459) (lf 3473729) (lf 8412724216084984234060)) (node (lf 1368103) (lf 122059885166742) (lf 9150485864056349065240) (lf 134700912541728)) (node (lf 1499191) (lf 130307497435301) (lf 15704997928) (lf 8781397851398063046664)))) (node (node (node (node (lf 872488965) (lf 6125039685380314759180) (lf 872488965) (lf 872488965)) (lf 1116998273120780440) (lf 843849) (lf 126458467762216)) (node (node (lf 29139004497941) (lf 792723700276658212) (lf 29139004497941) (lf 29139004497941)) (lf 125907571875973) (lf 16040845503) (lf 1035937877941076040)) (node (lf 8117288054694580748428) (lf 8707854109071898132620) (lf 3539297) (lf 1117019166055792742)) (node (lf 102815948431523) (lf 999920078253867210) (lf 900805692213329948) (lf 134703463465030))) (node (node (node (lf 188423) (lf 6493947549655459119124) (lf 188423) (lf 188423)) (lf 12684992669) (lf 1071986469458690250) (lf 8412580083304722071596)) (node (node (lf 84022336846697872777953286) (lf 7231979457584931782704) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 126457260597442) (lf 3326217) (lf 7822320312737077985344)) (node (lf 12953329821) (lf 14698586323) (lf 702645107438092312) (lf 1103490769484300296)) (node (lf 97318390292621) (lf 1826911) (lf 8412634117704157593628) (lf 6272523563778688778248))) (node (node (node (lf 13758472325) (lf 8781370837496880168982) (lf 13758472325) (lf 13758472325)) (lf 106115288670369) (lf 909361) (lf 136351925076020)) (node (lf 88520954929301) (lf 114912455614601) (lf 3375413) (lf 1053958874459701320)) (node (lf 1351717) (lf 1098999269653364884) (lf 1116976278525083672) (lf 1103478675661520916)) (node (lf 12953460909) (lf 15369789603) (lf 12482674728) (lf 7674566185375712411656))) (node (node (node (lf 1712265) (lf 7453232291282698944544) (lf 1712265) (lf 1712265)) (lf 15235375299) (lf 140754200461496) (lf 1117019159478976564)) (node (lf 102265051635858) (lf 128657491853515) (lf 3227973) (lf 128657491918932)) (node (lf 12215181474) (lf 66526426865737) (lf 8486457120597125791768) (lf 1103490771363348516)) (node (lf 105015777091751) (lf 9003074083391570215076) (lf 1008911876090232872) (lf 792708307113869320)))) (node (node (node (node (lf 2483134469) (lf 747674509863337996) (lf 2483134469) (lf 2483134469)) (lf 105015911211163) (lf 827465) (lf 1035951066443415592)) (node (node (lf 86321931657363) (lf 8191264186018032074788) (lf 86321931657363) (lf 86321931657363)) (lf 125908377182341) (lf 15973728446) (lf 119860996030548)) (node (lf 8117414157133615890572) (lf 5436465223) (lf 3408241) (lf 1053968771675111520)) (node (lf 102266125508770) (lf 999919527894007962) (lf 1116978477548339228) (lf 16443179096))) (node (node (node (lf 9740205143286557491204) (lf 828752501322055700) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 12953575611) (lf 1071985919098699946) (lf 128657491591212)) (node (node (lf 10268893331) (lf 936859785516154954) (lf 10268893331) (lf 10268893331)) (lf 48933703852103) (lf 3326221) (lf 9150503900445091135552)) (node (lf 1008911880453062808) (lf 1728707) (lf 9150287705672744402968) (lf 1103472078054785036)) (node (lf 8707655931444491223180) (lf 53332690018337) (lf 1117012564825276444) (lf 7453115184498247565320))) (node (node (node (lf 95118293049477) (lf 936849887629803542) (lf 95118293049477) (lf 95118293049477)) (lf 9445602263833815416992) (lf 2007251) (lf 1026930672914726964)) (node (lf 101715094446217) (lf 936859236700815496) (lf 3506485) (lf 1117012567778066504)) (node (lf 55528894341157) (lf 14967005383) (lf 1026922979823222808) (lf 1103489670777962516)) (node (lf 12282388627) (lf 15772442819) (lf 126450682724392) (lf 6272631650169745866760))) (node (node (node (lf 936845490254872712) (lf 909828290536620064) (lf 936845490254872712) (lf 936845490254872712)) (lf 55531042086981) (lf 2105565) (lf 9150449851752004452406)) (node (lf 1286173) (lf 44535388921925) (lf 3260743) (lf 1053965472334872660)) (node (lf 126456052375714) (lf 53332287234073) (lf 8486511163792654336024) (lf 12349390886)) (node (lf 855785096552530086) (lf 6912794663) (lf 119860189790248) (lf 101164197281800))))))
set_option maxRecDepth 524288 in
private def p16161 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xe160ea824e828712d40a183848f931ffc06587c8930308dc4c04505874e03cc08c4503847e13fe116825c89ef0e9c24744c3807a1f3a0c3c1870306225225fc44907f112ce1e8840c800712d427f82c10552000c01f4037898600da191c22f04490a0e19182630606012c2818505096613dc25f80410506056c02949cf815e02ac1d8835485030c7417f804b050213dc28149cd8616272e13482f287230e4407e49c9829e05da465c2311195271e19f827708d1264e14f802f07ed24be04280fc91a310bc13b82f483f70eec0348927094626a44d08993078e035c0fd833508de0d9c1aa892f11a1260e1168982938b08b424749c3866a11a246dc4a911b5270612089a4937f0cf41cb897706dd26f6177831893770f441f8497587e60fc40198974937308dc2258065038126de1438297002524460038910936b00b403349b387a226c6159840c93270cd44c949af87660c5a4d6c1e909c226ae296847293530ea44b444a7894e11d24d3c33707392696252849c82070c8408149a387a211a24d0c3bb07950aae00b803f0a520aaa09ac13504b5267e246825e933b128423a4155829a05e20a9c15302aa11a24cdc14502f126661d2895290d701f403d886a927b051c0cf480f86020bfc40744e9927a0aa225bc43f08860bca1c3c38709d212da469c21111a5265e01780ae932b110c21c499387760da24c8c08f01f9263e0198012931b128c24c498b87b611a24c4c21f0489261e10f819e930b23dc2764983847a076c11149818766019408f497f92fa178c210867492fb109c20e85dc92f70ea41aa40b3810a03da056c0b3000e02b24bcc33706a9083e10788d292ef09bc15b497584d20a824b9c3a3066e0d5a4b8c33706b525be14c835a92db0a4c4b5c33506b109ae23183f307e200cc13582a092d30cd41ab4967818208024b2c19b11bd258e1e9843692c30e94177839692bf03041b4495d87ae004a4adc0a906b525661eb83d50025255e19b839692ab03cc4a9c33d0731254605283568363074c0d84109813a04224a7c23b049925360cd843892970ef424e49498336088a083c12f020d251e0038164928b0e941ce49438326040e13282c70076071c0204051820601424a0c46d02d124fe1ec8436927b071c01f493b867a0e5a49cc08b01ed24de2258318879b0e4446343c9879a11fc1e4493580420c14029452f888214ba499c0f701f602441cb4931803601020b9c8d902e513561f084d4925f1004234492d87c611a2495c3b1091d09ce1dd83c684e309cc138846892530cd41aa492789460eec24e4925805e036e04180db0155248e221843c92430f4c1f8491f894a126a470c3af091d14ce19a84768a5f0f4c21e452b875e0d5a292c1e709b213ac125452391b205a228ec0110545146646c816a824b049405b41bf888a06f20ddc1bf091606ea28ac08908d1143e13382a485d311140e042ad84da09ac234408189860202034c4a307761262024c04900d1048601788e08173048405c42ab809214920b9c02f02c9010601a8040808700d4021403f806a00fa01cc03902e5014e0248052807700ec155405180920142154c03b055102ee01d82ac806f00dc05d404b80960ba2283c327060d139e29584e68a0314cc28344d18a661342264c533099113d6297850089e713d427944e189ea1382263c4f5098d142e28a850a899b1454266450d8a461462274c4e90a1d050e28e850c816f00e40a14081810200dc05b48e7805e239a1f9c46d07e50d5e237835687e311b41f843f988da0fe21fac46d07e90fde23683f686bb11bc1ae435988de0d621aac46f06a90d6e237835a88f311ac23c44c181b6130248ec4a3091d246e223848e9233036c06240d781ae241226ac3df0025045e29184d4822b045c2468114922f11fc24682588a0b13a42824915809206b400f8050922701bc0e14911801e0a9a487c085002524360a2816889f30acc1b5406980d2014a0e3c4f9095d050e0e381428a4b005c02940b9806a032405c44f78a4a13da485c1470381130604181f880d313040344531828e059227ec4fd049d14a625984bc8a13073c12744fd89da14ac29444cf8a6614220fcc1f9018912ce29284b2897714c425d44c1898214bc25c416d8a4a13f2092c16d099d02de09280b6921314bc2674907828e068a27cc52f09f1241604180c48987130c0b6c52f095d059e0b3800902d9050e0a181728a4305140bb44ad895a1482481c00b00220592480c20901820774100447788de0a3c1d7835482a311bc23b414f829e0544234447588d611d202dc05b0635136629984d8841711ac253820b08ed23fe46c80128a6b04c412644e38a6a138a47ec12f0499136e2378335076202941ab44ab89b6093425584ec91f7023c23448f9844a089c0f081a091ef14ac26d48f5801a003c1f148f382aa0682289c235091d0f061e085290a56144a478c46d07e212241aa48ef800e003c15048ed8292051c11448eb828e0682474c23f0449239e04380aa91cb09bc17948e384de0bea470c0ab001a05a246fc22f0451237625288db8466123a262c51d098923660a4814b08d1235e231836891ab0eac18d48d388d611da468c2d3119f099c15b48cd88be08d4465c3b3091d23260a6819e918f024407c433b86720cec00948c5829a05fa0d7c1d3035d0c9619283290de1) (q (ReplayFast.packedGroup 6 0x208e07e811a903b207445588290356225a40ec81d034e06b4411481d903a06a444941ff83fe2a0c10c4ad18ad619b232ac0f10ca92a5e1e983f3152e2b3e01983f0953311940a48a98959b022c0624947801a251a565c26900252ad655a869306ee1a8255ac3731569156e1b9855a901728a4071427584ea0bca255c4ab03cd0af615e880a957b0bd41ce41878ad611a20c0c1810fc6061c4474ab586fa1a3a0fac1f506d52a5e1e9843d0a620fca2b5c1dd0ad502f605e80e28adb0cf455a418183022af22b5c1df00250de61bc856b07021b4a1bcc37b06e615b21b8c37906e22a5c3804181831a06043f64ac98682077c2344ac787620cec00980a306ad2b1607e811c958701944d74ac18182081255fc46703fd2af645081870fe52aee0f282ac957300c40574515810e145255bc09108d1192e32588a103161fca49bc3b3126d2ad61d3839684f30cfc13c4a3188d202341b54655868a0e62325c18903261fb22ebc6550bae05c432549fd846e0f4c222819b087228c407983a713fa125c1134a3187a611140cd843d156a28c41794ab587a611140cd843d046e01941d98a0d13720bb40e1816100f2004c077811a95670eb448e4ab1846e01640eb81c0827304e414e4aaf818a0daa556c0f307390cbe323815f0ced04e625183ad065e04e41e74aab8486249a554c23f124d2a9e1d88356954b11a44f1c3db13c52a8e144835a8ce726743394a9f85660b6a14ec29d153e25543894a9f883a2a7a550c15f09692a7e4aa8517933a1c62263c4c70a2d2a7629a8a9b930a07a24d3c3b101e6269a4a7c94f09392a661f8803302c92a5e1bf86d8895b12b42774a95867e0abc13c4a93867e11a214ec99d05392a46016811c951f26dc1f84a8d83ee088a545c29707e919b619e8468853b2554336829d0e312a260ac861a8c7f0acc171429d8e1e0a741b9863f135613840f381590c312a1e1bd834c950b0edc24e43c1878211ca541c0c1040d297e00480110541268e23689a292ab0ef44aa437986f20dc22b7c37306ee0dec2b6429d94be1bda030c3b3088e002c030829d14f90de61ba83790dc50dc62c1856f06e215e2540ca7f0445016e03d805a844b29fc1124a5f94ee0a7c146833514d608c453f801301de297a53fc1e103c6004a08cc11900da047253ec2fb063123e611f88f891e7088c479846894d711b45354a7b812a26b253cc13704b929de1d8892894eb23640b24a7383b6090c1124a7183b6090c1114a6f82b2079a536c3d107e9279600981e113c929ae0f083d708d125e61d1897885f309a417c4a6989421262533c1d302be149247bc09512e5132e26588f703d129961ee846894c7057c0ae85d494c30a6c18d4a5f834208a252ec4650445296e01882a2820f013c0834a59818a26fa52bc3a3066e29560198a53805e0d6a115c1db0455016e1d9805a869b026c1a64a51801a06824aec3f907e60a744ae4a4f82ae0fca526c39508d112d625a8472948f08c40798a4694970acc1b34a4982be079a4ffc3a7046227fa523c399148b117c2474a43845a076c11e822494830dcc28dc09d0699142e28d84e103d5137e1a280f507310d3e26f850b069d28fe13782f4947b0b6c01382e2947703e446f457d825e04ac2be45658aca16a229ec12f0a79243e1aa835704d2243a4adc3af0536256a51cc085015528de250849c946b0cfc00944fd89fa11ca519c4a5093109de13b8a3184d20fc2517c14707e528b61a08012945703041b646e186e60ddc3704a29817e004a513c46306cd08061008a25811603e21a6c4730a4e133c1a64a23895607a24d2c23f1349288604e8a1f825e042a50ec0c506dd285e04e8a169437004c0f18a19868211a2049c0c30682024a50bc12f142b07a44c2824e8b9302742e44a1384361272508c00b02d1283e15989f0941b0a74505c16307ed282601981c48acb04b42b24a0782d207124a1c12f02090a0e00d828285030c844a1426384c60a024efc33d12bd014e22289de803f007c02942cb858e0b2a4dec3a51379268623789c280a3128c4d0401d803a0142500c3a7140125561d3895491d308b447449f9894a27e24b1c44112c523ce21888f2940b128424d4a0385ee0bd419b826906b52806079839a93ff03cc4fec39908ce08a24fdc47d09310f1e1e3807b0795134e26988f703cd27e6120849a93ef0034003816893eb0bcc29749f387a611041f944b7896e10e24f8c33d077a0d9a4f7c3bd12a527ae01780b08dd3107c4f54417883e105c21287248dab0f44204465f8cbe180e20a84270c05197e30284190dd116c632f86d5013a16c24f6c9eb0dce109c30049eb8852109431349e98e1609fc37a49e78822107c20e86e88dcb1b9c20a86e4872302441c849e588d20ab44f1c3dd002527860a681a09233020c0fa891882ff05140bf49df833606f249ac14f02f10986130831f126a12f40b682a891870ebc1ad4863872603e2139c4a304e5200e4b982a08283074c1274053835a014a01cc14100710b4616182c910050b2e16582d11185207e4318101103d277619a897a901b114424d47c1901a0c0c3e049db81e6076c11249d9875e24a24ebc4d903d127561e883f293a7118c1b549d1875e25a24b7c335075e25ba3ffc2ef086d1416132804a896b149c26c81e688f308c42824211842211e2106c20d08f1) (ReplayFast.packedGroup 6 0x146652b8518968702740824319874a111c175828b06312d06228893f087e11144644b3f811a079259ec3af06a92cee4a389ea96730dac0418aae958308fc2288a04923324d4101426d866a25a41aa8031054609b4133836b12322682465c4431195259e11e81db12cd277e11f8258911f11044474901877a2692403c3bd13bd20161de833d12c119a61048241158224040bc4001863e000212dc29115f90966252825b00f209622bbc8070602201229dc53b0aee026404e85548aef15dc04b866880070c6c1d282fb000504d61048134966f091424e4b35805e00ac08e4a35811228d251dc19b11be27f451d49cd810a03e2372c43d139a070a20bc4170dc91ffe22187fe9123009402347ef888a066c11781c28a8315043f781911121022e5218983047a022c0aa820691870a6c4614a8b87a22a2a561c26905f52356007800b01551b9e32183270c7515fe2bf86e686570cac46a481187be2a4a064c0c9102128ce22483f693cf11140cd843c93770bbc491498f88962b0a449c47f11251b964f386e4931311d4109456f828a15ba1c5c38b01f124360a68521038523e600d82a985520102447c3d307ed220e519898890ab068c19181a0909f100c234484d886211a201fc0d3007d204e0a981a28aeb0f640c3456f855a263a1bcc23700b2047a1b8c37106f215bc1c1837d0ae91bee1bd83810df5204644187cf019a2152407c6c10b5a027432e47ed901e21323f5c7eb109e0c0c40947eb860a0bfc40845bb8b761e7a3f1c46d12191f8623582190e891f7601480b0861700b4236846f06151d6e01880b0861709a4185473586e618722fbc46b04321d6a2ddc1330eb5167623582130e69163e23582190e6906162c7818b030a1f8a2c7c88f03221fb229dc53b0b76026c2ce458d871603ea2a0c18503161fa229bc5370a8204c4096858c8a8317dc095858e8a6f151c2a0812f0a6d1ed604780f683131f743da81890fba1ed43f047dd831e06440c287ea831306243ee488d85a60fc241ec22d11f11fc61498a6c8fbf0a4c4dd848912511ee61498928835306ac0d4883c8f6f090449347b58316064c0c8888c834f1edc3ef87b5034e1ee23efc1a903561f823dbc7b70fbe06b43f8440987b21022599c33d073d2576223895c9663004400781e4965f111c1f840e7814202fc0734a6180ba08bc22581c3038a065c03e8a61002529e611b8a78965b08bc596819715012cb600980f50449237e007819b03c614bc46f80f505e5282e224829f1415014e0cd822f1226014a595c3bd09312ca603a825e8bb7109c2ed41c7838e02ea593c2d506d52c96035807503812c860798a4294f3075c53c42a9838e0aa2369c19b130509ce139807b00a116be369809d0b5d0c2e18582a6963311b42358675013a172a37ec079038916d604e85b48a1f009c28746e78dfa0e042bb457f86e60dec2bf46018b7a026c2cf413388da2c643738b2106ee0dec3008133164710742a44601963211b42358601013a25fa300c46d083a1642099c60108da11ac09987c68c0311b420e860096431b9c236846b0f8e11ac58c85e3013a164c04d854d08da04cc3748604826702542428487056604ca373c42108da11ac3748b19012a1214236848708d6109c33a86e7013602742c385cb163a04ce58f8133023d2c7e038806b05c52c761598b1b88da11ac3e34b1988da11ac2378b190842109c3834b1988da11ac237860d083a184258bc221079a23ca58ac3d908a210e2495c46f046e24aa207c14d081d102622884088a3b002428e4b1389120d52526ca4d12d12c4622889f8961f11241f94ad595aa004a534c45114d12c361778a00961711442054b09867a09d2583c335160b03041b54b0388de0e8c2474b01891212340e04ae587622b9206dc33512d20d5401880da95ff26a41d48a4d80620d52431ca4d0451088e222819b044e088c232808f10c610f257ec44707f122860428089073121861d8835a90b3065407682270d491f963f2818f030a22823f2c8950312223a3e3c6230f8e189c208862a8f93189c2f1815f0ba9056e0ac815b0ce9188e213841d082a188a3e3c42108321c92064c7c901a6032443040cb8196034c42c40cb8fca032c3e34afb801a02aa499c21f1265067e0a9819e80770994190803a95f3005c01f454f809e153a57ac00715e92bde0198013051a2ba257ac00f05452aee008800f15752bce012816902ca2bc622483f0829b05340bb40af804602ba577c33506d12b6e2208ada928b0bbc4a24aed87420ee41cc4aeb874627ba574c03302d52b9e233836895cb0cec1aa4ae385e20e5a570c34106d52b7e1de856c85530c8413282a895b70f4c21c48598192216223cc09508f12a1611d8a84955b0f6449b4a0d813a07a24dec38115b525462328202929308bc4a4494d847e247a49bc445129922ae14989ba8cab019449b44e9874e2ab2262c3b112a10c562258a0c80a708bc0294313888626f205cc3a70ca9001622488aa80070c5424483128003032400182c1098a02e4002800109d107ee1d481fa95bb0eec1e442a180620a8256dc09713591bfe06080e68dc31b8436b837d0dfd202621c88c9081d0af616582bd10112b6606182b706d52b5e061820295ab15ac50c4ad387aa0a341f848238266208a455c3d702c20fca44bc28d06720d6a449c481023d))) (q (q (ReplayFast.packedGroup 6 0x83c4aa872b02de090c11d81f1012a07a426b84d909c613ac125824d039a04a40e980e907462bac1aa80a1014e255c4f8821d055a13964f2897681d3168c07480b503e61a0a074c20f0b4602d406c81f301d20ba431841f18796083c4aa875d12e607c42da86d883e30f2c4b9875d07960ef41078955048608ec3d085a3016a07c41b985af094618ca0f8c6d70d0207cc27284d903ce055c20e89f30b6105be1838659041e090c33e86bb04760f2c2d3809503d2135c27181f102de17fc35e85f3077a29a22f9c67d0d7205c42f945ff860e1aec20a8b0b0d7101461d080508b4f0c1c32c8307041e090c33e823b079625544b985a70d6e283426b84e303e602d42d0c3bd0b4515662288aac88470ee44c643cb933a1b7c21385fe860f0c1c1e586df0dba083c11f84a50936114420a86da87971b741078ac10db610642ff4307877a2694107c3070d0e1294348820f0d260e841dc842302520f2a262c4510931083e34c820f0ab21a6c26285a08c9f0e8c5a945a1860e247c34345598d220ef451b420f8d220ef41838687094a1a64348820f0d362cac262c451082a1a5a107c3070d0e1294107869914d20c1c343824108461a442ac812d0b420e9c05c8a5888470c1c34384a50d321a44211869b098a28dc5b686930d1a0ccc54d864f04aa1e72346c3a505de110c4b0839b119a0d1407b464f86662a6c3b6463387420f1a262c3bd0d21108e348842316ae1a441d083a507461a4c1998a9b156a1eba211c3070d0e129434c8691046a0e9c2118b5f0d29108e21185e6860f0c1c3274313888a123a183c307133a1a6a183c69106261a3c26283370ab22db43498381137a26b423985a1012a149c430850104f60ef418343138d321a441a38a870d262ad452084b508e616840ab8527099e0d2c13d888f0d2a09fc550868d0c6601941894a878d22128c5438559048e201c5ac44c58d221a3c1d18337098a2d5a183c691066e1a644ab896105ce1a3454d830696db1a445b5c3a104e52da607785e893f70f6422889fb08712d9e0fb814c8f7b0a2459e45778aee1ef25b2c4a5091d2d8e120820696c30ed42474b5f88da11042474971874625c25aec99d0431276e11889da96b708dc032844b03892a460188a90926f11140cd8965044e1184232848f092624da4efc22d13bd2d5620f86e295ab119423389c908192a6e19483270d192a3e1488b2e950b0d3c0f449ed88da29ac50d489187ae05141f946e996aa1ba44f684210c091b56027873c880b045414e80fc880700940a287e302ee266c20184050daa099c56a4403828a00940bb87e3142a100c0a2817701822242516c449038109d61c78274942b0dac4e9846713d72a4c56a48fd969e0d6243cc34510f1238627c833f145921e61a180128dab00940b483d115e5100e4cd8879028a1b542018af28dab238401286d5133523864cd8879028a1014579432b88960caa43cc025133605144708025028a148443c87e30adf2b242b748e187a205a243cc1df10f11b560a286d502d1222e2ea81d30bf921e64db81688f6b27ac3ad83f68d8f00ac0b446a7888a0f840cc84388d3f03344454689819a21e2174c22f03360ba210ec21d0f6919c61ef83e1169d194623788e08bd3027c08a45a3867a0da20d4c1a90e790e461c880b30b1a0d5a2c5c15709550c7620c85928217042c338831d045e1ab218ec48108e9042e1178a8f021619c4353410b8ce208bc2f4858b021626b41b9869e821719c4117823302161a220ddc33512d22c1c5a7826706a9042e338822f046e168c2f4858b135a04bc2f4858b0216073450a410b891a08bc11b838106fa06ec09785e90b16042c54d88fc83770cd41aa89690062156405587b90106157c20984f90ac1042e11d8335091a0d544b482370bd2162c243831d0996042c02680a1045e121c55d88ff169e054c0dd431d814e0cd4583831d04ce11943638b4e8bd308bc33886508a6b114449f45118ad6004c1f089a0870b04bc1c243c38a2213ac0988535150a0f0a2c5c095091a25a4338822f0ca208bc11b85e9013a109c2c545e9845e109c2f445f5884e17d25acc3bb166d2d5620e89ec951f1234139431d95922684055831d0ad51f7615b89d2863b099c58340eb800a2a3a074c0e901d602fc3ee404986020c740244b43813a132c5a1460196aa180404c80970cd52d562bc853f013a155a363c14f150519c611b822f0d8d166e338859b025e196a363c33d091a121c24083bd165627bc5aa8397127210bc363836e944704bc04e8a2296af0cf41de8b568d8f100422945c3843224622c0cb4f12d114f629e86c70b8604ac2c04b5792a624e41b44b55867a27bc3da846896a70cf41de8b2b15d6255c49c836f137e114451f4b5181ee0e725a7c0a1014e004a5a0c3d91681022e0ef808a844708bc1114505864214122d5c2cf0b552a8e1d78aa296170f645854aff802e01024abc3a312ad2486220892085770cd457f426185760982532c1dd14c9291e1d38a4691ff00bc47f4b4d815602b401889788b57006c0c8804087170214088838a87270e4c17d45678152028c4f1453d8a7a04b409885aa8a7b14f42b34b4b877a0e8c4f88a3f12ad2d260bc899b07ae0fca5a3c117036504d611a8134968b029c14a83588cf30eac48e420194e6076c12182008bc3267433c84270bc1) (ReplayFast.packedGroup 6 0x352351c9590dad173619b85cd04d20e72328c98b13c6061a319c81309c50bae25489ef05d603c400942ff85fe0c144194629812a2742312c3a1123918661d28b56814b02941178619169d1876117861983c2065c2f7c9cd0451173619b8abc8b9301e45ad41c38346070a2bec0a9014625622b2c9f112ee12a229cc5390afa1594362435187a21ada044c351011110b6117842c87830f541e045c186722a8a2d4c23b10b1014e22280528a93110454b45398b5214e409885c08a37002c031803114f9144e01882a6855b0acc19a8aae854311a41568351054112ce00782b50ca10f261598335167225aa1ddc07316510d2e11f8658849f0d2c28d84270966093c28981fd0bde1a8c14e42558776249c12a83c88a37109c20a8628899f02743ae44b3884e2dac30c434b884e1074312424f8966093c289834b0fbe25f4259c427082a18a42598513069622ac24487b90a2512ce0fe85130696107421385910c3a26f431985488697178420a851306961bdc507870886971054289834b06e61c3c507871e8697146c2e4841508e6149c26785cd096a12cc1a545c9883a1722343c427083a1cd434345c9935a172438246c788fe1962351c0050d3705dc4d9446188c22b5234ac3730d4519e61598335167225a2334c33d01722872328c33f155d18ce237833505662d1427c8ad5017e2a92307c0bf0d6d17ee03881c48b8701b40e0454b88961942279c46f0c6512ce0ab827b14d90f061458b2e86571a6c25941b9889211b4148867903720caa1dbc15709690d364ac8a9283fb07f4404824f884e1da20fec1fd08da11c4289824f066a0a4c4b687b90d2a23c424483b111b211941e886c70db205e42e1424f9012144c0fe854b052e0a1c148856b076e01a41a681fd0a26152c1488297050e15ac1db880900d2093a1dbc4410db9093e404861f0cd217ec28980c1135a26ac04a84f3049e08ec1268129008a038a127c1fd0a26152c40486690bf6187c4d68095096a055c4d584f30c1e0edc40380c11046274c16a80e3078204a4127482387e611f432c460f818228ac46b82d507e6038c23e8129129d152e40481fd124201a4411834d9012187c213860f069a152a411c1fd12422024411806988a601a2411c82302ae202430f84b49047202406081fd07ea235c1dd861f104517ee21385fa9047144c53d86db808a1b6a404c51303fa1f0623683d105662b242598175136e29b457982e087830f0438747bf877a0e8c4df47af86822b6235dc4470d75170e5b185c28a27109405a44a9877a24ea1d6c3ad0952144a3d1c44911b5183e20a860e8adf15bc541408981122ae23b4c4150bbd1b8600886e08d2b0fd41fc84631625187e21384150d2a187a395c29d104503ae22480ea8a9710542a545fb882a17ea370c00f0016240c22486e08c071094301471b88da0f4c56446e1936e25641f846dd88da0f4c56480eb08d22c2454b46db81820b9403d80e28db3020c055802f0d791b5e2b589a08d8f2b4c1f8846307ae23f235ec3f907e60a7c4ac46b988ca1ae235dc3f90516257235cca9907e51ade1ea87dc8d37100c170469991ea2b2234bc285158d1a561b9860e8d271a4c30e436f866a0dba349c41b0e35104e2bf841b08261bec2a4456d8ada24e45994691949a004a347c0290389185608581c287bb2934487435d875e0d741ab835505122d3a1aec3af06720cec5a7829b06b90f6e1ee846307b62d3c1ab45ed837a1b1c0e04519866e14620fec41d08e21f1c23886e903fa17b21b6c0c3142907f615989270776289c1b681fd0819146623785188bdb185421385ec8c2b1a3c213824313b61852347c68f084e1644213847112fe188c3748a410c1a1a444de85488d230acc583468f884e1872343c4270c191a0e19f8aa48d0308dc33ec0650766046a331ca25040d198611f822d138227e458b89828cb3114c24d464d88861942319c335154918c64508b4c8bff23cc24d424f88b2093a2f9c451093d032e06585f310e6033442845f381961f2a180c5f30bfe0c0417f882a8bff22e4182882e8aef15dc3e082ff060a1efa2f9c831117e0c0c45d45b5930a05022d9cabb0545138e11b84e28b63244c0de45af877a0ed22d3c3cd01f2078c47945a3875609ca0f9c3b903e51006200836e89db0ef44e0419f86be067a273c3d9101113964ce86e889c7112c03281c289bf102458588e5168110fe1ec8451087d135e1178936885b066c52e89e6844b08c407989a705e208921e5c29f13260d6a1b8c067136a00ac447420f80f601f43b4416f82de087c4a2416f88860bbc24b843a81d32584586846301d102d64ce80b481d30e9417789bb12660e6a05ac0e9079602d4375816f16d61b820b7c3cb016a03a436b820f12aa16cc2f0809d02dd02d61e58371077a02d21b8c3cb077a0dc41e9846d0796083c19e89f108d225dc1cf82210a5d0dc61e583bd082e02d622880b5093d0c1e43c8ae3002507ce5008a47085a27fa0f8c4d508d103a60748973079503a61e580e9041d05be2f089ad0dd503a61d183bd09be255c19b846f06aa27c4018826909c902d6183820f0486084c0b7820f048608ec1e583bd01d2198c32685e10b4602d40f984e709da092c20a84570cc211443d140e98796083c12180e9077a0cf43d085a3120a2b344b98aed06e103a61e583bd067a)) (q (ReplayFast.packedGroup 6 0x22fc25288e2851f08d411284a514f108d611f86b2844b08942e78647046a1bd402786770c560744537815910b108d611a82c10e4a0a3c4ec42c1846a0ebc2378447094a271435942358cee1ca411a872508da08944a485cf0c8e11041e982c10dea0dc402788b70e7908d6112832f046a1bd439482c1900a1c5a11ac2fd129227a428583e8844b1ca4112872508da110427b8716844b0894323867705820cbc4f48a4909ba14341f442258e521acc11a8717047e0892160c729057f1acc2748716847b1c94210862a835306a4373415b80122bea09ac13502b61f5c15f87d882b70b041628888826b22143e982cd110d0436086829c822b24ec317410d9622082c086846d0f8d044608887c8821b260c11e810d08fa10ac24d410d845a04345b241118c6e056c531862e821b1214369810d16421982086c57513061b4c0ce8b111486044423f823d045a043409a8113090a076c0bc81148aeb290c24280f9118e001c0078575011518de313815b0c890f0e11a846d094a246a1bac09b06ea275c1e145f993fa238a2e9c15713e5128e2e985f903a218da1e3c89d0fce227c140889887730ea425183b9078d26b60b18161002526ae0a48b3e8a73108429c49a7823e046c04280ae933f00cc01681c2857b0adc15e44f7894a13da4c9c96508ca279a0f9c4a303e5263652781ae93170cd4146829f13d9151e085807d0389150e1598b3886f7150c1c0837b0c15150e2a183730a8d0d7e1af88d8930b01e408f42a5800e0a9219dc33b06b125fe23f899e8ba707540e985d292ef25dc4db497d88da118c1ea83228d77001400981630d750c8e2b58323002525de0bc893892cf11240b1829f07f1258622483d702c20fda4aec8d91231255e58382af169d0db64d98175056611b454f8a3d06da26da049c1df0125220e11a8882929f0fc41f9803313d505ae0b58ae914a5246e1d9891a92931c2c04e85ce928b0274308493b8c7a02742ca484180ba01fa0d4c73d035206b4420493983be2b5a49bc8d50b810a3e1f2828f082d24d623e848b04bd1a5e497869692670ec40548a9110c124be054829510c10bb61768654925b14ac1518358923b0f7c3ee491982a616c2489c1db0486252234bc69715c9243e0cc84e28fbf14a457f44e988860ecc11887df148a13a23efc0f30fbd0c1e1d380b9060d23c62ae88fe8d43075c17444e985de13a22aec0111421156e2ad855d0d4108961d880f3044a02a4548897091432c540a68b0a8fdf01743f746d788a21b5a216c3d9081f114458a82b3081d03a617789e7085a118c07445ff801e03e211cc10b04710e2e12181db125217fc4b5847f071517fe237824303b60cd4494847f091a17fa3dec357149a0d5457a80aa8b9b0e8c2e647af801e1eba362c3df0d890ce619c87bc8c1f0ebc530416f87a2183a074c16f01d118c61d1863112e509d64158274909f24d41034809925e047a13ac47103fa093c3e3880908a20f640a682750872120c4e4484b938227e412082330da6076c52183cd03ae212c22981c50906213c45048e38446127212ec2150276097246dc41d084e174a46bcb31138d13de11a84f6905f08c4538432381862462100c1db048608bc5968323105e080238dc88f0e361a8a466c33511f915f6231857d10c122fe2528658917b114c4fc48bb866a0a3456c86a3853e0a3435148b98762001c0548ac4916f14543da48a38412259a450c4ed0645224e11e81a28dff082437f488b838a01b412f488384820962330c661148521e6224846d11b9108e22885350846272a439c075038921665a384dc90a311240e2484b894a08fc036825c908b0234234483b868228c2419c3d308da270a331c1a30b610c8e3318322905f0554546482b93e6093a3f5c9c70ca904565388243112604540fc88f28dcb01f41ca898e893f0664372443f8fd6222a0fccabf03f2081a13ac9fb04ea10fa10fc45115b504564498115043e126a200c4630802127a411c8c7144a0da22eac5930c0e013c2ea47eb83aa1faa404cb0b0c450e2e191838b09391ffe46c892c8be727ec2f98451110519a656f83bd0cd11fb6210862c8ab70e042ad455d86f615723f5c1d10c7113f61b984fc896f17c421086b085630ac425b47df85de0e944a2839b08c612443ff4769888222440bd475d8e3a172c09786ca8e6b0b6c03b82e08e3f248412744fd83aa13f21adc46307be0a8c1ad443d927a10f2387c9f504d214ba384c2f3087919a651f86688e0b18f4376804f0b791bde38383750e3910ee21c843b07be0bca0fcc34106c207e424e46e7835220ea371c3bd16ae11fc59b46dd87462d5a364c6c90dba04c42e246dd8ad21b242d646d9916e0d2442246d787b22654464840a873b1b5c29f432981e60e9c1a182f107390c9619283288da317041d186d114062d42364c12d02561b2236bc583025e15a2182c42506091b4600783a305e22d42362c2ed124512de1ec84b684e309c41b546b786c6080a168c2ed0a5d06ae0d586e68597238c557800f05f506ce02781b2857b0af416582d08d070f64263ca190d06004a20fc7eb0fda212a1e2c3d913410a9600782a487070e0c2a6837d0a8d0e0e1c1837f0c410ca636883270dc50c1620f858685570c1415540198032005c39e40d5917a0ffc451409982f2080a01ec329025a00f404c83c5098e) (ReplayFast.packedGroup 6 0x140a0f9c41d03a326742ab41ab88da0f4c029831502c2066c1688a1a83531c7c41583ef07da1094127841503fa15442078554834f053429081bc83432b3c1f9419f920614c44fa41898ae6153c29f418586721a420bec2b315c20ab208ec4a508da114408e84c482f711b43d1417594fe19b20a4c3d313ce05840b188df05e2004a094c44108462482087c029010a043c055412582e21dfa08ec441043e067c27340d5961204a205bc99d0e02109c30540b18d121f32044c3ab04e9018603081fd0426076420e84a30f0901860ec843f02ce04443b9404380c226cc0028003133a11b415c81ef12721dfc06a81fd0dc201441ff81250162178c04488210f7620b405b811d1212004c2578015005e010c4b6873d01361842092c061127200144d986e1135a051c4bb892111d502260308005000626cc0fe899d0efe01441ff83fd08da02243fd812510010226030877f133a26cc0fe805107fe0ff400281ef08da0ae404488af115a049608e89771242114a08ec1490d6e236206ac00300c2001449c846d00562564075890302ca15ac46c820306c601c417140b181620184001864b000a11b406a88d906c601f417140d580c224e44d9800501aa058c4be80ea81ab01844d989771242000c32588bd03b102c603080030c9624e44a8820501d609040ec4089824a2bfa030c46d00c20f4400281450d362b2415989b7065501864cd8004803310640284005905627cc4ce862d08da01845368a8b07a226cc14380d5067a01844d989d5151611b41e8899d04b620ac536828701aa119c263817513e600144f0848b09121fc40018273003201f431f401985f20d0413d82b307f60ae431f807100f6022439580c7068202c40718361003206a43178a850c79006608a81a7103a074400c8191078e047443540898112085408f8601107e210c0c687c481ab061c4e44061800a000c06a844f02f60764030891e82f7267441580d5089e0014001818902f6126c0be81f7048210fc3f98191112905ee23e8b4881ab27cc001817b08a603520bdc9f3000a000c0ec84530a8227e40be40d581aa064c0c787e881ab1fe40c8889a80c307644fc825302fa0612002c99d105627cc0018005021612fc5878449052e0a1c4db83d102f201842d881b7031218b2030c449000a042c58783d102f220ac4f981b3038618b40c28061089e035425280790432084c5b4820081ab126c1a582431311000e02280d502f60b6400189f3133a085410c836d117905ee022800307f212243dc825b097e267424583f513e60f5c1ea882b00ee01d403981a105ea01ac4d380ad0c02107c0d4863a81ab000c06a817b07ea29b41eb817882f70354035800304b620ac4f9899d05b20a5c03a8073036627840bd847d091224d41e7843f1166225445481ab104905ee1f989d5112225f40bd41b38216214206ac06b0006096c41589f3133a26cc028807700ea114c3f280d50c0e0b5451f830080070114001840313660094236807712b203ac0d9892107e2114c23e849902ca0d7c16d41b3800600944ac80eb00e6100c4d9899d05aa0a441498287136e05240a38ab903e601ac236866d13ea114c03489f9080a085406a81b283e70a4c0018025050e2ae44db814702920a4416a895901d601cc03584031366267423682190cda27d4229806901aa10140d9c0510a7615fc424400388da000c16a83ed107503563bf83fd01a9000e20181b31272248400789b3133a01ac03b89470892000c17a81ed80d6093c0e7c0510efe0c0430381710d0906ce0078403004a26740d980c30ad6081c022892100d601d410c800d112609445168946836726740228214832f09a440188e4825323941b3411d877e0e1c01f411789f21f1a078c411082a161a05cc89102ed024612584ad08b50186229854080b7016c4c082370cfa021403084e3078226b2030c05b130208dc33e808500ca11b403089ad05160c6432a89c704422642030c05b130208dc33e8085012202e4030895914660a2c009819701f902e65ad823700b619f44c08085012211b407986e51025016e05c805b012211b41e98514812302441e98315135a243c009409185160bb202dc05b012103a64c88ab6812308dc1d98065023a02e423683d301d2024447d40b980ca0ecc11b846d022e246c02d82fb000a1aec07880b9023a125403c808710aa26e202dc4490516016a08bc07b131d03a64d685c880a3089436686b3022e173c02880e90e1604a439086771292132c50f804d142e073417487288253014411e844908da1acc11786250e2d03a638b867700a2089436681170b9e1acc1d180e912e625e41dc80950e42132c4a180ed09ae1732074c0510d6603a439440518c8e045c0d986771292089436681170b9e1c5c0f484d909d6073c094812f00a21c820e7c22502821b320d9c62b0c8e045c2e782250d9a06cc2848129025e1c8402887168367191c33b8159044a1b340e781170b9e13ac26884d9036607b431486f4822f08f4394822503e61c8435986cd13fa11041e9864703a6045c2978adb05ce113c15f86f5064e116c28f84d90a02141c13d83f702ae079c33b4117832a19dc35989fd0c8e089436683d30882045c26e84ef028204a438b847903d1045e08b898c83e71c5c35981f30e5108d623f847d046e016437e8378844b0a3c11286b3046a)))) (q (q (ReplayFast.packedGroup 6 0x83411b83d3078a111419a81a508de23c40bc8b4f03e2005401880230052293415d80a9167a185423f80b3086210d40c1815100fa00842608a0480430cd459e8183027e0f4c0f7834706d60b6415c8279019600fc13b80b105f2072c01c8909095e0104010418384ea04fc10c82390efe21f443687cf10fe20640c183030c0d03ae4d0809901d50836085833508de2d3c0f880a9041903ae1ef83e1078a0cd42378b4f03e203ac0188023057a02d2075c10b066a11bc11e81d7041902664d083e1078a030c04c824101d502664d080a307a60262065c0cb102a1f2c43782ab10e109e64ee85390a6d08de222833508de25940cd8b4f010a043c47f8614841b111446a88ff0d1e02aa04cc0c3001e003419a84e5000a23f449484f908fe11d404c4207844624a2093c5fd0b2604bc31040bd8c0220e2002c0c303fe0014093834106d2031c049800f15c213e416980bd090611bc23584851222081c1c9831700da038c04c42078186031c04982070b42244c07d4207800a02f4237891108ba030c006834109f2031c049836903be03ac4c38497132903ae0bc8206817b030c1a084f9000a031c04983690d3202f44b4839108fe123412188e3046e126a05ec0c3018e00140ff8127122227dc13c80bd041a0184085807901d509e60038341001e030c27c800d16ba0c8a0ffc2d515c100160ff8004824f031c0498341018613e404584ed01f5026606181df001a0262063c12701860d0427c80c7015a11bc13c80c30682077c120884e84f3030c006834109f2077c4ce809884731b241ce41f9860a02d2093c4e508da031c06181df015a0a641a882a0818f003c0068b4f018e049c0fc81ff88da0fb456441f9801a001c0b4812781860834006800711c200143e340eb889601740e240c78682077c15289a30f5d010e1ea8278806f0014015c02b04860a0c2368037001200440a58ad112421aaa01bc02b133a090401b80c70432010a063c2830db5027e03d82e4806f00dc015824304820a0c236802f146a031c060895f160a168415780450ad623fc234809f05ca0cb424a83eb04722d82063c037005609044ce846d018e2b244cb4037805609044ce828308da25b453b8335005e23643e0895711ce273c061809880570a0c01583d107a600dc3638928806f00dc01583d307a2267445f80c787a6055c06385e101d60a7409f80ad03fa180429e875081d71ad42ad84b4818f0f441eb8163043225f201bc02b07a21194063402b850603ac0048025005e00ac25284ed0dfe267423687c102f207e423481db03fa1ab2015c02f12d6058c2368ac9133a0ae43e081fd03b200bc012802b087e07fc4038037018f266c541408188fe120459a40378182031c0f781db01fa1a9401b87f7105221740408866806f049c36c8349006d049e39e8835106e1f0c040c08115f100de43287f5104e216c093803715f107fe10c88b51162210c3f9834901a215e2075c99d03fe11b456480eb12050a1e03582dc83ff11b4564856b002611a40a281ff040e0d844e04283933a11b414382970ad60bb400283ed0ade0a0a176c297050e15ac148846d05da2b444f582f513ea110451742f5848611b41768297050e2b4435542ed87da0012141c297050e15ac23683ef07da253c234814500860864252824103f1098e252833d09da0ef42d08b2b13e2269456682af0ada254c4cc80c505ea10bc242884484ab1be448086a482bb0f345268a3906ad056e056806b00e6269a0a1c32f05f504b6198825481a70f64259833513a20f141d78a4d02b6145453f81e4807f0cd41a38471007e050c0ae82ed025a034c010415d8496057437740218fa21f5c3d987d50042098a069c18301a621d440b887701620a0c1b2887a81a7034c40f4143835205742b8403f8aee060c00d82ff06b6034c0a1803e86b721d440b830310ed0bfe45282ff114d0bb6176815d0b6d0d2e04680c4867f0cd44b588cf06d50cbe46a82b682f70eac0bd42fb85f602b2195c00d000e23d450d431981061f7428a430f861e0cca175c2eb15e90c56208805081e303c42c28301883a014217dc335167102c6058885285f31f6c34f885685db166423b859685d700341ae82a481df03bc36288cb09aa110c540849308710b9e4ce82e38ac60b8c20e855e85c70b8c2b1824f08820f4c1278425082a02d4207856085c707f42b141818192060413b42db92d211fc0a84277933a1534591827716d6151213bc99d0a9a0b6c171838303a209da171c54d03520edc41542db8a9a0dec41581570a9a12d40d440f381e60462128c4a504a10b661ec891c851f0cdc14742d18b4e03ea166c29311750b16222849e83f3119c0fc42c187a60d6a138c33f04e100f61bf803c857f1bec37b428f801e1b42145c3a505d509de4ce821e84e709dc50d425b92d2088e23f8474843f087c1278604843f1ba430285e710560f4c22081a10cbe1564298821e822708cc0cd89a5047e1a841118113044d094611f85f88497176c33941258426049208ec451129a047211ec3350d2d08de12181db11e60f34539422587a6002c14f8a0b13ea24f44474205810e1194233847f08fa1ed44c5835484072cc440841498292014a100c201133a1aba100c4270bd507ce00780bf056e2b8204cc21901310746149871e835306a40f98552835306a40e841f7894a) (q (ReplayFast.packedGroup 6 0x100202fc93714fe017c04289d080bf11bc19a846909e6256420b404783f6005419a8009000e002c01483af00be2954307402f83f608e409f8005042e2bac017804703f60054014844b0125011e01781fb047204fc0028217002a0cd44618028805f07ec0028015047204fc10b80b30dd6011c261862c80530ccc1928880802b001419a846f002a00bc14a8029055a150c33c817d001a25cc23f808d0d0611d41278718805301dc002808b005e0a541428293002a14cc08584a504c603240eb80288193022c064841d00ee005413187188193022c0648445005e0a4c00a846f04c6237408986a88053111410a80291115032601780150526022c1318712813f242c0e2408b83f6022c20e808b00ee0c52045c077002a00bc1498295050a001419a808b0cea1b2c2c3871d0d62027c54e823b165a1c5204fc095012e2a9c2e5408b8d26085c3d0838101e101de00a8005094e0842017c09f12d6022c4bc8a77002a14cc00288d5024200bc17982e5079205fc4b5892908fe234c10b8a7711ce14cc41981ec805f29dc00a808b12d6048419a802f139e020c04f8005125211fc469821713ba04fc06580b300ee0322065c96b14ee005404588e71065027e25380cb002a24a423f8005021608544bf83bb013d032e0eb8a7712d625e400a808b036a01d4017892908fe001419a89dd0a6604fc469821711aa273c1798083019202cc29780288167093c2c4408b925211fc00a80050166234c0028015079224a4244853312d629dc045806f0c2a2314059897911aa0bcc037827500fa031a059c1d70117042c494848912d611fc0028015079206f40e288c500d601b448281810116129c10a81808117234c10b40158a66042c19a846f09b60054494896b12f21224050808b05ee02cc06588cd12c2187447880ea8197122408582af008615740e28071050d02ce0eb853300de00544948489000a042c486807d01660acc4bc808b05ee093c4ce80c78426073a059c07d002a011416e408b802a25e4299808b01330044013408b802a233400a82af0e69005619a8b450a6600141498285002a022c04c847f07460d4c0138a29016601b403c82e9133a1ab4060c41d0d5102ce4c480e4804f11141f08026813325a4237810b002a0c4c0458445050a0cd45a284db0a660014338858103321a9c3848493165a1b8a045c08b002a0a141498335168a14cc1d183530276111408580290b62066400980bf03fe038a045c015088a11bc46e4029888a05a40a5802783321c2200ac335005213e401380150526042c23781530b6211f423a87c68053136c013801505260cd4085846f02a6053c2d8847d0912036c0a887c705660f6c2064027850a160400a828505260cd4085846f09120d4c2d88135017e13e419581a2802b0a4c19a8b4508de148a002c005002a00cc017896a802b0cd4237808b0a46001604580b3066a00140608027022e0052013c005018200a4085833508de25ac1aa84890b6209c40a98b4e802b00540028b070182022c085851d15ea099c0dd8b4f002612240168027038a00e603c80e2802b001406083350a662764295829b018d001600a833508de032c29980050072028c4978a77050a004c5a58153105e1aaa01cc0cb000a0cd401c8355149a02aa01cc0cb000a0054085833508de12241a9838b01d500160458029002a042c19a846f12d200e44b589a1154e122414a800509e6026209ac96b052a004a063c029066a0dac13382b7066a11bc4d086510ace031a075c9190cc5032e04580b30dd1024e1d7851a811700a44d080eb0126022c22480cb01861a8c1fc40cb805226840758350812703041a8408b805226841f680cb07aa0cd44d180b3043205e409a8971135a022c07d809282f30fb42be4135819603ac01489a1124a0d42075c335052625ec01b40cb88de00a419a89a313420f5c1ea8967064502ce059847d08e902ce085822308de128424740ab818e02aa04cc3e30ffe2462014c46500522bc404c40b18202174204cc02903be07740ed801502160cd4237896b06aa23c42448662805300a40ee81df00261a8c14284e480c70ebc0c2402983ba076c00a802880bf042c19a844b00c6230c01781c28053002c0858335149a12241d8899f119a25ac4738662804701e42e14015866a00540ee81df004600a402f8acb002609bc58389ce80bf005423281dd03be008c014844502160cd423784370026017c1a98267062612441b3405f802a077c222846500460cd4237805f07e223c202fc01508ca00a40ee81df00262a5438d84e48053008c2228031005e00a402f83af0a8e0c6a02fc0230062081c00a81db004600bc05486dd04ea1ab2011c973002a076c0118335118625ac019827504b61ab201fc445021624ac02f88b914ae08d2011c445004600fc11a892a807f00540ee81df0216008c009803f04ce02cc58380390b8226a40ed8275051e02c409f86df04720262059c33503ea0b6a058c01503ba077c011801300721c6c10586e8813311140588099026902c603e85fa813301ac439403f802a077419d4039850a25aa011c01503ba0cec00a81dd03be1a8c0b44015802a26841ef83e1078a25ac4b4847f0046030c009829507a611d420b4023802a0cd4553896b134211bc16c8005052a07c2010c3c513420f4c20b401581d626841f083df0132) (ReplayFast.packedGroup 6 0xc5415f403f8832186a01cc4b50ca500be4a285e2805b03ec07c8007005d003e2c482e7005a161c007856904a2047402884190a9900b6173800f0ad2129411f8411101a0142007c57b0b122dac171800f0b0e091c1e98039007e076c10b8955005900fe007858708da19b201cc2e3001e161c22083d308da0e8c19b83cb02ea0e8c44b832911a9003e0d480390ae600fc2bc827f150a0254300800f074e08c4079403f807e2554173403f8a7e0e8c01c8b6b0b0606a42c489730c62057404a8b4d0996287c043818912ca0b9a01cc8050b1100b6056813f047202f2013c6650b3e013c3174023829228ea010c42d088a018200ac47100c1003e2b1809b0d4900362dc86bf025e1bc2004c015000a042c237800d088a008c10180090762136c0078021159a009c4c2803f00ca06dc1608b150f7e1c22013c0210012136c006844508de00140118203066a02a4051810f002623fc0cc86148043042c004800d08de00140118203066a24cc57580210146004c47f890f004d00861d88118801f042c00483b1001a11bc002802304060cd4007802112662bac04c801301460462010c00d088a002426d846f000a008c101810b066a00b40108860805b02a4051810f013e004a010c00f021600241d8800d08de00140118203002a00fc16085b31342023c0f289ad033206fa007c00908de0cd45ad805b12b6148a004c00d001e0f140048005002a11bc011820307b211443538013011e2bac2048445127e021c01080d311c90086009846f005a2332007c10b001a11bc002802304060cd436e80470042003c01c8b4e808f008c0068009000a00542378203066a050c496833f07a60d2c4d0403991b20f84162400f801211bc002800d0046080c222801502160cd4496895d001d00b61ae8197107500860028015001a2674011846f040600844d0844502160cd44b5895d06320792010c3d307b2105a004c015133a003400280230012001c0f28020805300340118445002a042c252864d160600a411284e4805311bc002800d0046080c00a844502161294581864d005227d42724029805200340858445094a19345818099002a0bcc009802d066a11bc24b884d011a2bba016c96309c900a608584a5133a00140eb825d04b1008e006819b0ab20054002810b066a11bc01183af0c9a20143f786c511b2295454082b706ba2b1c24a802906dd008e0068023002a26742ac89fd082d00a6512896503c60312011c46f066a003402988d900460e8c57583dd0951008e006819b002a042c19a802308fe0d5c1aa85ef0e1e296c232826913cd008e0cd844511c610ec24b882301aa264a007c1f3008d00364ce800b849e001419a846f0016136c006866912aa256c31988d90515003600584db03f600540028335001a085c007807b00460c942c48aa701ae01cc42f87fd019a2302007c00b03f600540148333005a016c00740298016136c002800d042e07ec00a80230052162436781310e4500b60fd8015066a11bc19989810d0226e45ad80a311fe03f414482210fd5003e03e800b001a136c0fd8015000a008c1928217001e2202011c4db000a0cd42258065059626ba007c1f90d9e1c540988b54801b002c1d8801510f21ba2005c023007200440fd8015000a0cd4237800d06ba00b4005807d00ea084c4e483250efe00a43fe818b024d002e011800f005a07ec02a807700160054244830f12d2036403f400b8046003c01c800d001601541ae8b4b05ee017c0858a0680ef008c01c800d06ba003c5a582f700aa017c005810b066a0d542448a0680bf003400580bf0026042c2248959051a010c0e089a112d60d941028a1280ab008c0078039001a002c1ae8015066a11bc1b5805504ce29fc50d82a313461f7202ac33500460dac01c800d001e11bc1aa88fd08fe2c0413882b504361962016c0790046003c01c800d00160d745a5801105ee005403d80730059002e0858335001629344668489141100b6272835d000a06cc290821301ce004c1468043056a031a008c1d7027607da007c02300720034016801508de004402a800f02de286a02ac449001a00b45698012805b002c01688cc80230054272400d802a0cd4004800d002229ac0f0892d014a13cc1d185648073008c085833508de017c4ae8039000a021403b805f002a042c19a846f011625ac075805509c9022e035846f157600b40368b4f1015021619a846f102501de02f8015000a042c19a846f0c2a070446c807500ee25ac4e880330b660fb410989a101ce079202fc44b00bd01de053833508de23640b4805588de0cd400280a111b2029c0234039802a0014085833508de12942a5881300be237402a86151602236401c80a70142011c478403980ea11bc4b580330b660fb44d089ab0071015608584a50a96017c0eb805480bf0054002833508de12242248a4d0b660d5202ac10b00d6001419a846f0b8606f402a88d90bda011c05f80a101c5011e237801303ca0d32011c005042a008a017ca810bfe089a011c10b005e12942a581fb002a0cd423789df1026193c07d804700f201b40118b0108921ef2023c3250666097c0378869005202c441840238216008a017c1fb002a001410b813f047200a4002821703f604fc11c802f008e005402f80f7126e2b3419a846f001a0214047896f08d20f8c07d83bd048a))) (q (q (ReplayFast.packedGroup 6 0xea034c73100021ccc39681ad0906121c0e2846d08de2444235875b04ea0454397404b80b20b4c39b82650642012439880010e660bf4188872d003e12e427a804a808306340204065831a1f7c00f4049809211b423587c700b20acc170405d87fe014202dc3fb0f8d0126019800108da121c237848302ce15744a082a70622027a01ac15f16310076236845d08d626c437440018002075c000846d08d6059c02a81110eea094c12b846d02ce11ac088876700022c6c242848708f6249c48f894b08a201bc016873f018a03ec2d281010ec9000601a8001003a120c2438b1b08ba117c037890d0816016424b8a4a806b000400e8483090e06942358213163611ec3c9849b129601e403e84510ed601d4037879b024616744868745006a1dfc02c801703920acc024879915860b7200ec46b042611b423781670eea0084088400180f22c6c236846b00c201f40378075034a1ba41fd846b08de117c15c82b3160a08642c787e10ed61e6c3cb831f04c2000405d87950ec613ec06184bb157200742fb405988d611b4374405588de0082021c1110ea50086127802100b21074021860d08361c0a021c0590086107402d8055004201742e3841b0b210176520869280b7010c125800300aa016420e85dd0cce166c27e865a80b307f423880430006008402c821310561da43bf81570c3e12d42eb405980b206742978a6b00422c241e980c680b30f4c220846d00b214bc0d0827280b3066c22083d3014a20aa010c1fd049e008422088a08043139412781fd08e2000c010405580aa0164127800308e2018422083d308da08c449089f303421ae42a485310452218c07789ca80b3093c4fe85590c45015602a805b00ca07f402c841d00b611cc29384d900062cdc32984b500ba07a202cc3bd00b101760ab80950469015602a805b80b2093c1e9844100b60174177843d13e5017602c81fd049e0f4c220805b105610f4001846d00ba2c2446c405d928e05940f28469071e0e540408b3680b7093c046882b02c20ef41834059818207f4127805900b602640bb8b0b0086187c02e882a80cb010c343405988e2000c030804300ca01640fe824f07a611b449089f3157624f44fa8a8f01690196127882b010a01760ab8415096a02ca02cc377011d0156001801480872dac01cc425003100a6004802c8007000c09e80bf019221e4001808902c200a401c81771616032405f887900060224021890703ae02f458040398f6e000a014c0430052032405f887900060ea40bd84490072034c120806904d611b41e9892112ea1c3c03280b680870324252823f03ae13fa014c003027a000c09680c9094a08cc0eb825e800702fc0648029089207f412788a10006180a014c0c903ae02fc41580c9017e21e401c80d50086015401483b510820c3449040298052032202ac043019208cc05f81610892033443c80390346070402e80290769010e05f80c902c21124066804303462ac2021c0bf094a03241e1847103fa08cc06a825f042a058c0b08449019a11b401c83d300b201fc199888d00aa035c00989b70085035e07485e881ab04dc05f80c9046611240fe81a710f200e438f824f16160fb430180c703a20ed2069c1fd017e032443c84a5046611c4069825d122d034e0eb80c8819b07f4064847113be004410a40c9849e02fc08e83d3018e00e406480bf105624f448189f5049d032e2368947066a23640b98af706b1032605f882b1552032414e83d3088200e40d0819e819302fc4158aa9094a08fc24d89a513be11b4043822d007211c416888e9107a23b423381e3088227141da8af7042a240c47e40c7951e180a062c809023502fe01c84e50572006205ec07115b9021636b84de80730ef420e8085094a093c4808b6b0d1a09d40ab80bd0a3200e205ec4a51202093c346827502ae02145b5841d04661114581803980721a54100408588da12942768901165616841de856d010a20ac46889ab0cd902161e18084816f21344b140b3884e177a058c5f5133a1b02052c1a10a61023e1be80b6811b058c415408b81161a944aa86f88117095404580b70d8216f4097870d011a0954360866b0956055c0af89f30e0d023612a86c1011602dc2de812f034a08ec0a084eb0df21324268880512961bb43828481020e16a40d8408b96d61be2016c22d107a08fc480829d01f2294401640859202186203bc46d116d01964778a5f03c9017e22c879a807f013c5104019807e006403b805f010a20ac0ab81e709c214b4213847300ca184a042c99d010a20ac0dc824f084e1054094861680ef00fc00c841d0d52093c2ac84150e2101961b980090c11006601f899d00321c6403b82510d5900664ce86df007e017c28b84450c36108438a806511560062032c61b08421c541e984450df20194356822f033627f446f8a710b7e1ed410984ce80cb06ac356403f80be2674032808b0d86023401f87190c822b6c0ca80a4807f023c01f8050814b2a24049c4d3035d023e2288718811b2674030408b80ca26740428061049e1c7c2a4829113950216213821e80cb267405a8065010a093c2138415023a185a043caab021a1982042c03f00a2047438c406580ca01de30d84210e29019620e824f082a1c4425284511616102424d82b1047e232202fc99d0cde109c2ec405591ae0bca023c0f10826) (ReplayFast.packedGroup 6 0x6c04a401380b6092c0108071018204bc042801d005200cc2f080df01b6110c069804d03a6118c0668923033a083c0098057062d0076010824b025e03040148099020e1334278801c80e3092c12380c1005203b42f081d301be0264013832700de1e34038874281bf00cc06d80de818303040424019815600fc1cc801881bf0e6c00c40dd873e006206dc2ef00310366178801881af0e3400c40d587120062069c0f5003103361a1801881930d1400c40c7874e0062062c3a30031030e1d0801881570cf400c4031806202aa016caa9005903062f08559017b02f4028401d8a12007205fc327013102f620c801c80f311444a6406f8042009c043812f00de01e403e881a806b000c00fc559003d003604c8097001a00d205dc089025e01ea05bc019100a002a01fc3bd0031000e001803e8117000c04540278006009a05ac0030639003e001800e801b000c006405180060142059c003127502be00184b6815b000c19240a5800610fa04fc003101d026e001868a8133000c332409780061afa04ac0030b25023e00185b8811b000c2e2408980061652043c0030cb9021600186568107000c33f4081800618f203fc0030c8501ee001863880eb000c34e406d800618d2034c0030cf5019e00186a4807b000c2d6403980061692015c0030be100a6001862e8043000c2cf401d8006178a008c0030bf9002e001800b0d9e00e435a802d00060044007801d00161b3c35a802913be1c3401c8723004217443168215007a212c01580b48023000c00586cf00221ad2014c00300161b3c35a80290073000c01c400b8006002c391803996d61c62005c0030bc200842e8800b0e1a283426c84eb070a18b2005c00303f61c8c00580030042174409782470e3223dc01c406580061ad2010c0030d6a000c4aa8718803b000c01f87ed0007109c0014017800a0182001c1fd0006007401040038006005c2f24015888a16c2001c0210012000c00a404d872e0062022c27d016900fe01f800f0cea01942e5809700ea1b2c095805b027e132c082875101da006457580ac807f00fc26d807500b61d742e5803f0e3a01143798327009a0ccc00486450eda013c036874e809b00fc2e580450de6002419a8645168a013c03380190e8e0e8c06d85a0807f016c38e80750cea1b2c383803f00ca172c04e84cb143e1ac4026872705d2073450b403f807e01942e5403f8cea027402286f300b61c7403a86cb0c8a132c01f40458b46006403483a500f614cc19b8979067229341758b5713e2011415b407b8e0e01d4034875d0b960e9433a805d13dd01d6358806b92020062034c9550d61019602f86b080ab113402a405f92aa006202ec0ed1685016e5b580188003000453a40598002021a02ac0011565012e00083ac8093000455240478002061a022c00113c9010e0008a648083000446e403b800211a201cc5e10c921b3c01ac5b503d1008e0ed802280670e9400c402f888202e200cc039133a006200ac3e50029009621480b480330064214861a803b10940e880b4802f093c31180211616005c2448443088a09d40a2833502d5005e0f7824f1142188a000c0170906121c000846d02ce00944a08147164900060198055003a005c000846d090e11ac2378483007601043c7877d006a063c30885e30222026c0de800f029a2d9c0708209005e17f2020c133006500ee0198059002e0b5c09980010f1e11643d640358f02117423587a9081a0172019c017090a121c237803302b6120c0008487006a071402a846d08d6010a01ac06b002d00ce02c8055003a005c000846d08d6117c06e80df0ea61d5c0c7862707ce2c9c3af402f80021e943c782490edd007600e802f0066011400b40338f3e005c236846b08de117c2dd80af010613e4023402f816a00bc3cb82c30f3d00be05a802f0f2a0b243cf402f802e11b4237850e803b00043c1805f0662016200dc021005d005e58d801d08da11ac3e3800100361ccc00b878b059e02d41fd84550f22101c3c382df059e000401987710b560c7c0e3401b87f6005c01a845708b21ec420387a7058e02d416f801b006700cc3f1401b83260004236848708d6120c3bd801b02061eac185874d038a06b446d8110806b005c22c873a802f016400b8b1d05c1007e2088300802f005c02c82d3163d005e00f80350076012402c82d3009601043bb873f002e016a020c4830002121c0e2846d08de244415c846b0036010425884bb00b61d240d6891501fe1d6c13a81150ec1016e236846b00b60a02025c049000211b423587870ee2064400d805b0205007e01a803b0092016416982b900020bf4188801f0f0e1dc40c888f8803f064c00f87770e7e005c154401f8036010425784b109ea12ec00f85050e9100d601d805905720124000803505fa0c2418887790f1201943a5403580e211b423789110076012402c82b90002121c2358483038a012c3ad827500d21dc43a087570e0a009c01a811480d3012413a84830002121c0e2846d08d601a4088873e80d3064c024827508d61752025c00101fe012c3bc87890e96063c49885291229012e242846d090e11bc1348513009500ee024848508da121c237803b0e7209a418583090a2601a4025c07b023d00ee038804b00b20b4c39b80490e62000439982b908da11ac396806901fe245425e816d00b6)) (q (ReplayFast.packedGroup 5 0x1a4004809b042607543ce807d0f09002604283d3088a129402080c7018a035402584c500ee01440b88754800b26b44f9400387a6008a000c05f000a000c004800f155600040458061006e006c0ec80a500c22a1413d8045001a2bf459d875880130024007c0590005002600080810112000c002807b155601fc05d805d00062aac03f8243000202040ed800514e608ac240849b06ea003c0058a8308a20552001c00500d6016c00080030112020403f807b014a285a001c00500d6000c004803f0032002c2f980b500a1002602d80010116027426580ab007e0064026800b01da036c084804f0019000e002806b000600cc00a800a800711fc02d800100060224059807f03d204bc26c84eb049a08ec01f849c800711fc01f803300161274008823b14ce000a002c005005a01e405e4005810e00fc0094001933a000400286e88003000400480ca8003005c0008969091200141f9816f0d7900064ce8001042a26740078005002e26a44b780ad0666211c00f87fd01a2230200fc073000a26740078017135225bc0568333108e220406788c0802f0024062801712520fbc1f686b91341005e00b800506a2268400b803f15cd005e0628001002e241419a8a6b12520a342c0401793e626740324005800a000419a80170a86028405382b308c2012200bc99d0f8e03143dc4005818a25a2000c0170002001419a847508fa11fc35c892913460b32000c01f0016005c002833500021c6a00fc017053e24840054017818a267400b801f14ee007c4b480a301520084142851100150086010801f04da220a010c969003e028c19a853300c6010c20b401f92d2007c0188928803f007c4b480a112522c1c13380a70a22019200fc005004225a449480311146018200ac0970022000c00a807b02be0314063809f016209fc1a781ea802b0044001801f0135004600a80c50021005606180c7002a092c01280c106e200a4013806f03a61d0a00ac0c5018e030c00a803908fe00ec24e823b007a074c03f8a23010100f62e985248077031c06185ae807311fc046808f01120c9c0e9803f09321274227823b012100561e980150047237c02989e701b226b200ac0c701860f4c246847f0072080401d812f015600fc24c849d01ba08ec219858b0029004624483d3018e01dc01e809f012e026c00883710daa01ea008c0230ab202e40418051024a0042025c039013a019a01dc47f0b1a035c24e821d0075009605f824a80430094010804b00e20a72025c0210462012c02b805500c201c603c87c68097012c01240578042110c09c402580c200860108035001500864fe800a803b1064028401b804a) (ReplayFast.packedGroup 2 0x267405b80030002000c015801d010a01b4015815900ca11440578adb023a0654049809a8007002c0018035015d000e22280030056001406c8006800b000c0158445000a001e29a801c800b000c02d820100ea0c9c01583d3000a001c0648047005e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16161 : (runProg 6 (evenMask 217) (s16161,get4 s16161 0) p16161).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 18] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h54 h56 h61 h64 h72 h84 h90 h107 h108 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u67 := (R u72 (R u71 Z319 71) 72)
  have u79 := (R u72 (R u71 Z320 71) 72)
  have u87 := (R u72 (R u71 Z321 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u8 := (R u72 Z334 72)
  have u43 := (R u107 Z2189 107)
  have u116 := (R u52 Z2666 52)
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
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s16161 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6847 u28 28),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1390 u123 123),Z2651,(R Z5132 u84 84)⟩,⟨⟨(R u1 Z398 1),(R Z7448 u28 28),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1734,(R u126 Z3203 126),Z5444⟩,⟨Z654,Z1928,Z3661,Z5772⟩,⟨Z971,Z2261,(R Z4885 u53 53),(R Z6434 u108 108)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6972 u28 28),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1490,(R u56 (R u52 Z2679 52) 56),(R Z5176 u84 84)⟩,⟨⟨Z470,(R Z7578 u28 28),Z470,Z470⟩,Z1760,(R u127 (R u126 Z3291 126) 127),(R Z5544 u29 29)⟩,⟨(R u7 Z710 7),(R u7 Z1990 7),Z3829,Z5845⟩,⟨(R (R Z1072 u69 69) u87 87),(R u126 Z2377 126),(R Z4967 u29 29),(R (R u61 (R Z6555 u28 28) 61) u108 108)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z7107,(R Z164 u8 8),(R Z164 u8 8)⟩,(R u127 Z1586 127),(R u126 Z2803 126),(R Z5290 u45 45)⟩,⟨⟨(R u107 Z529 107),(R (R Z7759 u28 28) u108 108),(R u107 Z529 107),(R u107 Z529 107)⟩,Z1825,Z3382,Z5615⟩,⟨(R u1 Z814 1),(R u121 (R u107 Z2125 107) 121),(R Z4755 u84 84),Z6058⟩,⟨Z1126,(R (R Z2475 u46 46) u64 64),Z5036,Z6726⟩⟩,⟨⟨⟨Z291,(R (R Z7253 u28 28) u108 108),Z291,Z291⟩,(R u1 Z1663 1),(R u121 Z2953 121),(R Z5358 u90 90)⟩,⟨Z589,(R (R Z1868 u108 108) u116 116),Z3570,(R Z5689 u53 53)⟩,⟨Z897,(R u107 Z2228 107),(R Z4821 u29 29),Z6142⟩,⟨(R u121 Z1279 121),(R u121 Z2551 121),(R (R (R Z5084 u53 53) u84 84) u90 90),Z6795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6859 u108 108),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1426,(R (R Z2660 u116 116) u123 123),(R (R Z5149 u45 45) u84 84)⟩,⟨⟨(R u65 Z422 65),(R Z7479 u108 108),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1743,(R u126 Z3207 126),(R (R Z5513 u29 29) u45 45)⟩,⟨(R (R Z677 u30 30) u46 46),Z1951,Z3708,(R Z5779 u53 53)⟩,⟨(R u52 Z977 52),Z2323,(R Z4899 u53 53),Z6510⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6988 u108 108),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1498 u125 125),(R u56 (R u52 Z2685 52) 56),(R (R Z5183 u53 53) u84 84)⟩,⟨⟨Z484,(R Z7633 u28 28),Z484,Z484⟩,(R Z1787 u43 43),(R u126 Z3306 126),(R (R Z5560 u29 29) u45 45)⟩,⟨Z758,(R u56 Z2047 56),Z3860,(R Z5864 u53 53)⟩,⟨Z1079,(R u126 Z2386 126),Z4985,(R Z6638 u108 108)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z7133 u28 28) u108 108),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1614,(R u126 Z2816 126),(R Z5308 u53 53)⟩,⟨Z551,(R u52 Z1832 52),Z3452,Z5636⟩,⟨(R u65 Z845 65),Z2151,(R Z4762 u84 84),Z6074⟩,⟨(R u7 Z1146 7),(R Z2502 u108 108),(R Z5043 u53 53),(R Z6754 u28 28)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u8 8),(R Z7357 u28 28),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,(R u65 Z1692 65),(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z5377 u90 90)⟩,⟨(R Z597 u108 108),(R Z1893 u45 45),Z3613,Z5700⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R u107 Z2238 107) u108 108) u123 123),Z4836,(R u61 Z6307 61)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R Z5105 u29 29) u84 84),Z6805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6895,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1441 u84 84) u90 90),(R u56 (R u52 Z2667 52) 56),(R Z5155 u84 84)⟩,⟨⟨(R u65 Z431 65),Z7500,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1750,(R u127 Z3245 127),(R (R Z5524 u29 29) u45 45)⟩,⟨Z685,Z1963,Z3759,(R Z5823 u45 45)⟩,⟨(R u52 Z986 52),Z2334,(R Z4915 u84 84),Z6530⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6996 u28 28),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u126 Z1536 126),Z2758,Z5210⟩,⟨⟨(R Z491 u90 90),(R Z7689 u28 28),(R Z491 u90 90),(R Z491 u90 90)⟩,Z1794,Z3352,(R Z5575 u29 29)⟩,⟨Z777,(R u72 Z2074 72),Z3868,Z5974⟩,⟨(R (R Z1100 u30 30) u54 54),(R u126 Z2393 126),Z4996,Z6686⟩⟩,⟨⟨⟨(R Z268 u8 8),Z7188,(R Z268 u8 8),(R Z268 u8 8)⟩,Z1633,(R u127 Z2862 127),(R (R (R Z5332 u29 29) u45 45) u90 90)⟩,⟨Z561,(R u52 Z1838 52),Z3528,Z5661⟩,⟨(R u65 Z853 65),Z2171,(R Z4787 u90 90),(R u61 Z6111 61)⟩,⟨(R u56 Z1195 56),(R u121 Z2535 121),(R Z5052 u53 53),Z6785⟩⟩,⟨⟨⟨(R u72 (R u71 Z364 71) 72),Z7406,(R u72 (R u71 Z364 71) 72),(R u72 (R u71 Z364 71) 72)⟩,(R u65 Z1700 65),Z3071,(R Z5397 u90 90)⟩,⟨Z632,Z1914,Z3618,Z5736⟩,⟨Z926,Z2253,Z4853,Z6358⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z2607 u116 116),(R (R Z5113 u29 29) u84 84),Z6818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6936 u28 28),(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1446 u84 84) u90 90),(R u56 (R u52 Z2673 52) 56),(R (R (R Z5168 u45 45) u53 53) u84 84)⟩,⟨⟨Z453,Z7519,Z453,Z453⟩,Z1755,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R (R Z5528 u29 29) u53 53)⟩,⟨Z701,Z1975,Z3780,(R (R Z5833 u45 45) u53 53)⟩,⟨Z1056,(R Z2344 u125 125),(R Z4941 u90 90),(R Z6546 u28 28)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z7072 u28 28),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1547 u90 90),(R Z2767 u125 125),Z5245⟩,⟨⟨(R Z515 u43 43),(R Z7742 u28 28),(R Z515 u43 43),(R Z515 u43 43)⟩,Z1818,Z3372,Z5593⟩,⟨(R u72 Z799 72),(R u121 Z2117 121),Z4745,Z6006⟩,⟨Z1119,(R u127 Z2430 127),Z5010,Z6720⟩⟩,⟨⟨⟨(R u72 Z287 72),(R Z7211 u108 108),(R u72 Z287 72),(R u72 Z287 72)⟩,Z1654,(R u56 (R u52 Z2897 52) 56),(R Z5340 u90 90)⟩,⟨Z574,Z1857,Z3564,Z5670⟩,⟨Z875,(R Z2186 u108 108),(R Z4814 u29 29),(R u61 Z6127 61)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R u121 Z2544 121),(R (R (R Z5080 u45 45) u84 84) u90 90),(R Z6789 u108 108)⟩⟩,⟨⟨⟨(R u72 (R u71 Z368 71) 72),(R Z7419 u108 108),(R u72 (R u71 Z368 71) 72),(R u72 (R u71 Z368 71) 72)⟩,Z1706,(R (R (R Z3121 u108 108) u116 116) u123 123),(R (R Z5413 u53 53) u90 90)⟩,⟨(R (R Z647 u69 69) u79 79),(R Z1922 u69 69),Z3642,(R Z5766 u45 45)⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z2257,Z4866,Z6378⟩,⟨Z1373,(R Z2612 u116 116),(R Z5121 u84 84),Z6838⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6856,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1391 u123 123),Z2652,(R Z5133 u84 84)⟩,⟨⟨(R u65 Z415 65),(R (R Z7449 u28 28) u108 108),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1735,(R u126 Z3204 126),(R Z5450 u53 53)⟩,⟨Z663,Z1931,Z3665,Z5774⟩,⟨Z973,Z2262,Z4887,(R Z6494 u28 28)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6978 u108 108),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1495 u125 125),(R u52 Z2681 52),(R Z5178 u84 84)⟩,⟨⟨Z473,(R Z7596 u28 28),Z473,Z473⟩,Z1761,(R u127 (R u126 Z3293 126) 127),(R Z5545 u29 29)⟩,⟨(R u7 Z713 7),(R u7 Z1992 7),Z3830,(R Z5848 u53 53)⟩,⟨(R (R Z1075 u69 69) u87 87),(R u126 Z2380 126),(R (R Z4971 u29 29) u45 45),(R u61 (R Z6567 u28 28) 61)⟩⟩,⟨⟨⟨Z165,(R Z7118 u28 28),Z165,Z165⟩,(R u127 Z1592 127),(R u126 Z2806 126),Z5296⟩,⟨⟨(R u107 Z535 107),(R Z7799 u108 108),(R u107 Z535 107),(R u107 Z535 107)⟩,(R u52 Z1826 52),Z3422,(R Z5630 u45 45)⟩,⟨(R u1 Z823 1),(R u121 Z2126 121),(R Z4758 u84 84),(R u61 Z6059 61)⟩,⟨Z1127,(R (R Z2477 u46 46) u64 64),(R Z5038 u53 53),Z6737⟩⟩,⟨⟨⟨Z292,(R Z7328 u108 108),Z292,Z292⟩,(R u1 Z1666 1),(R u121 Z2961 121),(R Z5361 u90 90)⟩,⟨(R Z594 u108 108),(R (R Z1869 u108 108) u116 116),Z3572,Z5691⟩,⟨Z909,(R u107 Z2230 107),(R Z4824 u29 29),(R Z6194 u28 28)⟩,⟨(R u121 Z1280 121),Z2556,(R (R Z5086 u84 84) u90 90),(R Z6796 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6865 u108 108),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1427,(R (R Z2661 u116 116) u123 123),(R Z5150 u84 84)⟩,⟨⟨(R u65 Z424 65),(R Z7485 u108 108),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1744,(R u126 Z3208 126),(R Z5519 u29 29)⟩,⟨(R (R Z678 u30 30) u46 46),Z1957,Z3713,Z5781⟩,⟨(R u52 Z980 52),Z2325,(R (R Z4907 u29 29) u84 84),Z6514⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6993 u28 28),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1499 u125 125),Z2749,(R Z5185 u84 84)⟩,⟨⟨(R Z487 u90 90),(R Z7639 u108 108),(R Z487 u90 90),(R Z487 u90 90)⟩,Z1788,Z3333,(R (R (R Z5562 u29 29) u45 45) u53 53)⟩,⟨Z770,Z2067,Z3861,(R u61 (R Z5915 u28 28) 61)⟩,⟨Z1082,(R u126 Z2388 126),(R Z4987 u53 53),Z6654⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z7146,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u126 Z2818 126),(R (R Z5313 u29 29) u90 90)⟩,⟨Z553,(R u52 Z1834 52),Z3454,Z5641⟩,⟨(R u65 Z847 65),(R (R (R Z2157 u41 41) u46 46) u58 58),(R Z4763 u84 84),Z6078⟩,⟨(R u7 Z1148 7),(R Z2503 u108 108),Z5045,Z6779⟩⟩,⟨⟨⟨(R u72 (R u71 Z361 71) 72),Z7400,(R u72 (R u71 Z361 71) 72),(R u72 (R u71 Z361 71) 72)⟩,(R u65 Z1694 65),(R u126 (R u121 Z2992 121) 126),(R Z5380 u90 90)⟩,⟨(R Z598 u108 108),Z1902,Z3615,(R Z5703 u53 53)⟩,⟨(R Z915 u90 90),(R (R (R u107 Z2239 107) u108 108) u123 123),Z4839,(R Z6310 u28 28)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),Z2593,(R (R Z5108 u29 29) u84 84),Z6807⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6896,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R (R Z1442 u84 84) u90 90),(R u52 Z2668 52),(R (R Z5165 u45 45) u84 84)⟩,⟨⟨Z436,(R Z7508 u108 108),Z436,Z436⟩,Z1752,(R u127 Z3246 127),(R Z5525 u29 29)⟩,⟨Z687,Z1972,Z3760,(R (R Z5824 u45 45) u53 53)⟩,⟨(R u52 Z989 52),Z2336,(R Z4919 u84 84),(R Z6534 u28 28)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7023 u108 108),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u126 Z1541 126),Z2761,(R Z5223 u29 29)⟩,⟨⟨(R Z492 u90 90),(R Z7692 u28 28),(R Z492 u90 90),(R Z492 u90 90)⟩,(R u107 Z1799 107),Z3353,(R Z5579 u29 29)⟩,⟨(R u72 Z795 72),(R (R Z2077 u103 103) u120 120),Z3875,Z5986⟩,⟨(R (R Z1102 u30 30) u54 54),(R u126 Z2394 126),(R Z4998 u53 53),Z6716⟩⟩,⟨⟨⟨(R Z270 u8 8),Z7189,(R Z270 u8 8),(R Z270 u8 8)⟩,Z1637,(R (R (R Z2874 u87 87) u103 103) u120 120),(R (R Z5334 u29 29) u90 90)⟩,⟨Z564,Z1845,Z3530,Z5665⟩,⟨(R u65 Z854 65),Z2180,(R Z4793 u90 90),Z6114⟩,⟨(R u56 Z1197 56),(R u121 Z2538 121),(R Z5067 u84 84),Z6786⟩⟩,⟨⟨⟨(R u72 (R u71 Z365 71) 72),(R Z7407 u108 108),(R u72 (R u71 Z365 71) 72),(R u72 (R u71 Z365 71) 72)⟩,(R u65 Z1701 65),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R Z5401 u90 90)⟩,⟨Z635,(R (R Z1919 u69 69) u103 103),Z3619,Z5741⟩,⟨Z938,Z2254,Z4857,(R u61 Z6359 61)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z2608 u116 116),(R Z5115 u84 84),(R Z6829 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6941,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1484,(R u52 Z2675 52),(R (R Z5170 u45 45) u84 84)⟩,⟨⟨Z456,Z7521,Z456,Z456⟩,Z1756,(R u127 (R (R Z3259 u123 123) u125 125) 127),(R Z5530 u29 29)⟩,⟨Z702,Z1976,Z3783,Z5838⟩,⟨Z1058,(R Z2345 u125 125),(R Z4946 u90 90),(R Z6550 u28 28)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z7083,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1553,(R Z2769 u125 125),Z5266⟩,⟨⟨(R Z518 u43 43),(R Z7743 u28 28),(R Z518 u43 43),(R Z518 u43 43)⟩,Z1819,Z3373,(R Z5594 u53 53)⟩,⟨(R u72 Z801 72),(R u121 Z2119 121),Z4746,Z6010⟩,⟨Z1123,(R u127 (R u107 Z2433 107) 127),Z5016,(R Z6721 u28 28)⟩⟩,⟨⟨⟨(R u72 Z288 72),Z7240,(R u72 Z288 72),(R u72 Z288 72)⟩,Z1655,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R Z5346 u90 90)⟩,⟨Z575,(R (R Z1865 u108 108) u116 116),Z3566,(R Z5682 u45 45)⟩,⟨Z877,Z2187,(R Z4816 u29 29),(R Z6130 u28 28)⟩,⟨(R u121 Z1274 121),(R u121 Z2547 121),(R (R Z5081 u84 84) u90 90),Z6792⟩⟩,⟨⟨⟨(R u72 (R u71 Z369 71) 72),Z7420,(R u72 (R u71 Z369 71) 72),(R u72 (R u71 Z369 71) 72)⟩,Z1712,(R u126 Z3200 126),(R Z5429 u29 29)⟩,⟨(R (R Z649 u69 69) u79 79),(R (R Z1923 u69 69) u103 103),Z3644,Z5768⟩,⟨(R (R Z967 u67 67) u84 84),Z2258,(R Z4881 u45 45),Z6382⟩,⟨Z1379,Z2613,(R Z5122 u84 84),(R Z6841 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z6857,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1392 u123 123),Z2655,(R Z5136 u84 84)⟩,⟨⟨(R u65 Z418 65),Z7469,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1740,(R u126 Z3205 126),Z5462⟩,⟨(R (R Z675 u30 30) u46 46),Z1937,Z3670,(R Z5775 u53 53)⟩,⟨(R u52 Z974 52),(R Z2266 u43 43),Z4889,(R u61 (R Z6495 u28 28) 61)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6982 u28 28),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1496 u125 125),(R u56 (R u52 Z2683 52) 56),(R (R Z5179 u53 53) u84 84)⟩,⟨⟨Z479,(R Z7608 u108 108),Z479,Z479⟩,Z1762,(R u127 (R u126 Z3294 126) 127),(R Z5549 u29 29)⟩,⟨(R u7 Z716 7),(R u56 Z2042 56),Z3854,Z5855⟩,⟨Z1076,(R u126 Z2382 126),(R Z4977 u29 29),(R Z6586 u108 108)⟩⟩,⟨⟨⟨(R u72 Z185 72),Z7119,(R u72 Z185 72),(R u72 Z185 72)⟩,(R (R Z1600 u79 79) u87 87),(R u126 Z2807 126),Z5301⟩,⟨(R (R Z540 u67 67) u79 79),Z1827,Z3427,Z5632⟩,⟨(R u65 Z840 65),(R u121 Z2128 121),(R (R Z4760 u45 45) u84 84),(R Z6062 u28 28)⟩,⟨Z1128,(R (R Z2480 u46 46) u64 64),Z5040,(R Z6738 u28 28)⟩⟩,⟨⟨⟨Z293,Z7345,Z293,Z293⟩,(R u1 Z1672 1),(R u121 Z2962 121),(R Z5371 u90 90)⟩,⟨(R Z595 u108 108),(R (R Z1870 u108 108) u116 116),Z3574,Z5693⟩,⟨(R (R Z911 u84 84) u90 90),(R u107 Z2233 107),Z4832,Z6238⟩,⟨(R Z1282 u90 90),Z2560,(R Z5096 u84 84),(R Z6802 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6869,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1430,(R (R Z2663 u116 116) u123 123),(R Z5151 u84 84)⟩,⟨⟨(R u65 Z427 65),Z7490,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1746,(R u126 Z3209 126),(R Z5521 u29 29)⟩,⟨Z682,Z1961,Z3729,(R Z5784 u53 53)⟩,⟨Z982,Z2328,(R Z4908 u84 84),(R u61 Z6515 61)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6994 u28 28),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u126 Z1530 126),Z2755,(R (R Z5188 u53 53) u84 84)⟩,⟨⟨(R Z489 u90 90),(R Z7645 u28 28),(R Z489 u90 90),(R Z489 u90 90)⟩,(R Z1790 u43 43),Z3335,(R (R Z5564 u29 29) u45 45)⟩,⟨Z771,(R u72 Z2069 72),Z3864,Z5954⟩,⟨Z1088,(R u126 Z2390 126),Z4989,(R Z6674 u108 108)⟩⟩,⟨⟨⟨Z247,Z7147,Z247,Z247⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z2821 u120 120),(R Z5315 u90 90)⟩,⟨Z555,Z1836,Z3456,Z5645⟩,⟨(R u65 Z849 65),(R (R (R Z2159 u41 41) u46 46) u58 58),(R Z4766 u84 84),Z6082⟩,⟨Z1182,(R Z2505 u108 108),(R Z5047 u53 53),Z6780⟩⟩,⟨⟨⟨(R u72 (R u71 Z362 71) 72),(R Z7401 u28 28),(R u72 (R u71 Z362 71) 72),(R u72 (R u71 Z362 71) 72)⟩,(R u65 Z1695 65),(R u126 (R u121 Z2996 121) 126),(R (R (R Z5393 u45 45) u53 53) u90 90)⟩,⟨Z599,Z1903,Z3616,Z5715⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R u107 Z2240 107) u108 108) u123 123),Z4842,(R u61 Z6331 61)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z2596,(R (R Z5109 u29 29) u84 84),(R Z6808 u28 28)⟩⟩⟩,⟨⟨⟨⟨Z35,Z6932,Z35,Z35⟩,(R (R Z1444 u84 84) u90 90),(R u56 (R u52 Z2671 52) 56),(R (R Z5166 u45 45) u84 84)⟩,⟨⟨Z440,(R Z7512 u28 28),Z440,Z440⟩,Z1753,(R u127 Z3247 127),(R Z5526 u29 29)⟩,⟨Z699,Z1973,Z3763,(R Z5826 u45 45)⟩,⟨Z1023,Z2339,Z4935,(R Z6538 u28 28)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z7042,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u126 Z1542 126),Z2764,(R Z5233 u29 29)⟩,⟨⟨Z493,(R (R Z7693 u28 28) u108 108),Z493,Z493⟩,(R u107 Z1805 107),Z3355,(R (R Z5582 u29 29) u53 53)⟩,⟨Z796,(R u121 (R u107 Z2112 107) 121),Z3881,(R Z5990 u28 28)⟩,⟨Z1103,Z2396,Z5000,Z6717⟩⟩,⟨⟨⟨(R u72 Z285 72),(R Z7192 u28 28),(R u72 Z285 72),(R u72 Z285 72)⟩,Z1638,(R u56 (R u52 Z2884 52) 56),(R (R Z5335 u29 29) u90 90)⟩,⟨(R Z572 u28 28),Z1848,Z3531,Z5666⟩,⟨(R u65 Z856 65),(R Z2183 u108 108),(R Z4794 u90 90),(R u61 Z6119 61)⟩,⟨(R u56 Z1200 56),(R u121 Z2541 121),(R Z5071 u84 84),Z6787⟩⟩,⟨⟨⟨(R u72 (R u71 Z366 71) 72),Z7415,(R u72 (R u71 Z366 71) 72),(R u72 (R u71 Z366 71) 72)⟩,(R u65 Z1703 65),(R (R (R Z3118 u108 108) u116 116) u123 123),(R Z5406 u90 90)⟩,⟨Z644,(R (R Z1920 u69 69) u103 103),Z3620,Z5745⟩,⟨Z958,Z2255,Z4861,(R Z6362 u28 28)⟩,⟨Z1370,(R Z2610 u116 116),(R Z5117 u84 84),Z6831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z6955 u108 108),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1485,(R u56 (R u52 Z2677 52) 56),(R Z5172 u84 84)⟩,⟨⟨Z459,Z7549,Z459,Z459⟩,Z1757,(R u127 (R (R Z3260 u123 123) u125 125) 127),(R Z5540 u29 29)⟩,⟨Z703,(R u7 Z1981 7),Z3823,Z5841⟩,⟨Z1067,(R Z2346 u125 125),(R Z4947 u90 90),(R u61 (R Z6551 u28 28) 61)⟩⟩,⟨⟨⟨Z161,Z7084,Z161,Z161⟩,Z1580,(R Z2770 u125 125),Z5275⟩,⟨⟨Z522,(R Z7753 u28 28),Z522,Z522⟩,(R u52 Z1821 52),Z3375,Z5596⟩,⟨(R u72 Z804 72),(R u121 (R u107 Z2121 107) 121),(R Z4747 u53 53),(R u61 Z6031 61)⟩,⟨Z1124,(R u127 (R u107 Z2439 107) 127),Z5019,Z6723⟩⟩,⟨⟨⟨(R u72 Z289 72),(R Z7244 u108 108),(R u72 Z289 72),(R u72 Z289 72)⟩,Z1656,(R u121 Z2951 121),(R Z5350 u90 90)⟩,⟨Z580,(R Z1866 u108 108),Z3568,(R (R Z5683 u45 45) u53 53)⟩,⟨Z879,(R Z2188 u108 108),(R Z4819 u29 29),(R u61 (R Z6131 u28 28) 61)⟩,⟨(R u121 Z1276 121),(R u121 Z2548 121),(R (R Z5082 u84 84) u90 90),Z6793⟩⟩,⟨⟨⟨(R u72 (R u71 Z370 71) 72),(R Z7445 u28 28),(R u72 (R u71 Z370 71) 72),(R u72 (R u71 Z370 71) 72)⟩,Z1723,(R u126 Z3201 126),Z5431⟩,⟨(R (R Z651 u69 69) u79 79),Z1924,Z3645,Z5769⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z2259,Z4883,(R Z6386 u108 108)⟩,⟨Z1384,(R u52 Z2620 52),(R Z5125 u84 84),(R Z6843 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z6858,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1393 u123 123),Z2658,(R Z5146 u84 84)⟩,⟨⟨(R u65 Z421 65),(R Z7470 u108 108),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1741,(R u126 Z3206 126),(R Z5509 u29 29)⟩,⟨(R (R Z676 u30 30) u46 46),(R (R Z1945 u46 46) u54 54),Z3672,Z5777⟩,⟨Z976,(R Z2267 u43 43),Z4892,Z6506⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6984,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1497 u125 125),(R u56 (R u52 Z2684 52) 56),(R Z5181 u84 84)⟩,⟨⟨Z481,(R Z7623 u108 108),Z481,Z481⟩,Z1763,(R u126 Z3303 126),(R (R Z5559 u29 29) u45 45)⟩,⟨(R u7 Z719 7),(R u56 Z2044 56),Z3859,(R Z5858 u53 53)⟩,⟨Z1077,(R u126 Z2384 126),Z4979,Z6634⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R Z7132 u28 28),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,Z1606,(R u126 Z2815 126),Z5305⟩,⟨Z546,(R u52 Z1828 52),Z3439,(R Z5634 u53 53)⟩,⟨(R u65 Z843 65),Z2136,(R Z4761 u84 84),(R u61 (R Z6063 u28 28) 61)⟩,⟨(R u7 Z1141 7),(R Z2501 u108 108),Z5042,Z6750⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z7349 u108 108),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u65 Z1689 65),(R u121 Z2963 121),(R Z5376 u90 90)⟩,⟨(R Z596 u108 108),Z1871,Z3575,Z5696⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R u107 Z2236 107) u108 108) u123 123),(R Z4834 u53 53),Z6294⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R u52 Z2576 52),(R (R Z5103 u29 29) u84 84),Z6803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6893,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1439,(R Z2665 u123 123),(R Z5152 u84 84)⟩,⟨⟨(R u65 Z430 65),(R Z7491 u28 28),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1749,(R u126 (R Z3210 u125 125) 126),(R Z5522 u29 29)⟩,⟨Z683,Z1962,Z3732,(R (R Z5819 u45 45) u53 53)⟩,⟨(R u52 Z983 52),Z2332,(R Z4914 u84 84),(R Z6518 u108 108)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6995 u28 28),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u126 Z1535 126),Z2757,(R Z5206 u90 90)⟩,⟨⟨(R Z490 u90 90),(R Z7651 u28 28),(R Z490 u90 90),(R Z490 u90 90)⟩,(R u107 Z1793 107),Z3351,(R Z5570 u29 29)⟩,⟨Z774,(R u72 Z2071 72),Z3866,Z5958⟩,⟨(R (R Z1098 u30 30) u54 54),(R u126 Z2391 126),Z4995,(R (R u61 Z6675 61) u108 108)⟩⟩,⟨⟨⟨Z267,Z7158,Z267,Z267⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2825,(R (R Z5328 u29 29) u90 90)⟩,⟨Z559,(R u52 Z1837 52),Z3498,(R Z5648 u53 53)⟩,⟨(R u65 Z851 65),(R (R (R Z2161 u41 41) u46 46) u58 58),Z4782,(R u61 Z6083 61)⟩,⟨Z1193,(R Z2506 u108 108),Z5049,(R Z6783 u28 28)⟩⟩,⟨⟨⟨(R u72 (R u71 Z363 71) 72),Z7403,(R u72 (R u71 Z363 71) 72),(R u72 (R u71 Z363 71) 72)⟩,(R u65 Z1698 65),(R u126 (R u121 Z2997 121) 126),(R (R Z5395 u45 45) u90 90)⟩,⟨Z631,Z1905,Z3617,Z5732⟩,⟨Z917,(R (R u107 Z2241 107) u123 123),Z4847,(R Z6334 u108 108)⟩,⟨Z1341,Z2605,(R (R (R Z5111 u29 29) u53 53) u84 84),Z6817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6933,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1445 u84 84),(R u56 (R u52 Z2672 52) 56),(R (R Z5167 u45 45) u84 84)⟩,⟨⟨Z452,(R Z7518 u108 108),Z452,Z452⟩,Z1754,(R u127 Z3257 127),(R Z5527 u29 29)⟩,⟨Z700,Z1974,Z3764,(R Z5830 u45 45)⟩,⟨Z1054,(R Z2342 u125 125),(R Z4940 u90 90),(R Z6542 u28 28)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z7057,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u126 Z1546 126),(R Z2766 u125 125),Z5241⟩,⟨⟨Z514,Z7697,Z514,Z514⟩,(R (R Z1814 u67 67) u103 103),Z3359,Z5588⟩,⟨(R u72 Z798 72),(R u121 Z2115 121),(R Z4733 u84 84),Z6002⟩,⟨Z1105,Z2401,Z5006,Z6719⟩⟩,⟨⟨⟨(R u72 Z286 72),Z7201,(R u72 Z286 72),(R u72 Z286 72)⟩,Z1649,(R u56 (R u52 Z2885 52) 56),(R (R Z5338 u29 29) u90 90)⟩,⟨Z573,Z1851,Z3563,(R Z5668 u53 53)⟩,⟨Z864,(R Z2185 u108 108),(R Z4797 u90 90),Z6126⟩,⟨(R u72 Z1222 72),(R u121 Z2542 121),(R (R (R Z5074 u29 29) u84 84) u90 90),Z6788⟩⟩,⟨⟨⟨(R u72 (R u71 Z367 71) 72),Z7417,(R u72 (R u71 Z367 71) 72),(R u72 (R u71 Z367 71) 72)⟩,(R u65 Z1704 65),(R (R Z3120 u108 108) u123 123),(R Z5410 u90 90)⟩,⟨(R (R Z646 u69 69) u79 79),(R (R Z1921 u69 69) u103 103),Z3635,(R (R Z5764 u45 45) u53 53)⟩,⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z2256,Z4863,Z6374⟩,⟨Z1372,Z2611,(R Z5120 u84 84),(R Z6835 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z6967 u108 108),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1487,(R u56 (R u52 Z2678 52) 56),(R Z5173 u84 84)⟩,⟨⟨Z467,Z7554,Z467,Z467⟩,Z1758,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R (R Z5543 u29 29) u45 45)⟩,⟨Z704,(R u7 Z1984 7),Z3827,(R Z5843 u53 53)⟩,⟨(R (R Z1070 u69 69) u87 87),(R Z2347 u125 125),(R Z4950 u90 90),(R (R Z6554 u28 28) u108 108)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z7085 u28 28),(R Z163 u8 8),(R Z163 u8 8)⟩,(R u127 Z1583 127),(R Z2771 u125 125),(R (R Z5288 u45 45) u53 53)⟩,⟨⟨(R u107 Z523 107),(R Z7754 u28 28),(R u107 Z523 107),(R u107 Z523 107)⟩,Z1823,Z3380,Z5606⟩,⟨(R Z807 u79 79),(R u121 (R u107 Z2123 107) 121),Z4749,Z6046⟩,⟨Z1125,Z2461,(R Z5034 u45 45),Z6725⟩⟩,⟨⟨⟨Z290,(R Z7252 u28 28),Z290,Z290⟩,Z1658,(R u121 Z2952 121),(R Z5357 u90 90)⟩,⟨Z586,(R Z1867 u116 116),Z3569,(R Z5685 u45 45)⟩,⟨Z882,(R u107 Z2226 107),(R Z4820 u29 29),Z6138⟩,⟨(R u121 Z1277 121),(R u121 Z2550 121),(R (R Z5083 u84 84) u90 90),Z6794⟩⟩,⟨⟨⟨(R u72 Z386 72),(R Z7447 u28 28),(R u72 Z386 72),(R u72 Z386 72)⟩,Z1729,(R u126 Z3202 126),Z5441⟩,⟨Z652,Z1925,Z3647,(R Z5770 u53 53)⟩,⟨(R (R Z969 u67 67) u87 87),Z2260,Z4884,(R u61 (R Z6411 u28 28) 61)⟩,⟨(R Z1389 u123 123),(R u52 Z2623 52),(R (R Z5130 u45 45) u84 84),(R (R Z6844 u28 28) u108 108)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16161 ok16161)
