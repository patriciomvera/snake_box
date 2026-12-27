import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s24929 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080949681536499740) (lf 90117) (lf 90117)) (node (lf 11208532131) (lf 1035930175722176552) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311429) (lf 1080989262411497556) (lf 125907840311429) (lf 125907840311429)) (lf 61030076833839)) (node (node (lf 1155085) (lf 981886982408585274) (lf 1155085) (lf 1155085)) (node (lf 8633913991695749628042) (lf 918828888426643500) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8707854109071898132676) (lf 6494019600652427411464) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16577847519)) (node (node (lf 5570224147) (lf 131950455947360) (lf 5570224147) (lf 5570224147)) (node (lf 1080969475564880016) (lf 1080963973643943990) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1558297154224275530) (lf 828753600967917590) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3424553)) (node (node (lf 8043618171440365453450) (lf 864776896805077020) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 483357) (lf 918839885153534016) (lf 483357) (lf 483357)) (node (lf 1062975421309026468) (lf 7674737344151785357360) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3391845))) (node (node (node (lf 1204359) (lf 128652189450280) (lf 1204359) (lf 1204359)) (node (lf 11611185315) (lf 125351037141032) (lf 11611185315) (lf 11611185315)) (node (lf 1908935) (lf 128650914381910) (lf 1908935) (lf 1908935)) (lf 8855513644349823500462)) (node (node (lf 385041) (lf 105562445103168) (lf 385041) (lf 385041)) (node (lf 792728653582860428) (lf 981879283209945132) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449862223) (lf 1044943974328483848) (lf 7449862223) (lf 7449862223)) (lf 3482023)) (node (node (lf 1220755) (lf 774704900767809564) (lf 1220755) (lf 1220755)) (node (lf 12013838485) (lf 864793389479493690) (lf 12013838485) (lf 12013838485)) (node (lf 990912328639266970) (lf 6494001599448057430048) (lf 990912328639266970) (lf 990912328639266970)) (lf 3162431)) (node (node (lf 88521223348365) (lf 1035913683047972892) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015911309471) (lf 981890278326222912) (lf 105015911309471) (lf 105015911309471)) (node (lf 128108608413863) (lf 1071984269562069086) (lf 128108608413863) (lf 128108608413863)) (lf 3285391))) (node (node (node (lf 4630814725) (lf 981879285827190828) (lf 4630814725) (lf 4630814725)) (node (lf 88859811084653856798556166) (lf 7084369473998944649260) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410416455883) (lf 8855473108646722584676) (lf 120410416455883) (lf 120410416455883)) (lf 1085498367919390896)) (node (node (lf 1695883) (lf 112159246516300) (lf 1695883) (lf 1695883)) (node (lf 11879702699) (lf 7084387493895012302902) (lf 11879702699) (lf 11879702699)) (node (lf 12396644407632502292496) (lf 7305577262904345001996) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3293455)) (node (node (lf 1237141) (lf 774704903586414620) (lf 1237141) (lf 1237141)) (node (lf 101717107859607) (lf 981886979388637242) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332689952801) (lf 1044931881579446308) (lf 53332689952801) (lf 53332689952801)) (lf 3195211)) (node (node (lf 6375596055) (lf 1053928081825988636) (lf 6375596055) (lf 6375596055)) (node (lf 106115624272032) (lf 8855491103254022799424) (lf 106115624272032) (lf 106115624272032)) (lf 58830516477995) (lf 3408249))) (node (node (node (lf 1630343) (lf 1026920779659116598) (lf 1630343) (lf 1630343)) (node (lf 1333091880732491784) (lf 8633913990591875072044) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 42336231399437) (lf 828744803935240200) (lf 42336231399437) (lf 42336231399437)) (lf 2023543)) (node (node (lf 5436088337) (lf 119855827861590) (lf 5436088337) (lf 5436088337)) (node (lf 35737416572945) (lf 8633941017687197483062) (lf 35737416572945) (lf 35737416572945)) (node (lf 14698569923) (lf 127555697999884) (lf 14698569923) (lf 14698569923)) (lf 3293467)) (node (node (lf 50031738724379) (lf 8633895967397272535068) (lf 50031738724379) (lf 50031738724379)) (node (lf 1581241) (lf 102262635233338) (lf 1581241) (lf 1581241)) (node (lf 15504007363) (lf 1071957877524906022) (lf 15504007363) (lf 15504007363)) (lf 3408215)) (node (node (lf 53330676293649) (lf 981879282806915112) (lf 53330676293649) (lf 53330676293649)) (node (lf 14161633475) (lf 8634112166567665778764) (lf 14161633475) (lf 14161633475)) (lf 16175177963) (lf 774704907143184412)))) (node (node (node (node (lf 155659) (lf 102263641554984) (lf 155659) (lf 155659)) (node (lf 11476983971) (lf 918839882200645672) (lf 11476983971) (lf 11476983971)) (node (lf 12027736546106338197510) (lf 128650914381908) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 13503516619794991923246)) (node (node (lf 81000834017446539126980612) (lf 1035930175722176523) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 94563772039212) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854107422429315212) (lf 7305703361494888349704) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16510730462)) (node (node (lf 10403111059) (lf 1035953267949748324) (lf 10403111059) (lf 10403111059)) (node (lf 3691405347) (lf 1026920777310273590) (lf 3691405347) (lf 3691405347)) (node (lf 122610379350227) (lf 1044931880639922198) (lf 122610379350227) (lf 122610379350227)) (lf 3195179)) (node (node (lf 18143888236557) (lf 8855301932278463594524) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564735) (lf 1026926274868314176) (lf 1564735) (lf 1564735)) (node (lf 61029808136231) (lf 8191291214212866113584) (lf 61029808136231) (lf 61029808136231)) (lf 3539301))) (node (node (node (lf 1335435) (lf 9329115176) (lf 1335435) (lf 1335435)) (node (lf 15369347237) (lf 8053768232) (lf 15369347237) (lf 15369347237)) (node (lf 1908945) (lf 8634103167064992415834) (lf 1908945) (lf 1908945)) (lf 202317723713584)) (node (node (lf 385031) (lf 1026926277217255488) (lf 385031) (lf 385031)) (node (lf 1062946280693858444) (lf 8855419034664868462636) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040730831) (lf 1044957168468213768) (lf 16040730831) (lf 16040730831)) (lf 3211529)) (node (node (lf 10537312389) (lf 85767544438812) (lf 10537312389) (lf 10537312389)) (node (lf 11946721428) (lf 8855301948771138011194) (lf 11946721428) (lf 11946721428)) (node (lf 14832738461) (lf 1044926383752790048) (lf 14832738461) (lf 14832738461)) (lf 3350935)) (node (node (lf 990879889489084556) (lf 981870486714236956) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 7084410014100092207262) (lf 981890279936835648) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 8781695141208057757862) (lf 3441009))) (node (node (node (lf 11074183301) (lf 1035922479140667403) (lf 11074183301) (lf 11074183301)) (node (lf 127005875298467) (lf 819749696624312364) (lf 127005875298467) (lf 127005875298467)) (node (lf 129207314784459) (lf 1080989262948466788) (lf 129207314784459) (lf 129207314784459)) (lf 974931)) (node (node (lf 1433759) (lf 1053954472319729740) (lf 1433759) (lf 1433759)) (node (lf 11745452199) (lf 8043618185729653817398) (lf 11745452199) (lf 11745452199)) (node (lf 132505178595533) (lf 1044916486805815308) (lf 132505178595533) (lf 132505178595533)) (lf 3227925)) (node (node (lf 1237129) (lf 8486276978811053899804) (lf 1237129) (lf 1237129)) (node (lf 100617327796375) (lf 1053944574500307002) (lf 100617327796375) (lf 100617327796375)) (node (lf 1859683) (lf 828755801064947750) (lf 1859683) (lf 1859683)) (lf 3457357)) (node (node (lf 10805829783) (lf 8855464061865049227292) (lf 10805829783) (lf 10805829783)) (node (lf 4765294659) (lf 112158239785036) (lf 4765294659) (lf 4765294659)) (lf 1630361895557480490) (lf 3506553))) (node (node (node (lf 9740061023700435124228) (lf 1035927979182309430) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 90068884532267569981440010) (lf 864785692092792876) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1495237412451287052) (lf 828747002958528520) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 7986798679)) (node (node (lf 14026940557) (lf 131950455947350) (lf 14026940557) (lf 14026940557)) (node (lf 91882494649641645491191824) (lf 918834385313693750) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 186922681647124) (lf 6494001592850987663380) (lf 186922681647124) (lf 186922681647124)) (lf 3211553)) (node (node (lf 85232590957989897410068490) (lf 837755298235498524) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576050203) (lf 1026922977675739194) (lf 34638576050203) (lf 34638576050203)) (node (lf 8634112179769926238370) (lf 1071984265803972646) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3440987)) (node (node (lf 12953329823) (lf 1080958476085461032) (lf 12953329823) (lf 12953329823)) (node (lf 55530505150531) (lf 1080976068808933452) (lf 55530505150531) (lf 55530505150531)) (lf 16175177957) (lf 918820094950866972)))) (node (node (node (node (lf 548883) (lf 105557411561483) (lf 548883) (lf 548883)) (node (lf 15235113123) (lf 105559559241768) (lf 15235113123) (lf 15235113123)) (node (lf 15503777987) (lf 119854821228630) (lf 15503777987) (lf 15503777987)) (lf 132507192058063)) (node (node (lf 112710479093893) (lf 1080966174479351866) (lf 112710479093893) (lf 112710479093893)) (node (lf 11068262641749675245580) (lf 1080958476085788716) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5436465223) (lf 882806691161735176) (lf 5436465223) (lf 5436465223)) (lf 135255903944894)) (node (node (lf 14161240211) (lf 1053968765970890854) (lf 14161240211) (lf 14161240211)) (node (lf 1466531) (lf 1026920778652483638) (lf 1466531) (lf 1466531)) (node (lf 121510733373595) (lf 8191246163922941165590) (lf 121510733373595) (lf 121510733373595)) (lf 3178801)) (node (node (lf 1946378253) (lf 8412634117704157593628) (lf 1946378253) (lf 1946378253)) (node (lf 96111964126363120197550110) (lf 105561170018368) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 131407277777123) (lf 127556503666756) (lf 131407277777123) (lf 131407277777123)) (lf 3457383))) (node (node (node (lf 7158066364012550996100) (lf 837764098019508268) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 131948912312360) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 1053962167626055770) (lf 1663051) (lf 1663051)) (lf 132507192074417)) (node (node (lf 81605370723245044590002182) (lf 1035933474257109003) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228259887) (lf 1053936877919010860) (lf 4228259887) (lf 4228259887)) (node (lf 14966972615) (lf 5903624713299868942348) (lf 14966972615) (lf 14966972615)) (lf 3326217)) (node (node (lf 10256632915856606773254) (lf 1053928081825529884) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638307581975) (lf 8043699252721969889338) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690001999) (lf 891813892027105312) (lf 53332690001999) (lf 53332690001999)) (lf 3195205)) (node (node (lf 2214846491) (lf 1080949679992782876) (lf 2214846491) (lf 2214846491)) (node (lf 35738356162593) (lf 1080969471202164800) (lf 35738356162593) (lf 35738356162593)) (lf 132506789404901) (lf 3359091))) (node (node (node (lf 1105927) (lf 94567329103916) (lf 1105927) (lf 1105927)) (node (lf 1035927981531652230) (lf 7084387488397454164012) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 129207314768067) (lf 5460866824533992112136) (lf 129207314768067) (lf 129207314768067)) (lf 1666396739890462770)) (node (node (lf 1187857) (lf 9060483156) (lf 1187857) (lf 1187857)) (node (lf 16040452263) (lf 837769594302578742) (lf 16040452263) (lf 16040452263)) (node (lf 132505178579089) (lf 1044917586317459468) (lf 132505178579089) (lf 132505178579089)) (lf 3211543)) (node (node (lf 12416360585) (lf 6863008536317934354460) (lf 12416360585) (lf 12416360585)) (node (lf 7010591510958326464662) (lf 1026922976333447226) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7181492323) (lf 1044931881713664038) (lf 7181492323) (lf 7181492323)) (lf 3293521)) (node (node (lf 12819095707) (lf 8855491083462813499420) (lf 12819095707) (lf 12819095707)) (node (lf 6644359235) (lf 8634058123372137234508) (lf 6644359235) (lf 6644359235)) (lf 131407411962027) (lf 3416479))) (node (node (node (lf 106507) (lf 100064887242806) (lf 106507) (lf 106507)) (node (lf 129204227498147) (lf 8412580083304722071596) (lf 129204227498147) (lf 129204227498147)) (node (lf 121509793849541) (lf 1044923083607244808) (lf 121509793849541) (lf 121509793849541)) (lf 2023607)) (node (node (lf 11879587985) (lf 1026940570868416602) (lf 11879587985) (lf 11879587985)) (node (lf 132504104607919) (lf 100061330178102) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232641470487) (lf 7674755343157132083220) (lf 52232641470487) (lf 52232641470487)) (lf 3309861)) (node (node (lf 120407060603027) (lf 8412553052910864777244) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015911211163) (lf 918839882737614912) (lf 105015911211163) (lf 105015911211163)) (node (lf 1603336999258325028) (lf 1044943976610185258) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3318163)) (node (node (lf 12953329809) (lf 1053942375476805672) (lf 12953329809) (lf 12953329809)) (node (lf 55530505150469) (lf 8053768276) (lf 55530505150469) (lf 55530505150469)) (lf 15906676909) (lf 981870489734168604)))) (node (node (node (node (lf 1138821) (lf 9060483112) (lf 1138821) (lf 1138821)) (node (lf 55528357437477) (lf 105561169854504) (lf 55528357437477) (lf 55528357437477)) (node (lf 1630405) (lf 1053967664244621398) (lf 1630405) (lf 1630405)) (lf 16040943823)) (node (node (lf 7527046280383705464964) (lf 105562176651328) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130303739125925) (lf 1035922479141011500) (lf 130303739125925) (lf 130303739125925)) (node (lf 6375989323) (lf 999900281473581064) (lf 6375989323) (lf 6375989323)) (lf 3227907)) (node (node (lf 1243008891726479364) (lf 126451891093515) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12282388627) (lf 7527136375461634375738) (lf 12282388627) (lf 12282388627)) (node (lf 120410684874907) (lf 7453250302382673575962) (lf 120410684874907) (lf 120410684874907)) (lf 3408183)) (node (node (lf 88521223397525) (lf 85767679016988) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953575611) (lf 1035933474257289280) (lf 12953575611) (lf 12953575611)) (node (lf 131407277777095) (lf 130857454469230) (lf 131407277777095) (lf 131407277777095)) (lf 3457387))) (node (node (node (lf 2483101701) (lf 918828891312324652) (lf 2483101701) (lf 2483101701)) (node (lf 56628540153895) (lf 126451891093544) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291179273090748661770) (lf 126451891093600) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 132507057660081)) (node (node (lf 1433745) (lf 1080969472745799744) (lf 1433745) (lf 1433745)) (node (lf 7449468971) (lf 1026915281094344748) (lf 7449468971) (lf 7449468971)) (node (lf 1712209) (lf 6493920523659648335884) (lf 1712209) (lf 1712209)) (lf 3162383)) (node (node (lf 10671546515) (lf 6862963500321660567580) (lf 10671546515) (lf 10671546515)) (node (lf 11437512780695877238806) (lf 8633995063081749282874) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12913148743045081579550) (lf 828753601907441700) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3260743)) (node (node (lf 2080595991) (lf 8634058096983858167836) (lf 2080595991) (lf 2080595991)) (node (lf 106115691389089) (lf 8855464081656258527296) (lf 106115691389089) (lf 106115691389089)) (lf 131957033582820) (lf 3506547))) (node (node (node (lf 581639) (lf 100064618512438) (lf 581639) (lf 581639)) (node (lf 26940786663433) (lf 8043618180232095678508) (lf 26940786663433) (lf 26940786663433)) (node (lf 8634058124478159274122) (lf 828743704423596040) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1859795)) (node (node (lf 2214731785) (lf 128651921014868) (lf 2214731785) (lf 2214731785)) (node (lf 62126769446959) (lf 8043645207327418089526) (lf 62126769446959) (lf 62126769446959)) (node (lf 5839167571) (lf 828759097855049740) (lf 5839167571) (lf 5839167571)) (lf 3326231)) (node (node (lf 1515681) (lf 819740899860201500) (lf 1515681) (lf 1515681)) (node (lf 9076653869361651826838) (lf 8634058113476532584506) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15772459235) (lf 909828290939273254) (lf 15772459235) (lf 15772459235)) (lf 3424597)) (node (node (lf 14966841503) (lf 864785690750451752) (lf 14966841503) (lf 14966841503)) (node (lf 15235326147) (lf 112158239883340) (lf 15235326147) (lf 15235326147)) (lf 1071986469458690218) (lf 105562176487435))) (node (node (node (lf 1155211) (lf 918836583665713163) (lf 1155211) (lf 1155211)) (node (lf 6862972516324592599178) (lf 864785694508711980) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121510062301381) (lf 828753600028393480) (lf 121510062301381) (lf 121510062301381)) (lf 25233924214)) (node (node (lf 1204243) (lf 125353386082400) (lf 1204243) (lf 1204243)) (node (lf 132504104607889) (lf 100062001283126) (lf 132504104607889) (lf 132504104607889)) (node (lf 12618104422856248672326) (lf 828750302432985110) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3260711)) (node (node (lf 120409073868947) (lf 837755300651417628) (lf 120409073868947) (lf 120409073868947)) (node (lf 102816283967642) (lf 8412634137495366893632) (lf 102816283967642) (lf 102816283967642)) (node (lf 130307497435301) (lf 127555698294832) (lf 130307497435301) (lf 130307497435301)) (lf 3440993)) (node (node (lf 2885984291) (lf 102260353220648) (lf 2885984291) (lf 2885984291)) (node (lf 15369543875) (lf 125351037239380) (lf 15369543875) (lf 15369543875)) (lf 62129856929871) (lf 1026906483658555403))))) (node (node (node (node (node (lf 155653) (lf 85770967646236) (lf 155653) (lf 155653)) (node (lf 11476967587) (lf 1053944574500093992) (lf 11476967587) (lf 11476967587)) (node (lf 1026932878448541828) (lf 125352379449428) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 110620845065368920025317422)) (node (node (lf 42334217805837) (lf 102263641866298) (lf 42334217805837) (lf 42334217805837)) (node (lf 1417261) (lf 8633995055385167888428) (lf 1417261) (lf 1417261)) (node (lf 8117504253868195217548) (lf 828755799051681800) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16577847487)) (node (node (lf 10403094675) (lf 9060679776) (lf 10403094675) (lf 10403094675)) (node (lf 1080969475564863632) (lf 100063611895862) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1558297154224275482) (lf 7231916392896497319958) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3457321)) (node (node (lf 8043618172539877081226) (lf 8412580074508629049372) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 532525) (lf 105558888316992) (lf 532525) (lf 532525)) (node (lf 1062977070777794724) (lf 1044943977012838448) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3424613))) (node (node (node (lf 1335431) (lf 131950455947304) (lf 1335431) (lf 1335431)) (node (lf 125905692565667) (lf 128649974677544) (lf 125905692565667) (lf 125905692565667)) (node (lf 1712325) (lf 1026940568519573594) (lf 1712325) (lf 1712325)) (lf 1974385)) (node (node (lf 647185) (lf 981890280943468608) (lf 647185) (lf 647185)) (node (lf 1062946280693907620) (lf 8412697176895033917484) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14027448523) (lf 8191264170624869285896) (lf 14027448523) (lf 14027448523)) (lf 3514795)) (node (node (lf 10537312403) (lf 837755296490520604) (lf 10537312403) (lf 10537312403)) (node (lf 12416491669) (lf 8412580091001303466042) (lf 12416491669) (lf 12416491669)) (node (lf 999919527894007962) (lf 828753601639006240) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244351)) (node (node (lf 121506840682637) (lf 1053928081825890332) (lf 121506840682637) (lf 121506840682637)) (node (lf 12819325111) (lf 8412697187890150195264) (lf 12819325111) (lf 12819325111)) (lf 131407143297191) (lf 3309935))) (node (node (node (lf 11074084997) (lf 981879286095626284) (lf 11074084997) (lf 11074084997)) (node (lf 88859811120685952419553286) (lf 819749695819005996) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 129206509478091) (lf 1035953266674679908) (lf 129206509478091) (lf 129206509478091)) (lf 1085498367650955440)) (node (node (lf 1302663) (lf 1026932874287022156) (lf 1302663) (lf 1302663)) (node (lf 11879702695) (lf 7527109351664846848054) (lf 11879702695) (lf 11879702695)) (node (lf 12396716465226540220432) (lf 7453151215494289850380) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3326223)) (node (node (lf 10805764233) (lf 8043555121041219354652) (lf 10805764233) (lf 10805764233)) (node (lf 135802102669479) (lf 102261024522298) (lf 135802102669479) (lf 135802102669479)) (node (lf 193520556818512) (lf 936849888569327652) (lf 193520556818512) (lf 193520556818512)) (lf 3342667)) (node (node (lf 6375858207) (lf 85769960816668) (lf 6375858207) (lf 6375858207)) (node (lf 106115624206496) (lf 1053947873974894656) (lf 106115624206496) (lf 106115624206496)) (lf 1630363545429098570) (lf 3424633))) (node (node (node (lf 1122313) (lf 1026920779927552054) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 8855274919476792344620) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 7305586267904576503816) (lf 44535388872717) (lf 44535388872717)) (lf 8121147495)) (node (node (lf 5436219409) (lf 9060483158) (lf 5436219409) (lf 5436219409)) (node (lf 62126769446953) (lf 8855301946572114755638) (lf 62126769446953) (lf 62126769446953)) (node (lf 14698569875) (lf 1044949472155140108) (lf 14698569875) (lf 14698569875)) (lf 3326235)) (node (node (lf 50031738740763) (lf 819740902141902876) (lf 50031738740763) (lf 50031738740763)) (node (lf 1531963) (lf 8486529196882861523002) (lf 1531963) (lf 1531963)) (node (lf 15504007331) (lf 1044939578295173158) (lf 15504007331) (lf 15504007331)) (lf 3490135)) (node (node (lf 10625612834976808796176) (lf 94564442800168) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15235375299) (lf 1035940072535146572) (lf 15235375299) (lf 15235375299)) (lf 15906726117) (lf 819740903148535836)))) (node (node (node (node (lf 286731) (lf 102263909990440) (lf 286731) (lf 286731)) (node (lf 12013854883) (lf 105558753935400) (lf 12013854883) (lf 12013854883)) (node (lf 12027736550504854511622) (lf 131949449314388) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 132507192090855)) (node (node (lf 95118293082253) (lf 1035930178205564986) (lf 95118293082253) (lf 95118293082253)) (node (lf 24741897609229) (lf 94564443127852) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898083468) (lf 7453277314084833198088) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16510730430)) (node (node (lf 12013723795) (lf 1053967666459263076) (lf 12013723795) (lf 12013723795)) (node (lf 3691405331) (lf 1053942375477149750) (lf 3691405331) (lf 3691405331)) (node (lf 122610379350219) (lf 909828289865531414) (lf 122610379350219) (lf 122610379350219)) (lf 3309867)) (node (node (lf 2214830107) (lf 864776898415689756) (lf 2214830107) (lf 2214830107)) (node (lf 35738356244535) (lf 1035933474257272896) (lf 35738356244535) (lf 35738356244535)) (node (lf 13208400242012121219142) (lf 1071984266475061296) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3359079))) (node (node (node (lf 1335443) (lf 819749699241558060) (lf 1335443) (lf 1335443)) (node (lf 125905692565637) (lf 1026940568519524392) (lf 125905692565637) (lf 125905692565637)) (node (lf 15638077577) (lf 8855464095949909688410) (lf 15638077577) (lf 15638077577)) (lf 202317723467824)) (node (node (lf 385055) (lf 1026926274868150283) (lf 385055) (lf 385055)) (node (lf 1433647) (lf 981879284820557868) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 1071984263790706696) (lf 13893198023) (lf 13893198023)) (lf 3227913)) (node (node (lf 47830836371475) (lf 85767678656540) (lf 47830836371475) (lf 47830836371475)) (node (lf 12349374612) (lf 864793391090106426) (lf 12349374612) (lf 12349374612)) (node (lf 121510666272924) (lf 7305703374689027883040) (lf 121510666272924) (lf 121510666272924)) (lf 3522881)) (node (node (lf 990878240020267148) (lf 1026906483659030556) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1581121) (lf 1026926274868412480) (lf 1581121) (lf 1581121)) (lf 9076843046387410583718) (lf 3457393))) (node (node (node (lf 13221666949) (lf 1053936879865249836) (lf 13221666949) (lf 13221666949)) (node (lf 819750800901554310) (lf 8412535047308448284716) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120410416439491) (lf 1053968764695822438) (lf 120410416439491) (lf 120410416439491)) (lf 974899)) (node (node (lf 1695903) (lf 1080976069815566412) (lf 1695903) (lf 1695903)) (node (lf 12819226795) (lf 837769592691966006) (lf 12819226795) (lf 12819226795)) (node (lf 16174948559) (lf 8781316788803793485836) (lf 16174948559) (lf 16174948559)) (lf 3277077)) (node (node (lf 1515671) (lf 8633850931400998748188) (lf 1515671) (lf 1515671)) (node (lf 105015642742935) (lf 1080966172667183162) (lf 105015642742935) (lf 105015642742935)) (node (lf 6913040483) (lf 828759099599880230) (lf 6913040483) (lf 6913040483)) (lf 3490125)) (node (node (lf 12819112095) (lf 1026906485001322524) (lf 12819112095) (lf 12819112095)) (node (lf 5033730115) (lf 1026932871938097228) (lf 5033730115) (lf 5033730115)) (lf 131407546245323) (lf 3539321))) (node (node (node (lf 1188972292932182022) (lf 1053942377691824182) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 102816082665643) (lf 864785692227010604) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724082885) (lf 6493974564656153624584) (lf 114912724082885) (lf 114912724082885)) (lf 7986798647)) (node (node (lf 10805715081) (lf 9060679766) (lf 10805715081) (lf 10805715081)) (node (lf 91882494649641645491159056) (lf 8412634131997808754742) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1531270608053633044) (lf 1044926382947483668) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3244321)) (node (node (lf 102815008792731) (lf 837755298369716252) (lf 102815008792731) (lf 102815008792731)) (node (lf 11584834533905444192282) (lf 1035930176930496570) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1876069) (lf 828759099868315690) (lf 1876069) (lf 1876069)) (lf 3473755)) (node (node (lf 10805813393) (lf 94566053412904) (lf 10805813393) (lf 10805813393)) (node (lf 55531042021443) (lf 6443155540) (lf 55531042021443) (lf 55531042021443)) (lf 16175177933) (lf 85770967351324)))) (node (node (node (node (lf 548899) (lf 112159246352424) (lf 548899) (lf 548899)) (node (lf 8338730055520019054755) (lf 1026926274868150312) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15503843527) (lf 125351037239382) (lf 15503843527) (lf 15503843527)) (lf 16175194319)) (node (node (lf 112711552966797) (lf 102263642062906) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390292645) (lf 94566053740588) (lf 97318390292645) (lf 97318390292645)) (node (lf 6376005711) (lf 891813890416492552) (lf 6376005711) (lf 6376005711)) (lf 3162371)) (node (node (lf 7748434236364146507923) (lf 1080990361923141643) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466515) (lf 1035927977907241014) (lf 1466515) (lf 1466515)) (node (lf 122610245066955) (lf 8191264178321450680342) (lf 122610245066955) (lf 122610245066955)) (lf 3244337)) (node (node (lf 18143888187405) (lf 8486421093999130017820) (lf 18143888187405) (lf 18143888187405)) (node (lf 11732417495893667069982) (lf 981890277923536960) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 128108608643271) (lf 127556637884486) (lf 128108608643271) (lf 128108608643271)) (lf 3359083))) (node (node (node (lf 1089541) (lf 864785690750451719) (lf 1089541) (lf 1089541)) (node (lf 30239321546787) (lf 8053850152) (lf 30239321546787) (lf 30239321546787)) (node (lf 58829979623499) (lf 1080983765390327898) (lf 58829979623499) (lf 58829979623499)) (lf 132507191877809)) (node (node (lf 1187979) (lf 1053947873035026439) (lf 1187979) (lf 1187979)) (node (lf 7449485359) (lf 1080958476085887020) (lf 7449485359) (lf 7449485359)) (node (lf 16040714439) (lf 6051198665889813790732) (lf 16040714439) (lf 16040714439)) (lf 3178765)) (node (node (lf 10256777031044682629126) (lf 1080949679992406044) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11437260579116744491030) (lf 918836585008037946) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 53332690001951) (lf 999900283084193824) (lf 53332690001951) (lf 53332690001951)) (lf 3162439)) (node (node (lf 2214846487) (lf 85769960734748) (lf 2214846487) (lf 2214846487)) (node (lf 4362477601) (lf 105561170116672) (lf 4362477601) (lf 4362477601)) (lf 15638257893) (lf 3391859))) (node (node (node (lf 73735) (lf 837769595309211702) (lf 73735) (lf 73735)) (node (lf 8486322024707295297670) (lf 7527109346167288709164) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8043708269824413548682) (lf 828739306377019400) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2023651)) (node (node (lf 1140957193) (lf 125353386082388) (lf 1140957193) (lf 1140957193)) (node (lf 16040583343) (lf 7527136373262611120182) (lf 16040583343) (lf 16040583343)) (node (lf 16174948497) (lf 1044923083875680268) (lf 16174948497) (lf 16174948497)) (lf 3227927)) (node (node (lf 1220745) (lf 7084369465202851627036) (lf 1220745) (lf 1220745)) (node (lf 9076653869361651925158) (lf 1053944574500323386) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6913024067) (lf 8781442903887011250214) (lf 6913024067) (lf 6913024067)) (lf 3342673)) (node (node (lf 14966579355) (lf 1053928082765594652) (lf 14966579355) (lf 14966579355)) (node (lf 13356277955) (lf 981896877006602316) (lf 13356277955) (lf 13356277955)) (lf 131407411765419) (lf 3383707))) (node (node (node (lf 221195) (lf 864793392096739386) (lf 221195) (lf 221195)) (node (lf 129205167038635) (lf 8486367059599694495788) (lf 129205167038635) (lf 129205167038635)) (node (lf 130305886871749) (lf 828752500516749320) (lf 130305886871749) (lf 130305886871749)) (lf 16577781943)) (node (node (lf 14027071633) (lf 1026940568519524363) (lf 14027071633) (lf 14027071633)) (node (lf 106114751766673) (lf 1026920777310175286) (lf 106114751766673) (lf 106114751766673)) (node (lf 47834326425623) (lf 828747003898052630) (lf 47834326425623) (lf 47834326425623)) (lf 3162407)) (node (node (lf 120409073885339) (lf 8486340029205837201436) (lf 120409073885339) (lf 120409073885339)) (node (lf 104466155454634) (lf 918839882871832640) (lf 104466155454634) (lf 104466155454634)) (node (lf 195719848296484) (lf 1044957170749915178) (lf 195719848296484) (lf 195719848296484)) (lf 3342687)) (node (node (lf 864779649745649808) (lf 864793387331960872) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 55531042021381) (lf 1026940568519524436) (lf 55531042021381) (lf 55531042021381)) (lf 15906480301) (lf 85770967449628)))) (node (node (node (node (lf 1204357) (lf 125353386082344) (lf 1204357) (lf 1204357)) (node (lf 55528088969221) (lf 1053954470104891432) (lf 55528088969221) (lf 55528088969221)) (node (lf 15637995717) (lf 1080989262411497558) (lf 15637995717) (lf 15637995717)) (lf 16040943791)) (node (node (lf 7527046286980775231620) (lf 105558753935371) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318390243469) (lf 1053936877918928940) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 127555697967112) (lf 7449731147) (lf 7449731147)) (lf 3260675)) (node (node (lf 10182981046450943836164) (lf 126453166309478) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12550824099) (lf 864793388674187322) (lf 12550824099) (lf 12550824099)) (node (lf 999920078253867210) (lf 999900282681540634) (lf 999920078253867210) (lf 999920078253867210)) (lf 3522871)) (node (node (lf 88521223397517) (lf 981870486714220572) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953575607) (lf 1053947873035206720) (lf 12953575607) (lf 12953575607)) (node (lf 131407277777063) (lf 1044946177512521798) (lf 131407277777063) (lf 131407277777063)) (lf 3506539))) (node (node (node (lf 4630585349) (lf 94567060373548) (lf 4630585349) (lf 4630585349)) (node (lf 56628540137507) (lf 128650914381864) (lf 56628540137507) (lf 56628540137507)) (node (lf 99740291233317385855918090) (lf 128650914381920) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 132506789224625)) (node (node (lf 1695889) (lf 105562176946240) (lf 1695889) (lf 1695889)) (node (lf 4228243495) (lf 8855491092258906521644) (lf 4228243495) (lf 4228243495)) (node (lf 62128917192783) (lf 828743704692031500) (lf 62128917192783) (lf 62128917192783)) (lf 3211535)) (node (node (lf 100615985488019) (lf 7084324429206577840156) (lf 100615985488019) (lf 100615985488019)) (node (lf 11437512784544503480342) (lf 8855355991966666555450) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14967070927) (lf 7305658340891777351716) (lf 14967070927) (lf 14967070927)) (lf 3293511)) (node (node (lf 4228112411) (lf 981870488727535644) (lf 4228112411) (lf 4228112411)) (node (lf 106115691323553) (lf 1026926276210622528) (lf 106115691323553) (lf 106115691323553)) (lf 1925227) (lf 3539315))) (node (node (node (lf 1122439) (lf 100064618528822) (lf 1122439) (lf 1122439)) (node (lf 26940786647049) (lf 837764095133827116) (lf 26940786647049) (lf 26940786647049)) (node (lf 1679437) (lf 1044916486537379848) (lf 1679437) (lf 1679437)) (lf 1859763)) (node (node (lf 3288473609) (lf 128652189450324) (lf 3288473609) (lf 3288473609)) (node (lf 35737416605737) (lf 864791190456238134) (lf 35737416605737) (lf 35737416605737)) (node (lf 6107603027) (lf 1044931879968833548) (lf 6107603027) (lf 6107603027)) (lf 3162395)) (node (node (lf 1515657) (lf 8043600157037493141532) (lf 1515657) (lf 1515657)) (node (lf 9076653868811560468630) (lf 981886981401952314) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15369789635) (lf 936849888703545382) (lf 15369789635) (lf 15369789635)) (lf 3473749)) (node (node (lf 1318945) (lf 918828887084204072) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 8634103159368411021388) (lf 13624729795) (lf 13624729795)) (lf 1071986469458493610) (lf 9060483083))) (node (node (node (lf 1269899) (lf 918836587893719098) (lf 1269899) (lf 1269899)) (node (lf 8633859947400709554314) (lf 918828887621337132) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121510062301325) (lf 7305658325498614562824) (lf 121510062301325) (lf 121510062301325)) (lf 3080313)) (node (node (lf 1543675923) (lf 126452897726560) (lf 1543675923) (lf 1543675923)) (node (lf 864788446912544912) (lf 1026920777310191670) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12618104422856248672278) (lf 8191075027137100775446) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3309863)) (node (node (lf 6862900449933387776138) (lf 7527136358968959959068) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 855786745484361882) (lf 8486421113790339317824) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1062977070778040516) (lf 1071957878195994672) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3490145)) (node (node (lf 2886000675) (lf 981886979388424232) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311491) (lf 128649974775892) (lf 125907840311491) (lf 125907840311491)) (lf 62129856929839) (lf 1035913685262712860))))) (node (node (node (node (node (lf 286725) (lf 94567060045864) (lf 286725) (lf 286725)) (node (lf 12013838499) (lf 1080966172666970152) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 126451891093588) (lf 1630279) (lf 1630279)) (lf 13503521126143666798638)) (node (node (lf 80999653353768227677749252) (lf 1026922978682372154) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131685) (lf 8855355984270085161004) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707800064226900869260) (lf 1044928581165465608) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16577716415)) (node (node (lf 12013707411) (lf 1035953267681312868) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 8412697182392592056374) (lf 1466419) (lf 1466419)) (node (lf 1558297154224209946) (lf 7305703369191469744150) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3522857)) (node (node (lf 1286173) (lf 8486367050803601473564) (lf 1286173) (lf 1286173)) (node (lf 532509) (lf 981890277923520576) (lf 532509) (lf 532509)) (node (lf 1892455) (lf 8781541988576371720240) (lf 1892455) (lf 1892455)) (lf 3457381))) (node (node (node (lf 1597575) (lf 131950724382760) (lf 1597575) (lf 1597575)) (node (lf 15369281699) (lf 8053751848) (lf 15369281699) (lf 15369281699)) (node (lf 15638077637) (lf 119854821277786) (lf 15638077637) (lf 15638077637)) (lf 62129856716849)) (node (node (lf 253963) (lf 105562176749632) (lf 253963) (lf 253963)) (node (lf 1062946280693907596) (lf 8486484153190006341676) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027448519) (lf 1044946173351772168) (lf 14027448519) (lf 14027448519)) (lf 3547567)) (node (node (lf 1286293) (lf 864776894657396764) (lf 1286293) (lf 1286293)) (node (lf 12349489316) (lf 8486367067296275890234) (lf 12349489316) (lf 12349489316)) (node (lf 14832853197) (lf 7305658338692754096160) (lf 14832853197) (lf 14832853197)) (lf 3277119)) (node (node (lf 720662262378037388) (lf 1080949679992766492) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12819325103) (lf 8634058116775067467840) (lf 12819325103) (lf 12819325103)) (lf 9076870068535266394310) (lf 3342703))) (node (node (node (lf 10000375941) (lf 94567060471852) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 819749695953223724) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410282221763) (lf 8855491123045232099428) (lf 120410282221763) (lf 120410282221763)) (lf 1085497268139327664)) (node (node (lf 1433735) (lf 1035940071326973963) (lf 1433735) (lf 1433735)) (node (lf 12819243183) (lf 837769591886659638) (lf 12819243183) (lf 12819243183)) (node (lf 12396716473473078771728) (lf 7674512144379207122956) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3178773)) (node (node (lf 12416458903) (lf 774704904257503260) (lf 12416458903) (lf 12416458903)) (node (lf 105015642841255) (lf 1026922976333430842) (lf 105015642841255) (lf 105015642841255)) (node (lf 193520556818464) (lf 999900283352629284) (lf 193520556818464) (lf 193520556818464)) (lf 3375437)) (node (node (lf 86441664369572614550798358) (lf 8486529180390187106332) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 106115221553312) (lf 1080969471739166784) (lf 106115221553312) (lf 106115221553312)) (lf 1630363545429098538) (lf 3449251))) (node (node (node (lf 9740061023700435124228) (lf 1035927978913873974) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 90067113590792198824411146) (lf 837764096744439852) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1495239061920104516) (lf 1044917586049024008) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 8121147479)) (node (node (lf 10805715085) (lf 125353386082390) (lf 10805715085) (lf 10805715085)) (node (lf 91880723694654925561987088) (lf 864791192066850870) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119860928987282) (lf 6493929535256949604372) (lf 119860928987282) (lf 119860928987282)) (lf 3522847)) (node (node (lf 85231410240267290920763402) (lf 7084387479601361141788) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4228341787) (lf 8634103149472806371386) (lf 4228341787) (lf 4228341787)) (node (lf 15772442819) (lf 8191264187117543702566) (lf 15772442819) (lf 15772442819)) (lf 3359067)) (node (node (lf 10625756950164884652048) (lf 1026915279751708712) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8338874188302428700867) (lf 8855491109851092566092) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 15906726093) (lf 837755301658050588)))) (node (node (node (node (lf 548875) (lf 105557411561479) (lf 548875) (lf 548875)) (node (lf 15235080355) (lf 105558888153128) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768159698950) (lf 1026940568519524438) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16175194347)) (node (node (lf 112711552868493) (lf 1053944576715079738) (lf 112711552868493) (lf 112711552868493)) (node (lf 3020251149) (lf 1026915279752036396) (lf 3020251149) (lf 3020251149)) (node (lf 1695823) (lf 8191147077034557440008) (lf 1695823) (lf 1695823)) (lf 16510599358)) (node (node (lf 14161207443) (lf 1080989263955099748) (lf 14161207443) (lf 14161207443)) (node (lf 1499315) (lf 8634103147273783115830) (lf 1499315) (lf 1499315)) (node (lf 122610379350171) (lf 127555698081814) (lf 122610379350171) (lf 122610379350171)) (lf 3326251)) (node (node (lf 15944730714125) (lf 918820091528314908) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244511) (lf 1053947873035190336) (lf 35738356244511) (lf 35738356244511)) (node (lf 13208400242012121219110) (lf 909831590682116158) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3408231))) (node (node (node (lf 1597587) (lf 819749699509993516) (lf 1597587) (lf 1597587)) (node (lf 15369281669) (lf 1080983764853276712) (lf 15369281669) (lf 15369281669)) (node (lf 1908873) (lf 1026940569861783642) (lf 1908873) (lf 1908873)) (lf 132507192107241)) (node (node (lf 647199) (lf 1026926277485690944) (lf 647199) (lf 647199)) (node (lf 3288719403) (lf 1026915279752134700) (lf 3288719403) (lf 3288719403)) (node (lf 14966972619) (lf 5534689831825006821388) (lf 14966972619) (lf 14966972619)) (lf 3260681)) (node (node (lf 47832446984211) (lf 1026906483658653724) (lf 47832446984211) (lf 47832446984211)) (node (lf 1499191) (lf 918836584202731578) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 8191147090228696973344) (lf 1826911) (lf 1826911)) (lf 3547567)) (node (node (lf 990879889489035404) (lf 1035913683047989276) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4362592305) (lf 1035933474257371200) (lf 4362592305) (lf 4362592305)) (lf 9076870068535266164902) (lf 3482023))) (node (node (node (lf 13221798021) (lf 1080958477629521964) (lf 13221798021) (lf 13221798021)) (node (lf 1035923583015338118) (lf 8633895976193365557292) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129206509461699) (lf 1080990362460094566) (lf 129206509461699) (lf 129206509461699)) (lf 811091)) (node (node (lf 1695919) (lf 112159246712908) (lf 1695919) (lf 1695919)) (node (lf 16040452267) (lf 8412553067204515938358) (lf 16040452267) (lf 16040452267)) (node (lf 16174948557) (lf 828744804203675660) (lf 16174948557) (lf 16174948557)) (lf 3326229)) (node (node (lf 10805747849) (lf 8855211860285916020764) (lf 10805747849) (lf 10805747849)) (node (lf 135802505322663) (lf 102262635135034) (lf 135802505322663) (lf 135802505322663)) (node (lf 7181475939) (lf 7305703377987562766374) (lf 7181475939) (lf 7181475939)) (lf 3178833)) (node (node (lf 14966595743) (lf 8634112140179386712092) (lf 14966595743) (lf 14966595743)) (node (lf 5570601027) (lf 1053954470104973388) (lf 5570601027) (lf 5570601027)) (lf 131407546245291) (lf 3187075))) (node (node (node (lf 1122437) (lf 1080963975456096310) (lf 1122437) (lf 1122437)) (node (lf 129204361732267) (lf 8043645201829859950636) (lf 129204361732267) (lf 129204361732267)) (node (lf 121510062301387) (lf 828750301493461000) (lf 121510062301387) (lf 121510062301387)) (lf 7986667575)) (node (node (lf 11879456905) (lf 119855827910746) (lf 11879456905) (lf 11879456905)) (node (lf 106114751783085) (lf 8633995060882726027318) (lf 106114751783085) (lf 106114751783085)) (node (lf 186922681532436) (lf 7305703368091958116372) (lf 186922681532436) (lf 186922681532436)) (lf 3277089)) (node (node (lf 120407194837147) (lf 8043618171436002656284) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911276715) (lf 1053944575440011322) (lf 105015911276715) (lf 105015911276715)) (node (lf 195719848542276) (lf 1044931881982099498) (lf 195719848542276) (lf 195719848542276)) (lf 3490139)) (node (node (lf 12953329821) (lf 837769590141796392) (lf 12953329821) (lf 12953329821)) (node (lf 55531042086981) (lf 125351037157460) (lf 55531042086981) (lf 55531042086981)) (lf 16175177901) (lf 85767544340491)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060384808) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 1053947873035026472) (lf 1351717) (lf 1351717)) (node (lf 127007486173379) (lf 128649974775894) (lf 127007486173379) (lf 127007486173379)) (lf 16175194287)) (node (node (lf 6346382602072256233604) (lf 918839886160166976) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577771) (lf 981879282807259180) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449747535) (lf 909828288926007304) (lf 7449747535) (lf 7449747535)) (lf 3187075)) (node (node (lf 1220629) (lf 1080990363735162982) (lf 1220629) (lf 1220629)) (node (lf 12550856883) (lf 8855491097756464660534) (lf 12550856883) (lf 12550856883)) (node (lf 122610245066907) (lf 8781587010278994346006) (lf 122610245066907) (lf 122610245066907)) (lf 3309873)) (node (node (lf 2214830101) (lf 8633995046589074866204) (lf 2214830101) (lf 2214830101)) (node (lf 11732412989545260630046) (lf 105559559422016) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 128108608643239) (lf 999910180299456586) (lf 128108608643239) (lf 128108608643239)) (lf 3391851))) (node (node (node (lf 872488965) (lf 864785695515344940) (lf 872488965) (lf 872488965)) (node (lf 30239724216359) (lf 1053967664244621352) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829979607107) (lf 1053967664244621408) (lf 58829979607107) (lf 58829979607107)) (lf 132507057856721)) (node (node (lf 1187975) (lf 1053947874981527616) (lf 1187975) (lf 1187975)) (node (lf 3154468903) (lf 94566053838892) (lf 3154468903) (lf 3154468903)) (node (lf 16040845519) (lf 6124985642184786214924) (lf 16040845519) (lf 16040845519)) (lf 3195149)) (node (node (lf 10256777044239291965446) (lf 85769960357916) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11437512784544503578662) (lf 8412634134196832010298) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12913153249393756454942) (lf 127555698163744) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3211591)) (node (node (lf 4228128799) (lf 8412697168098940895260) (lf 4228128799) (lf 4228128799)) (node (lf 1441187619047604256) (lf 8486529200181396406336) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 16175145191) (lf 3424627))) (node (node (node (lf 188423) (lf 837769595577647158) (lf 188423) (lf 188423)) (node (lf 26940786663461) (lf 837764094328520748) (lf 26940786663461) (lf 26940786663461)) (node (lf 8634004080183119200394) (lf 1044912088490803208) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2023635)) (node (node (lf 2214731789) (lf 126452897726548) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 864791189650931766) (lf 1450033) (lf 1450033)) (node (lf 1080978823360118928) (lf 828753600296828940) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3277079)) (node (node (lf 1515669) (lf 7527091322972686172188) (lf 1515669) (lf 1515669)) (node (lf 9076653869361651925142) (lf 102262635151418) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6913024035) (lf 882806693175001126) (lf 6913024035) (lf 6913024035)) (lf 3375445)) (node (node (lf 12819095703) (lf 1080949680529866780) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 1026932871938179148) (lf 13624713411) (lf 13624713411)) (lf 129207851638955) (lf 85770966892555))) (node (node (node (lf 352267) (lf 918836583665713159) (lf 352267) (lf 352267)) (node (lf 129205167055019) (lf 8633941012189639344172) (lf 129205167055019) (lf 129205167055019)) (node (lf 112713566560397) (lf 1044925282630533128) (lf 112713566560397) (lf 112713566560397)) (lf 25233924214)) (node (node (lf 14027202705) (lf 1035947767908483083) (lf 14027202705) (lf 14027202705)) (node (lf 132504104607917) (lf 1053942375477051446) (lf 132504104607917) (lf 132504104607917)) (node (lf 65427317907527) (lf 6125039690877872898070) (lf 65427317907527) (lf 65427317907527)) (lf 3211559)) (node (node (lf 102815008776339) (lf 8633913981795782049820) (lf 102815008776339) (lf 102815008776339)) (node (lf 104466155454618) (lf 8043699256020504772672) (lf 104466155454618) (lf 104466155454618)) (node (lf 130307766132901) (lf 891813893100847152) (lf 130307766132901) (lf 130307766132901)) (lf 3375457)) (node (node (lf 1335331) (lf 918836583665713192) (lf 1335331) (lf 1335331)) (node (lf 11953940561512599404548) (lf 1053962166686400596) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1957999) (lf 1026906483658555399)))) (node (node (node (node (lf 1335429) (lf 125353654517800) (lf 1335429) (lf 1335429)) (node (lf 10773096719422698307588) (lf 112158239719464) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1712327) (lf 125352379449430) (lf 1712327) (lf 1712327)) (lf 16040911055)) (node (node (lf 139275) (lf 105562445086784) (lf 139275) (lf 139275)) (node (lf 130304007577765) (lf 1080958476085805100) (lf 130304007577765) (lf 130304007577765)) (node (lf 6375989319) (lf 1071957875511640072) (lf 6375989319) (lf 6375989319)) (lf 3318163)) (node (node (lf 1243039678521843716) (lf 128651921129578) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 12550824083) (lf 864793388808405050) (lf 12550824083) (lf 12550824083)) (node (lf 999920078253867162) (lf 127555698114586) (lf 999920078253867162) (lf 999920078253867162)) (lf 3440955)) (node (node (lf 121506572230805) (lf 85768350105628) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953575599) (lf 1080969471202082880) (lf 12953575599) (lf 12953575599)) (node (lf 135805324288199) (lf 1071984267951456326) (lf 135805324288199) (lf 135805324288199)) (lf 3162479))) (node (node (node (lf 4630618117) (lf 94567328809004) (lf 4630618117) (lf 4630618117)) (node (lf 56628540203047) (lf 131949449314344) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291233317385788735498) (lf 131949449314400) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1085498367919587536)) (node (node (lf 1302667) (lf 112159246434380) (lf 1302667) (lf 1302667)) (node (lf 7449468967) (lf 1053936878858616876) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192781) (lf 7010429357724455305228) (lf 62128917192781) (lf 62128917192781)) (lf 3244303)) (node (node (lf 819742003734659206) (lf 7527046286976412385308) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101717107957927) (lf 918836586618650682) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967070879) (lf 1044926384021225508) (lf 14967070879) (lf 14967070879)) (lf 3342663)) (node (node (lf 6375596059) (lf 1026906483659112476) (lf 6375596059) (lf 6375596059)) (node (lf 106115288670369) (lf 8855473088855513284672) (lf 106115288670369) (lf 106115288670369)) (lf 61030076801099) (lf 3252619))) (node (node (node (lf 1237127) (lf 981884783385329718) (lf 1237127) (lf 1237127)) (node (lf 1333091880732508196) (lf 8412553061706957799468) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 44535388921925) (lf 6124994647185017716744) (lf 44535388921925) (lf 44535388921925)) (lf 1728691)) (node (node (lf 5435957257) (lf 131950455947348) (lf 5435957257) (lf 5435957257)) (node (lf 62125695672361) (lf 8412580088802280210486) (lf 62125695672361) (lf 62125695672361)) (node (lf 6107619411) (lf 909828289194442764) (lf 6107619411) (lf 6107619411)) (lf 3195163)) (node (node (lf 828750302433935496) (lf 819740900531290140) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12953526455) (lf 1026922976333529146) (lf 12953526455) (lf 12953526455)) (node (lf 15369789603) (lf 999900283486847014) (lf 15369789603) (lf 15369789603)) (lf 3490133)) (node (node (lf 53330676293663) (lf 94563637493800) (lf 53330676293663) (lf 53330676293663)) (node (lf 14161600707) (lf 8855464088253328293964) (lf 14161600707) (lf 14161600707)) (lf 1062978719843958954) (lf 85770966990876))) (node (node (node (lf 1400971) (lf 102263641767994) (lf 1400971) (lf 1400971)) (node (lf 8633913991695816810634) (lf 918828887755554860) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 130306155323533) (lf 8191102041038283653128) (lf 130306155323533) (lf 130306155323533)) (lf 1941725)) (node (node (lf 1812111379) (lf 126450683084811) (lf 1812111379) (lf 1812111379)) (node (lf 1080969475564880044) (lf 1035927976699150390) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1794139) (lf 8781370837496880168982) (lf 1794139) (lf 1794139)) (lf 3326247)) (node (node (lf 8043492070650799079562) (lf 864776895999770652) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 532539) (lf 8633995066380284166208) (lf 532539) (lf 532539)) (node (lf 1062977070778040484) (lf 1044939578966261808) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3514795)) (node (node (lf 3422871587) (lf 102261024309288) (lf 3422871587) (lf 3422871587)) (node (lf 15369609413) (lf 8053850196) (lf 15369609413) (lf 15369609413)) (lf 62129856897103) (lf 1035913683047514123))))) (node (node (node (node (node (lf 548869) (lf 100059182333963) (lf 548869) (lf 548869)) (node (lf 15235063971) (lf 102262634922024) (lf 15235063971) (lf 15235063971)) (node (lf 12027664488512300269574) (lf 1080992560946430036) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 13503521126143398363182)) (node (node (lf 81000833945388945089052676) (lf 1035930177937129530) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288703019) (lf 918828890037256236) (lf 3288703019) (lf 3288703019)) (node (lf 8707854109071898132620) (lf 828759097586614280) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16040845503)) (node (node (lf 14161191059) (lf 1035953265466703883) (lf 14161191059) (lf 14161191059)) (node (lf 3959873587) (lf 8855419040162426601526) (lf 3959873587) (lf 3959873587)) (node (lf 1558295504352788506) (lf 7674638250666331865110) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3162411)) (node (node (lf 18143888236565) (lf 8633941003393546321948) (lf 18143888236565) (lf 18143888236565)) (node (lf 368669) (lf 105559559405632) (lf 368669) (lf 368669)) (node (lf 61029808365639) (lf 1044946176036126768) (lf 61029808365639) (lf 61029808365639)) (lf 3506533))) (node (node (node (lf 1204363) (lf 9060679720) (lf 1204363) (lf 1204363)) (node (lf 11611185285) (lf 131948912230440) (lf 11611185285) (lf 11611185285)) (node (lf 1908933) (lf 8486529214475047567450) (lf 1908933) (lf 1908933)) (lf 202317723713616)) (node (node (lf 385035) (lf 1026926274868150279) (lf 385035) (lf 385035)) (node (lf 1062944631225090188) (lf 8634058105779951190060) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966989007) (lf 1044949471886704648) (lf 14966989007) (lf 14966989007)) (lf 3178761)) (node (node (lf 1220741) (lf 918820090991149084) (lf 1220741) (lf 1220741)) (node (lf 12349489300) (lf 8633941019886220738618) (lf 12349489300) (lf 12349489300)) (node (lf 14832853149) (lf 8191102054232423186464) (lf 14832853149) (lf 14832853149)) (lf 3309887)) (node (node (lf 990879889489084564) (lf 85769960718364) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12819325087) (lf 8855419045659984740416) (lf 12819325087) (lf 12819325087)) (lf 9076870068535266394278) (lf 3408241))) (node (node (node (lf 11074117765) (lf 94567328907308) (lf 11074117765) (lf 11074117765)) (node (lf 127005338427555) (lf 8043600165833586163756) (lf 127005338427555) (lf 127005338427555)) (node (lf 129206375243971) (lf 1053967665184194660) (lf 129206375243971) (lf 129206375243971)) (lf 974947)) (node (node (lf 1695879) (lf 1053954472051294284) (lf 1695879) (lf 1695879)) (node (lf 16040468655) (lf 837769592020877366) (lf 16040468655) (lf 16040468655)) (node (lf 14027448525) (lf 8191020978444014092300) (lf 14027448525) (lf 14027448525)) (lf 3195157)) (node (node (lf 1319063) (lf 8412490002516081475612) (lf 1319063) (lf 1319063)) (node (lf 105015642841239) (lf 1035930175722389562) (lf 105015642841239) (lf 105015642841239)) (node (lf 193520556703776) (lf 127555698196516) (lf 193520556703776) (lf 193520556703776)) (lf 3391821)) (node (node (lf 10805829787) (lf 8634103132980131954716) (lf 10805829787) (lf 10805829787)) (node (lf 1597507) (lf 1053954470104957004) (lf 1597507) (lf 1597507)) (lf 1630363545428901930) (lf 3473785))) (node (node (node (lf 1188959098322862084) (lf 1035927976698888203) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 90068884478223274941366282) (lf 7527136367765052981292) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1495239061920104460) (lf 6493947543058389352456) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 8121147447)) (node (node (lf 11879456909) (lf 126450683002891) (lf 11879456909) (lf 11879456909)) (node (lf 91882494582086001678942224) (lf 918834385179476022) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 186922681647172) (lf 828747003763834900) (lf 186922681647172) (lf 186922681647172)) (lf 3178785)) (node (node (lf 85232590831888008332066826) (lf 7527109337371195686940) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576115755) (lf 8855464078357723643962) (lf 34638576115755) (lf 34638576115755)) (node (lf 15772442787) (lf 1044946175365038118) (lf 15772442787) (lf 15772442787)) (lf 3391835)) (node (node (lf 10805829789) (lf 1053936877918584872) (lf 10805829789) (lf 10805829789)) (node (lf 1613893) (lf 1053954471044661324) (lf 1613893) (lf 1613893)) (lf 15906726061) (lf 864776899422322716)))) (node (node (node (node (lf 286739) (lf 105562176487464) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 981890277923356712) (lf 12013887651) (lf 12013887651)) (node (lf 13893165251) (lf 1080983764853276758) (lf 13893165251) (lf 13893165251)) (lf 16175194343)) (node (node (lf 95118293049477) (lf 1080966174210916410) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288703013) (lf 1053936877918912556) (lf 3288703013) (lf 3288703013)) (node (lf 5436465227) (lf 1044931879700398088) (lf 5436465227) (lf 5436465227)) (lf 15973728446)) (node (node (lf 12013756563) (lf 1053968763756265483) (lf 12013756563) (lf 12013756563)) (node (lf 1532083) (lf 8855464076158700388406) (lf 1532083) (lf 1532083)) (node (lf 121510733439131) (lf 7453376400973216923670) (lf 121510733439131) (lf 121510733439131)) (lf 3391789)) (node (node (lf 1946378261) (lf 918820091662532636) (lf 1946378261) (lf 1946378261)) (node (lf 35738356211743) (lf 1080969471202066496) (lf 35738356211743) (lf 35738356211743)) (node (lf 13208400238163494748198) (lf 999906881764573252) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3424615))) (node (node (node (lf 1597603) (lf 837764097751072812) (lf 1597603) (lf 1597603)) (node (lf 1026915284114751620) (lf 119854821228584) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1044949476048404616) (lf 8855473103149164445786) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 132507192074449)) (node (node (lf 647215) (lf 1035933476472012864) (lf 647215) (lf 647215)) (node (lf 3288719399) (lf 1035922479141093420) (lf 3288719399) (lf 3288719399)) (node (lf 16040714443) (lf 5682263784414951669772) (lf 16040714443) (lf 16040714443)) (lf 3293449)) (node (node (lf 47832447049751) (lf 1035913683047612444) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638307680279) (lf 918836584336949306) (lf 34638307680279) (lf 34638307680279)) (node (lf 53332690034775) (lf 1044931881311010848) (lf 53332690034775) (lf 53332690034775)) (lf 3178821)) (node (node (lf 1302559) (lf 1053928081825906716) (lf 1302559) (lf 1302559)) (node (lf 4362592289) (lf 1053947873035288640) (lf 4362592289) (lf 4362592289)) (lf 9076870067985174806694) (lf 3506545))) (node (node (node (lf 7231862348606289805445) (lf 94567060668460) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1035927981061849222) (lf 8855256905078282829868) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129207314800843) (lf 1080992561483350122) (lf 129207314800843) (lf 129207314800843)) (lf 811059)) (node (node (lf 7600842271574581133446) (lf 9060401236) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819226791) (lf 8633913996089433210934) (lf 12819226791) (lf 12819226791)) (node (lf 14027432081) (lf 7305586270103599759372) (lf 14027432081) (lf 14027432081)) (lf 3162391)) (node (node (lf 1319061) (lf 774704905868115996) (lf 1319061) (lf 1319061)) (node (lf 135801968320663) (lf 981886979388653626) (lf 135801968320663) (lf 135801968320663)) (node (lf 6778806307) (lf 8191147093527231856678) (lf 6778806307) (lf 6778806307)) (lf 3244369)) (node (node (lf 10671579287) (lf 1035913684256079900) (lf 10671579287) (lf 10671579287)) (node (lf 5033746499) (lf 8412697194487219961932) (lf 5033746499) (lf 5033746499)) (lf 131407411962059) (lf 3219847))) (node (node (node (lf 1187977) (lf 100064618807350) (lf 1187977) (lf 1187977)) (node (lf 102815948431523) (lf 864785692898099244) (lf 102815948431523) (lf 102815948431523)) (node (lf 130306155323595) (lf 7674566185375712411656) (lf 130306155323595) (lf 130306155323595)) (lf 2023655)) (node (node (lf 14026940553) (lf 1026940568519524359) (lf 14026940553) (lf 14026940553)) (node (lf 132503030849709) (lf 918834387595395126) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232641470535) (lf 1044931880505704468) (lf 52232641470535) (lf 52232641470535)) (lf 3195173)) (node (node (lf 102814874558611) (lf 837755299040804892) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015911276699) (lf 1080966173204283450) (lf 105015911276699) (lf 105015911276699)) (node (lf 195719848542244) (lf 127555698245674) (lf 195719848542244) (lf 195719848542244)) (lf 3539291)) (node (node (lf 106113677893777) (lf 100061329932328) (lf 106113677893777) (lf 106113677893777)) (node (lf 46734412128261) (lf 128649974693972) (lf 46734412128261) (lf 46734412128261)) (lf 15906676941) (lf 85770967367708)))) (node (node (node (node (lf 1106053) (lf 9060401192) (lf 1106053) (lf 1106053)) (node (lf 55528088969251) (lf 1080969471201902632) (lf 55528088969251) (lf 55528088969251)) (node (lf 1035941177349128326) (lf 8053850198) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16040943847)) (node (node (lf 7526974222789667537028) (lf 105558753935367) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 95119232770189) (lf 1026915279752052780) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214727) (lf 936849886690279432) (lf 5302214727) (lf 5302214727)) (lf 3195139)) (node (node (lf 46731190509587) (lf 126452897874022) (lf 46731190509587) (lf 46731190509587)) (node (lf 12282388643) (lf 1080963974181027894) (lf 12282388643) (lf 12282388643)) (node (lf 122610245001371) (lf 1071984264730230806) (lf 122610245001371) (lf 122610245001371)) (lf 3359031)) (node (node (lf 1946329101) (lf 918820093944234012) (lf 1946329101) (lf 1946329101)) (node (lf 106115691405495) (lf 1026926274868330560) (lf 106115691405495) (lf 106115691405495)) (node (lf 135805726957799) (lf 127556906319946) (lf 135805726957799) (lf 135805726957799)) (lf 3441003))) (node (node (node (lf 1409359877) (lf 864785690750451723) (lf 1409359877) (lf 1409359877)) (node (lf 56628003282983) (lf 125352379449384) (lf 56628003282983) (lf 56628003282983)) (node (lf 99739700883462732043010058) (lf 125352379449440) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 132507057856689)) (node (node (lf 1302673) (lf 1053947873035026443) (lf 1302673) (lf 1302673)) (node (lf 4228243499) (lf 8855464070661142249516) (lf 4228243499) (lf 4228243499)) (node (lf 8781650092566125297862) (lf 6272559594774731063308) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3244301)) (node (node (lf 84023517546408279781031942) (lf 6715389547731715719196) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437512784544503578646) (lf 8486421110491804434490) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12913153249393488019486) (lf 8781587015776552484896) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3227975)) (node (node (lf 6375612447) (lf 8486484144393913319452) (lf 6375612447) (lf 6375612447)) (node (lf 106115691389105) (lf 8634103152771341254720) (lf 106115691389105) (lf 106115691389105)) (lf 16175145189) (lf 3473779))) (node (node (node (lf 319495) (lf 864791193073483830) (lf 319495) (lf 319495)) (node (lf 22542605918217) (lf 837764094462738476) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634058123378647646346) (lf 5534689829625983565832) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 2023603)) (node (node (lf 5435957261) (lf 126450682986507) (lf 5435957261) (lf 5435957261)) (node (lf 35737416622121) (lf 864791189785149494) (lf 35737416622121) (lf 35737416622121)) (node (lf 1728595) (lf 1044926382410612748) (lf 1728595) (lf 1728595)) (lf 3293463)) (node (node (lf 1319049) (lf 819740899725983772) (lf 1319049) (lf 1319049)) (node (lf 9076626847213796245654) (lf 8412697184591615311930) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15504023779) (lf 891813892429758502) (lf 15504023779) (lf 15504023779)) (lf 3391829)) (node (node (lf 14966579351) (lf 837764092583575592) (lf 14966579351) (lf 14966579351)) (node (lf 14161584323) (lf 1053954470105055308) (lf 14161584323) (lf 14161584323)) (lf 1071986469458690250) (lf 9060024331))) (node (node (node (lf 614411) (lf 918836587625283642) (lf 614411) (lf 614411)) (node (lf 129205167022243) (lf 8855301941074556616748) (lf 129205167022243) (lf 129205167022243)) (node (lf 121509793849485) (lf 6494001586253917896712) (lf 121509793849485) (lf 121509793849485)) (lf 25233924214)) (node (node (lf 7674638256168252833928) (lf 119855828107354) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132503030833297) (lf 100063611879478) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232641372183) (lf 6493974572352735019030) (lf 52232641372183) (lf 52232641372183)) (lf 3227943)) (node (node (lf 120409073901723) (lf 8855274910680699322396) (lf 120409073901723) (lf 120409073901723)) (node (lf 104466155389082) (lf 918839883542921280) (lf 104466155389082) (lf 104466155389082)) (node (lf 128108474179749) (lf 909828291610361904) (lf 128108474179749) (lf 128108474179749)) (lf 3408225)) (node (node (lf 2617548835) (lf 102260219002920) (lf 2617548835) (lf 2617548835)) (node (lf 13758931139) (lf 119854821228628) (lf 13758931139) (lf 13758931139)) (lf 62129856929895) (lf 1026906486007955484)))) (node (node (node (node (lf 1597573) (lf 126453166161960) (lf 1597573) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 6443139112) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638077639) (lf 126451891093590) (lf 15638077639) (lf 15638077639)) (lf 16040911023)) (node (node (lf 253969) (lf 105562176667712) (lf 253969) (lf 253969)) (node (lf 130303739076749) (lf 94566053756972) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731143) (lf 1044939576281907208) (lf 7449731143) (lf 7449731143)) (lf 3350935)) (node (node (lf 10537312403) (lf 131950456012912) (lf 10537312403) (lf 10537312403)) (node (lf 12416606373) (lf 8043645209526441345082) (lf 12416606373) (lf 12416606373)) (node (lf 999920078253801626) (lf 828752502127362080) (lf 999920078253801626) (lf 999920078253801626)) (lf 3522875)) (node (node (lf 121506572230797) (lf 1026906483659014172) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953575583) (lf 105561170034752) (lf 12953575583) (lf 12953575583)) (node (lf 135805324288167) (lf 1044957172897398858) (lf 135805324288167) (lf 135805324288167)) (lf 3244399))) (node (node (node (lf 4630683653) (lf 94567060389932) (lf 4630683653) (lf 4630683653)) (node (lf 88858040197222780681601030) (lf 6863008545114027376684) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 113813212455107) (lf 8634112179761805312100) (lf 113813212455107) (lf 113813212455107)) (lf 1085498367919587504)) (node (node (lf 1433739) (lf 981896878013235276) (lf 1433739) (lf 1433739)) (node (lf 7449600047) (lf 1080958476622889004) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192721) (lf 7231790286609372577804) (lf 62128917192721) (lf 62128917192721)) (lf 3260687)) (node (node (lf 10805764245) (lf 774704903452196892) (lf 10805764245) (lf 10805764245)) (node (lf 105015777091751) (lf 102260353433658) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610177917086) (lf 828759099465662500) (lf 122610177917086) (lf 122610177917086)) (lf 3162443)) (node (node (lf 4228112407) (lf 1035913683048071196) (lf 4228112407) (lf 4228112407)) (node (lf 106115624272048) (lf 1035933475465379904) (lf 106115624272048) (lf 106115624272048)) (lf 61030076604459) (lf 3375481))) (node (node (node (lf 1368199) (lf 100064618610742) (lf 1368199) (lf 1368199)) (node (lf 1333088032240467976) (lf 8486340038001930223660) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 44535388921869) (lf 6493929528659879837704) (lf 44535388921869) (lf 44535388921869)) (lf 135255098540210)) (node (node (lf 3288604689) (lf 9060679764) (lf 3288604689) (lf 3288604689)) (node (lf 62126769446957) (lf 8486367065097252634678) (lf 62126769446957) (lf 62126769446957)) (node (lf 5839151123) (lf 999900281742016524) (lf 5839151123) (lf 5839151123)) (lf 3244315)) (node (node (lf 1269787) (lf 8412535038512355262492) (lf 1269787) (lf 1269787)) (node (lf 1515703) (lf 1053944574500405306) (lf 1515703) (lf 1515703)) (node (lf 15772475619) (lf 127555698212902) (lf 15772475619) (lf 15772475619)) (lf 3359063)) (node (node (lf 53330676293661) (lf 94563771711528) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235342531) (lf 1026932873280389196) (lf 15235342531) (lf 15235342531)) (lf 1071985919098699946) (lf 774704906874748956))) (node (node (node (lf 1663115) (lf 102263641784378) (lf 1663115) (lf 1663115)) (node (lf 8633913990596238000266) (lf 8043699245025388494892) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 121509793800333) (lf 1044926382142177288) (lf 121509793800333) (lf 121509793800333)) (lf 1933532)) (node (node (lf 1812127763) (lf 128651921014880) (lf 1812127763) (lf 1812127763)) (node (lf 1080961229026328720) (lf 1053942375477067830) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52232909840411) (lf 6494001593950499291158) (lf 52232909840411) (lf 52232909840411)) (lf 3408169)) (node (node (lf 8043618172539944263818) (lf 864776896133988380) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 483373) (lf 8855355995265201438784) (lf 483373) (lf 483373)) (node (lf 1044961022799544484) (lf 7305793455477668479024) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3375461)) (node (node (lf 6644097059) (lf 1026922976333217832) (lf 6644097059) (lf 6644097059)) (node (lf 15369543813) (lf 1053967664244621396) (lf 15369543813) (lf 15369543813)) (lf 62129856897071) (lf 1053928083772227612))))))
set_option maxRecDepth 524288 in
private def p24929 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x71639681c48e571cb4395471f8e5a1c7a382c72d0e091dee3be877a8edb1df43b647638efa1d8a3aec77d0eb91d2e3be874a8f331eb43cc47918f5a1e423a4c7ad0e911e163d687848d371f4c34d47938fa61e4a3c5c7d30f151ca639487a48ee71ca43b947538e521d4a3b8c7710f451bc63b886f08ddb1e8437646978f9e1a5a398c7cf0e611bbe3e786ee8ca31eec32847b18f721942372c7b70ca11a6e3d88650838b1b940e240158d36005234cc69900291a5e34b80148d271a4c00a4e5d81b2014c72e4ea586d206ec15b83909c1f015c7074e2781fe01547134e4d80be39326f6c07d1bd937be03e8dee88a701fc229409b80f2026a04cc0790131092e02f824a88ab01fc22a445780fe115a129c05f04a5093e02f824e849b017c126425180be0942140c07d050109e603e827884f701f413d427d80fa09f26ddc07d1b7509fe03e827e827b017409e409780f2025a04ac079012936c603d8db082fb01ec0be417b80f605ea0c0c07b0301369e02f8da69d471bac0f14e5d9cba0192750c56500613a7e15880df07620b9220bc061082d3a7671a87229d37179c1524e998c1a1a3a393c7710e4d342e6ac83311a151d0e39487428d671acc36dc7cd0db53a5e07d81309d2b01ec0e98e709b7b080411747098e1209a235fc07d1b7902c635f80b0894b03d425280ce9ce303d4369c4a7019d1b2e3d086ca8d7b014c05880530d7a1ef43698e7102613a4e31284c29d2301d471e4e8f8e661a9a34ac05300ee1a5473d4e8d8dba1cd2739c3cf1ce5383e15a8e0e9d1703d47434e898e6a1d063e787409d0f01f416080ce9d0b0bdc0674e33816238cc099445980fe1162741c05f0586033a73fc1bb00e639fa740c3310df539fe07f8e7d866238f2044c035011139ee2478053079e102273cc053081139de3a684c28d871b0c0584e7580a604ca739c5bf087939c6196824a9b9315046e44e6f87f6160235cc6b90161384e70982408f671f443d986509cdb18ec1804e6b80a6095c01c80648e271aac3894e6981b2096415786fa9ccf0d7c1aa4e658a82131270fc1af016e032430383930c460eac18046fb80a638e43b886fb047e003c0028e1e9c73014c35786d71c711c963d087249cc70a0c17d4e23802a02c471186968e171dc4385473d8e521cf235dc6bb0161372605884c51b921ae2730c03700a603640c380670d8e046272fc3f91b85397672081e29c5308047144e5b80a6034c04280670d6f1aac35b426586d2099272cc4dd1caf14bc2814e0780be381a72ac07504c9394e12e87030f8d3946073829b05f51bce03c80e705361bca727c21506513936161824a8e071eb43814e0d816238340334e4b89b63812351c6a30eb9381e1618e069c93379c2a247678fa21d9a3e1c7c50f851b0636080b08eaf1f443ab4e47824a0c9a0d0c3c501ca0682363c6c70f9e1aa2722c4a9019d382e05b80bd1c151c260588e230e111c1e3e687069c8707ec2c482448def1ef437b4e418dd61aae3de86aa9c7b01540588e33026d1ad63e786b49c2f194470b877e8de7011c04a469f8f9e1c2234ec0571c791a5639e80b10d3e1b0a034c6f30df61a5434e86a70e7601a2717c6bd016101a671780689c7f02c420486bd0e6f1ef439b4e3d83f6090271dc3cf09ee103271cc065000604c2174c2e9016138de71980b09c6338c40584e358f7a1b4a719c6d30f7a1af2718c6bf0b3a04c2174c6c105d21c5634e87149c5f001c20441a180f2068470546cf8f9a1b3a716c05500720364715c0650162383670686a69c530b3c02f833f0495386e70d86f29c4f06e40984e258f9a1bca36ec7cf0db91cce3e687329c471f3c35d41e58dce0792710c0df03c602c470686e682ff01ec0bf46f9816e0bea36ac6d50f421be270fc13100ca38763678e1b8f9a1a9a70cc7cf0d8d385e3e987b09c2301f47084e158d3a1bea3cac7d10f29384e37d80b10d3a1b02708c2cb04f9383e0fd823e8e230b9405887111c1b1f3435c4e0b808a0252704c05f059e381e100824a8f57017c167820104991a8635087aa830701ec0c1471b8c1e1a2a352c6a50e350836105820d0cbd381627486798eba19e4351c6a30f91380e33186749c030c341934dff9bb200c26fec54509b21de43ac84e89bf7080c023822e8e2f1f4c38b4df988ba36926fbc5250cfd1ed63da86509beb134432047598f8a1d626f9c0f3078937c63aa87658fa61d923afc7d30ebd0be61ba8377063609ea178c2f905e2033a6f7c2cb04f137b6164827a9bd717942928449090137a633a85431bcf1f0c3e287789bcb13642734205840a080c1bc4de386ea0de403e8203059609ea6f0c39906e937161ed8dc48e431f343904ddf8e7216763d086d48b27164c2ce865e9bbb0c3c1924ddb8182031c0184dd9840a081c32f4dd7896a033a6eac10709c9374e0e6853e9ba302d406181f29b9f17cc33f4dcd860203240f94dcb81e20ef41804dc98f9a1d326e3c121044200c26e2c07f0956114a235c07f07aa11ac25184529b8708b411280309b8317cc6dfc5290cfd36f6166827c9b77082413c4db98866171a33bc6770ade36de3e087818fa21e026dac4330a0d36ce33286789b6304440be4daf8cce19e26d6cb8f07062a426d5c385070e29da6d4c989070625326d3c2090592094a6d2c52f09ba14026d1c23904b9) (ReplayFast.packedGroup 6 0x99a175c62505d53c1e0e78109027938de0d98e3702693c160e8837105960ea2781c3711bdd0c0e073809885fb0c0c05c82fc9e030e5c18a83729dff14a404981ac9dfb25a41c28b1a9df7152c2b74ef989b213a277bc10302f53bd62f0867e8f2f1df43cb4ef18d4218aa771c0e901313a1632d85809a331d5c3c0856d0c9a139a489c2290651243e2db857a920f08a447ec30f065123d61b0832a91af149404988c582e606aa458c27306f122262ac85d690931494224851a8ffb149c0b9851c8f37379c33a476f8aba00c23a4c7c90ce91c7e3e086748e3b15742ad80308b9b13a4273811507ce06b424585c783b612e42a3450985de3a12282c615019d01c603888fc86d709cc2ec40718b9a19fc2e6807300ee0dac3cd874b0eda01c447a8ee111ad01c603b80710a4e149446b87fd118a0e141c38ee308ce11a44588849122612e41f682f51de219121b5c749121e173438e807300ee01d42e385c9123217d42a4864f120e1a24345852d0712142447a85050ede1c7c1b58889073222c41c1838510921ff41148ef50afa16dc489450980e601dc03a85270a12143428587fd0cbe34641c0836d11113bb60aa81a68e93173433f85cd00e601dc0388eed0ffa149c2948ef511ae23d446289131dc218343b5874908ce11a425c83ed1ded3bb6776838511613bde31e8ef18b6e241a776c71d1dda22241cc868b0c1a244c77a8ef10ff93bd603980770a4e14a446b88f5118a3b847718ef38e921daa778c387109209cc777c30f06e53bb62e6807300ee01c41bf838110921ff4293852911ae23d44628ee10ed61d247718467122612e43068ee585ea19022e6c07700e217344898ee50bd617a43cd88c5120e1d2c23483ed11ad239e101827a8b9b1c7447385cc9dc701dc0388eea8b9b01dc03a85cd120e17c42f18849121e171c2fa868b06fe0e0c44483991161173648c890f0bce21241bf8383111222c418783990d1617341b9491980ee01d477148e78c461c7403b80710f361d2c77685f30bca21241bf8383111222c418783990d1a1a2c1b982cd096a1882433c6750f861e5a38ec71d1232198403b807110ce222433a87c10e8e1e54772837f1dde244a433c71d0cfa239c48c86610cae01cc03b807110ce22c46f08ee911ea05cc3fe86750f821d1c3ca8ee512260e1c777c8490be63bb64628eeb897a119a433c8e7123219c443386570caa01dc6d787c10ece369447a83850ffa05cc28e8d0b8d0a0dd238ec8e7123219c443380770e3a22c46d787c10ece369447a867f0a4e0e143fe471d91ce246433886610cae01cc38e8d0b11ea3ba672c8ee70ed1342e43380771dd222246f083730cfe14440bb81791b4e04f41b08d0a9dd319fc29383810ff91c7648c867110ce1984039807507120e64444830706d61c74773c7c30ce93b9603b80750bd21784483890f1dc715342e44ee189b6141a76fc0570e761cdc70a8e2f00160902372c5250a411ad62c687910dc902160f186b501090e561b483949d1f102474780649dbb073407986d29bbf015427b87bb1bbe04da1c8c2b107620e4276dc55f0bad3b6615883b10d821c9c1c84ed78076102476ace8f00cd3b4e16283b71cd93b462f984888a2b14546d84ecf8a1a14fa766c22f06220c9a753c5e31d4d3a860bd817f0222146a70dc5671d4115a62b4865e87bf01e40d543dd87be0f7432f470980ea0adc1b487089b1b386c1204d0b9a163632765c6130d113b2616280f107760bea763c1f71cd6386c11f4ec5861a0c92736c0f51cd93b0e02e81d5019d021e01a846300ce1adc0434ec18bca177275fc5e51b7d3af630c86889d77125435d4eb98ab215ea75bc5e11d6b18342ed4eb3858e18c417f4eb1853a19fa757c1d90751371e0b28dc70dbd3ab617d83010bda0a9a755c2c503b239c2754c5eb1b7d375e0ec8dd68dd3179c15346b58d6a1ba26ebc2d31bad3a9e2ac85dc9ceb04c473a81189d2f118c0434e7f8eca1dd42a14e7982661b5412240158b3a005231ac6350cfd0a7e14f867e9cef1ae436186a70e7a019400384069ceb1b3c3624e7389ee04da0f2c6b903c939a635c8e769ccb1b2c00a4e6187a6105a72dc30f06f1390e1b183a89c771aac0324e2d8792102270fc4cd0c89384e2f78dbe9b9b0d8c1d583a89b8f1b2408c46518d4a19421ecc3d907ae197a1acc0651c3a389a1a8c3510cae0d6235ec05f0d7936ae2508e1e9b53015c7094695892e1a52034c05900d11f4e0d98e2c8fa3049c6e3426580ea09923e7c4931cc91f3603b8e728f8b0aec73f47bd80b2390a3ddc4991c751ee607e8e608f6f01c472d47b581e237323d6c1b31d2d129603084a48f4b06cc73a47a3836639a23d0c4911cf10226038808880cb014c032406780a6019a035c05300d505960398164847f015c11f426780ea099a0b3c07302cd05a6039816888130164204408580e2021221cc0770871101e02c8406881b0164206440b80b2102a122c0570489090602b82408487015c121413780aa04da099c055026504d602a813482630154098443780ee10da21dc0770875021e038808684d301d4134443d80ee10f23cecdab1b511e3e3e287b48f071f143c747018f8a1c023bec7c50f051d1e3e887468e1f1f4438746998f7a1a62364c7bd0d911ae63e686b88d271f34349473f8f9a1e72396c7cd0e7d)) (q (ReplayFast.packedGroup 6 0x86477d4fcd858609427e5c33d049d3f26100824e9f8f15642f1857c8d8f1b1c2ec4fc58c563c6c33d4fc3861e0dd274fc2851d3d3f0625782cd0ba61882359ce8f0d65222e0fd888a9dfb3bf41be838112f93efe1be838112fd3ef61f68f1e9f7719cc2ab85a49f7303b41804fb786f20a4c6f14fb5980a0fb45f14fb3906218a27d8c93d128e0fb449f4faf852615dc7d6c203045d3eae2b180309f53166c1284fa78bca159422385d69f4b0bec2f683009f4709cc1514fa18ca619641068f9f85860932438c6630a9621c433a4d8d8b1236327cec5290359388e0d88e229f37066c04b4f9989b6139a7aec66f1eb93e5e27e853e9f2b39543858f3e81ab0cb4782408581aa02127c9c4e50cbd3e4631b867e8ec719fc31b82fe8e93199427c87630e913e3e03a81fb0d2d059e01f81669f1b185c2d74f8b86621e8a7c4c6a30cf53e1e35184e69f0b07ec6d4469d856a1a72763c2571d8d3e0e06280b506010d6e338835a83ff17b433f41fd83fe07f434d4f818cea1a6c3df4f7f8e721cdc2ce8e2f001204ca7bec7710c0d3dae2ab857c98ff3dac63f4e818e821bd22d6c2bb1d0116a62d686530b513dee36781309ef311242eb4f778be6024c2454f678cde3d9a7bac0c7004a3dd221bc3cf086d3cd60dc8f349eeb17ac2f084549ee73c3c0334e8f802600147474f7183b60572398c03b00ce0fd439886a89edf152c2b64ed79cd61a9c11e86b89a770f2476b4c7b80c2017c02d8c7b1a76096c6a6486190c208e44824f6d90be23ec11c88189ed709546474f698a4e05cc0d34f6780c2017c30785ac9a5334a46384f6585260bea7b1c5270cfd0d6e02f805d07460c541ad4f6180be016c63c8d4b04b634e269fc25904ae34fa742c5f104523a141924f5f80be017418683569ebb018402f8f5b8aae16aa78bc06100b6324c12c8d749d2f017c02e839b06a138ee3568739080e37b60038066872306d41c84d97855e36a2359c0690481063632c865d0425059e06b81bd031a13fc74b86b302cd363615e82409adf38ec3a74d618b423cf2694cd2f04b234a26acc2c904120a546f685e105fd35561ea845282cf03f40c681669a9319c4345491b841a092a48ac4ff02d124460dc80ff026d24261f1865e9123145c6e2488b856a091243dc05f049a00a406748718f821e042b6486d8c1e21ae337868890d315342b6486386be380242ac67107361a32428c1cb1e2d20a62ab8f5a8e971d2c3c348258bee15442e148218be6024c152481f87f20ffc01841a980323d2c0d48f490b7120766a48d590b7e35820d4c0bf0052092c00c8f4b06c206a44368825051624520d4c0191e960d8403f807900fa20a40d4881f1d4e179c2ee881d054a0a9c2ed854905aa08542fa8629106215ba40fc81f018202fc41086210bee36620d4c86900323d2c1b080c1017e01fc03e81a91ade365c33a87c10f02214431089110b7e3662428c07f00f201f475385e70bba24241538549042a15ba0d4c0bf0052092c00c8f4b06c2030414581a910a218820d4c0bf0052092c14581a91b3121460d4807f00f201f475385e710c60a9415382d5042a18a477d88318efa1ea20d4c07f00fa17d42fb81a910d520a605f802904960d8448d887110520a2e11c8d5e8353179c2ed4019835200641b08891106202fc059807900fa202c17f82dd19b20a346b542899b1a019200cc361035220c400c807900fa35bc1468ce080330d840d48855017e00a4125880b003208e42da888a803320c403f8079003201f40148d4919aa3564144828b1a9634e431b863b045e15dc2428d5b1aaa117443d41a983520dfc4284f5b8b6615ea38dc66f0e353d6631086889eaf00a41254eb58bc23ad266ec3ed0ad9211e1f687b110871d74273483d8bd219fa243c529090d20e61f684e683530dfc0d4482d8f8219ea3f0c55f0c2e177a0d4c361105a20f43f08667108e06a426d8f570a4e210a0d4c07f00f201ec33a87c10f921d5c3bd81a909d2139c0ed81150a8e06ac294883908c6117466e47e187021f827abc07f00f6135c26d8521108506a603c807b0352069429381151e9e210a7a4c07900fa17c47a44f4b80f201f417a8f4a9eab19f415248698cce198c4344c8184ae09546404f538cce392a7a8c4330a013d3e26d84e88b23164432f4f4d8bce19fa7a5c5ed05493d2611482a69d6b01fc03e8eb49e8f196c194413f827e0f027a2c54d0add339e3e1867a8d6f199c19b86750d4b1a943e54089806a019c35b80888323065c0c88ce69e870b24104824c9c3b38740984f4185863cf2107c20f0422197a79fc075055a1b0279ec20104993cee24b83cf081a3a2421e4f3981ea135224dc49b079e16242064f378b12102a79ac0ff1c653cce03b84990d71070e15d81c31c5d087612b81f704393cc60e8837102f53cbe0788f2d8396033a795c0f1039a033a794c2c105263c9e10182789e4b153433b4f238ae63c866db86749e3f15342b8445f88be117465f4f1d8c523c6e35087c69dab3b5420346c78bbe1794229464b82321b1c033433b81e6039466243338666192c19d470d8e521c320b2c1b901fe059278cc2c505f53c5e03e82cb019d3c562f285d89e27149c0d54f1181f603fc657447d88fa02642f684d49e1f1a5c3544e3380aa38ca786c04d00613c2e2b086730cbd3c2615681f9050a) (q (ReplayFast.packedGroup 6 0x2e8222bc3c308ae2a043b5c38316ed115e219876b0786279c187907b20be0bf453d884514de278c82b82e308ae219c55744578cde16cc32f8d8707c2115a53dc30f20f6417c8388383114a415c18784330cf6219c3e08bad0eae1d9c33785b31f3241a432f8d8707ce057c81e49e795660e0c5d843c3861e279c0ccc2f9073205ac7778a4f04f600bc101832903320f0c17f80bb1de218843379046949f03341668ef08c8f136c32349e78ed6293c4f38a7a94ff2a3c1c18b8c93cf29fc53a8a83097a339c4f34a7f87062df483f8a1494f72aec1c18bc0949f1dac5278a7b15c629fc1c18b7495c712f45718a6d19ce2782571c38320fe283a53dca4f0ed62b8c61c8a7b07062dc261cc4bd187229a44ee8ce785c63f1261cc38320fe282a571c76b15c630e418784db0cf61f043ab87671f3213a41f3811520ca057c53ece5914f930e618781250652378c0af906919ce1da2571c76b15c60e0c61c8fd715a530e618784db0cce36bc77387c10ed21d5c7cc84e907ce0454832815f184b39645b94ae388661dac52784bd1b2a0e0c83f8a0c949f293c5d383831551293e6d68a4f150a0e0c5bf4a4f8ed62b8c18781251fae0ca46128a4e95c71dac1878383024a3f5c1948ae3184b378c333815f1dce1da4834476b9cfe422417c839902be3bbc61e8c3b184a2f64831826308661dac3cc8db9104a17d48418c38a11339fc842cab507062eca73fc30f1c8e39fa778c53f0d1d39fe73f8aab07062ea273fcef1210a0be40af8c4f17ce12f473f8c20a10f1ebc2a15085957a0e0c5e14ef1861e391c77850838cde1a2a778cef115263bc480ec38317213bc680e830f210629e454384bd024a0ca44f58de305c63bc2841d01d21060e0c5c05083861e12f41c18125065228646f182dd1de3057c8348ef10ed53c6e78d862a9c970454725508185be0b745074e4786c2391a80ecbc507062afa72fc30f20be41ec82b85e9203a243c2be816f1cbd41fe25e82dd1f8941f670c8734a0f704a41168328a0f32e4c1c18a948f5f1dec3d75077903e15ea83ac2df0c5141ce1ff857e9ddb0564776507185be0b7450842f987320be2837c4ad08a9243e2f4890ea03b16dc2f49067203a0c6c18e881e8e5f184c265863c87eb1a4c39783f48c8f10cc6da87690ed63b9c3cc8646a0d714b44365065a0ca378c81b8581003a19f4835506d89b6140a831cbd920c630946da8c3aa0d7069c0d580e5013141a626d8db4a0cf41946f1857ca0af15742ad90569f0f3e1c33d4adf8cce198c56f50658cb6157481b5063984a136c5fe5047805613948235061a0a60dca82fc07b005240da73fce590a5e39fa82ec05b00c202d406384d5085d416e0e581a686ef0dd41bb807d20a5416603d807d06ed415e829803102de40da82acaab1cb22a7a829c31b063a00c21efc07b07bd414633a904f8cce199456b42f986ee0dd403e865705f1413606680bb05fd40261cc83c08913402424442f987320be41bb82cd0d152be6332866715f1412e066853ea0930e6434650478636157432f4d958a5e39fc6d24d8f9b2a363c2308cdea03b15ec80e8582905317bc414504582be141a821c31507460dd2820c31507460dca81fc4bd0106119a81ec6590cba0f846f184570bde160281dc6732073158c32f503786f20dd4165827aa06b29bc5368da514d540ce2f485570b6215ea544c4dd15113b962f68ee4a06317d416a8640a05f0c541bd4f219e4221a2816c8691087210c3c34c1189b230426f8c3ed1be140ae0af826306f140a61f68d18a04f086433b5025998213dc663502389ee32b280bd0170f0d40863c587bea03f152c33186768edf10142c544018b0615f4200876ea03b196c6f145198a32197a809c4b90bea19027eac5271fa924261f089089f7716c480985a90c863eec703501b89ae13a280cc047012d405e3ae84eca02b16d42d450138aae16c42be501189c605e428e500f89461152806c3ed10e1402e26d84d91819402622c84a309151e6e3cd8544a00f173433d500587fa3dda267c4cf019d400e25c8f76a003079c0674ffd87463ff22e6c5290f821f243ab877b0b993ffe25c86269f0315443318f809ffb19c43484ffb8cde155c2d74ff98eba1e1a7fbc66f0b5d219e3318867104920a61fe88289feb0d54084c1cf021205f27f9c2150b013fc607a83009be3136c7708df109cd1dd63b287749fdf008c06282809bcf151c6f3867a9fdb19e477c4feb897219027f4c3fd0b013f9e200822b0b013f9626685b707fa10ba7f1c1c7019d38de02a8e369fc31e5c2b74fdf85820c027eec6651dcd3f6e10482c905013f6620f85af0b713e8e0ef8bc49f1f071c0f9470983761c2271dc0dd1c750bae07182ea8387015c0e14ecf83a63b3a6efc1c11bbd0e5615b83948d2b037434a4f378bce3e8a48ac0571f1d11f60de891481d303a423e421d80720872797c49f1e6d387e1628f2e81af17ac70f408781ae021a132c2b704c91f3e07087ce8f9b125c3e647bd85721ef23ddc0590f751ede01a87b69f97082c7e54faf809a3eba7d4c2c31f513dde2948f768f5b01543d648898bc622227d0c5951f413f5e09288628a2b074c28a4dbb859236ea359c5890d653f560b9851d0cba0de27e9c4bd0a851a8e3518db29fa308041254353862a0d4a323c6470b9135261cd8d489f9f) (ReplayFast.packedGroup 6 0xb8c78e41e78b46079a175c2b305d50e562538ece837706ec1ca4ad781262b5a557c527155d3b662f98fe6844717c41114ed780ae3b5a6d5c2bf1b5538c602a8e309dab06d476c448580aa3dfa241c4850cfa120a71dc03b00cd1e9671d859d0f4a00440018ed49bff010c6ff46a38d4613a278dc66f0c3e1a2a722cf1b0ce927c667389f081e703cc72245058c2614127c4c2c71e553e1e1cf839d019d3d4e0ef854485db0aa415382ed0501376e6ed82fe9e6b195432b81128abb1b7435442238aba088c2be4f0b838e060a779c03102de0dda774c2a705520bbc1404ee7861a3c2a1eac07f07a939fe0ec83749caf05bc09181aa9c9702d406282fa9b7303346dc4ddb85820b1c2ec46f981921be26dcc0bb05f536de18783269a2b07440c143d587aa00c267ecd150a8233f26dac5bf04cd34fe1f084529a7313dc79a4c73888a1202608c52709c605c4608906f0a4130462938abd0a3a11540b88dda8e631cc46088bf6862f19cc18b865e834f069c6398d3f1a7135e62be865b0ab615741948ca1824600c25a7c311062600c218bc3171941069e0d38b4e99430c640184c9f9a9a13dc67f4c879afa327c12c8d6298cb322427b8c5e981f319427b8ca097e3342427b8d8283cf0b4412641a784b6095463c416d82da079c0d34beb993635e412c8d5e974b06b40d581e703052e8611482a8890f024c2434b93824a0caa5a7cd4b1a7e321a57cc4d9169d041e25e8d88820b0414083865e95b307ac8004ad78a523b4255ec5270a352ae616383009547098c5514aaf82e61482556ce7f1b692a8e21885c8952f15342e14a8d89b613646074a8989b613645c94a4b9b723e620b5c3a702d60dd2420c4db15111cc626d84dd17e1191e17883c48ac315847d54435a07600c217cc6670a9a409a0ccc1990c8e2ae421a8bf903320c3c39882f9073205cc0b58eef184621041018ddd06520d7408a8f5316111cc60cc8aad07062eaa21acab90c8e066421a82f902e605ac3988399061e3bbc4208203065204547c484e91df2136c60647318332191c21a82f902e62fcc0b5815f07322ae47778841040637741ae8af30cce3ba45f644359572191c0cc8a8d086a06647eb8a4b1b5e1f043ab87670e622a8c55e8a968e630c3c0b98de3155e2a5a21acab90332191c5468199086a0e0c5db4435870606647eb830f15ba199c56b8ba309b63b9c3b48ad91bc6057c834850716f210d47548bb915ba199c26d8ee715b208543d486750f821f1c3ab870309ce284c16e862b04c212fc3984ad9861e392c1944ad7861e05cc6f18b97065204547f64a8d951a0e0c5c44ab98c8e0c3c723819915720e0c5dd4abd861e3be472c811502be378c1944aaf955e0ca2558c60f10da18fc755863c954f1d948364a1f943e19ea54dc2ad1f292a2e18784568c8f191c1878e46943f36dc7a24647943e191c1878a8b15363f5c0928af90652085433a87c107061e047a28ab095372ebc5ca866509b219d43e08a938f021d5c7a28ba109d12a2e3239084943f191c5fe8beb0cca2fec2a68a8b204e287a323c647061e2a4c7eb8125065208546f1815f157a2b5c5d2830f0652378c0af82151b5e1f043c08383154e0f0c54d4aa79e8a2a9a56bcad915ad2af672b8abd0706415255ec7690efa0e0c7a28abc9caf2ea45cf8a7f17852e965d283c3070629125d2c383148d2b6633390511cae1f0408a8781065208545d24ad795b20f0c56b4ba5974a0f0c7a28b9a974b3d145d24e578cea1f043ab8ef909d2136c83c4a938c8e0c3c7eb8125065208546f1815f15263bcc333871f0f021d9c33b8f450c9a2fd472b8bee9de72b541c18a42952740745494e7f94fa3c7a72fcff91f7936e67fc8f1e9b5b3bcc2324d9585c63ecc7a24c39a056141a418c0911f390a3e10c8f4510620a3a612c54b0f652e8608a8e4e95c70b8c3144abb842a0c92147c54d0c520a1c1478fe115412abe08a8ef8954315342e24a9b9e8a2a6a547c8310c552a0e2a8866b0bee2a0611c858c899f12b429f44c7898e133a53fc54d0ade396453ec7650efd29ee1ee841694930fb47cc8ff90ae5279e1f6902c909700bc823476b85a2246a0ccc1990c8f05cc1878de308af049419441999c2606621e1c6651dd106660cc883d061e0f0c0b5819d0652089442084571506066418783c302d620f40ce8329044a210422b8a7b03320c3c1e1816b107a067419482251082115c4f3830f0786057c3b58a81156a41a43b487c30c8e36bc131904114911dae3b590690ed21f0c1c18bb30c8e36bc131904115b521061cc8eef149e09ea22bc45714fe115c4208aa707062e92420c4571082136c0cc8abd0b6e0c3c82f907b10962a3a420c19908ae0e0c2db88b51cbd115e0cc8457108216dc41d8e5e90830e0c2db88991cbd115e22b8a7d03320e0c2db88411cbe066253ec19908ae16dc4518e5e88af0c3c0cc83c302be115c5508383150e19ec3e0876714f92a8618781990786057c5c0867b0f821d9c6124a8fa0ae06642f4857b07ce3e1a415c2db1b45115e18781990786057c22b8199061e0f0c0af90690ed21f0c2db8e5f109e0d6c6d7882a88af41a43b487c3070616dc72f835b10ae36bc45d43c38bd216dc8334199861e06641e1845715072ac41c18bae88af0f0c22b8a7b95160e0c5c344578786115c4f3caa10706)))) (q (q (ReplayFast.packedGroup 6 0x17c41148f6a9cff12d47c44d41896a12b476d4d3d83a639fa63fc66f0c2e169a3edc2390fb531d669e8c7f18e934f669e825904ae350269ecd3d04b6354267dc1b9036206f467d4c6380a6015402c8c628e2736f412d87129edb19942978de89dc7011c7714f5189ba3d4228cc51906f13d762f785828d67127c3594f57859a0a02476c66b047223b2778cf57019d335e12c8cd69b7b00e46de4ebb8072019a749c251049a0d0c1064e738b561dac2d24e41841e09e26aac4ad1aa938360d986349bc3083c6f747138e260b926accd590cfd36f612d80649b27074c0bd44ab84120b2412543db89560f6c20b4d859b7a0c341ae8049064d360e00680131b5135fe25084950a8523fe2f188fe9aa7015402b8338802b0ce46a98055002935a616a862a9acf14bc2a24d63891e130a3f9cb4f00620484193413f86be19c418687f3073604fc1aa4d53866a0ce40df81329a9312b42294d2d88ba189a3f9c35d1c011e661ae8ec48f0b15343c287990fe615ba685c5891b25320613a826b033131ee0718e9298d7014c7154ae3841a093a53dcdb71bdd24567e5841714f600bc1a1824e8da703bc02d81d90da509f624b83cf080d084613e82790422175a481c1c11ce524066968d2b09ee33da47fc5590bb123ee306863e91f318342ec48e38abe0daa468c301034d229632b865502e6342c3fe488381f6137c27d423d847a163242fc1611cb1211608080fb09d1206606e85468fb70c1c19a463581b2078c72080668b8b3dd4030805b085e11bc82e4587860a1a6a041c8191206161c47d8663108a229433a87c70f7e1c0c38b808305aa238c42f8f6d1b4623b410a88830b1f0c3c1adcf9d1bb9020e041835b108a3e5210dc4f70f49020e468821b010617142c388fb0cc6211433a87bf0e2e22942f6885f1eda23b4441858f07121a2c34786410cae18d41ca83748b1f161c47d8663108a229433a87bf0e2e217c7b687c70f22086c04185b711f2152c2c787c10e061e043ed8051066a0c2c18488ff042a240247fc57104be09741e4803b05c23dca476c30707160cd2468c21b010616dc47c85c50b0e23ec33186750f8217d42f688c10c1a23fa422c21b010621142fa85c505ea17b42c388fb0b6e23e4331860d11fe1c7c460c7810f2a3bec3f9c7f3154121162e2821b1dca133410d80830b6e23e4460858711f621c41f688d08fe7085413182a28b8b161c47d821b010616dc47c854b0cc6409c42240838b0e23ec331871f0b0e23ec10d80b5002e1e5448a80830bda0bd435b80d70bea183446088ff0aa217142e1826308660a8c15288ed053e149c04b4083922a086c3c0858711f6031c05a806100be016c0128017108a3f3c47c85e91fca230404c8e971eda335c04187f30cfe149c47684531ace10cc47f860d1111245645289150706211248ac58711f6198c33a87c70f22229410d89150bea183447f85510b1a238c7b64915843617b42c388fb0cc619d43df87170f8e1c0c452863f0c7a0b54471885f1eda368c10a867f12020e241c5868b1106195c1ba83950d1d240619a8385060a115c3f948e386b60df444146b78bda0bd431f458784360cbe2da8f66846f19cc7af421b9206086c42f832f1201086e4808237043617d402f805d061a19cc481835706ba3b3c452432f865e23e410d85f50cce19d43e386a10c520b8c45283610b0d17f616a821504aa31ea2c3c901043617d433a87c70d4218a416a87c10f0208dc02f805b034e08547a2861711fd0cbe11b85b31eba08de481890111f6086c2fa86630cea1f1c350823715c6229211bc90111f6198c10d86750f7e1c5c3e386a10f2217d474b885f1eda1634327833507120d841df82d50c51086e48182371202031c061805f043623ec33186750f821f1c3df87910e2e352442f8f6d0bfa17dc47f832f066a0c141838883073237847788d630d1e145c44485b8865f24042fb88ff046e352442f80c701860e243458ef10d1e194c471832f0bce19fc279c50b0bad0cbe48080c5016a018402f805d05fe211416e8d4d19fe161c279832f0f6517f66a48f6d10be23ec06380c300be35a42c685b90c9e154419a88ff071222242f18ef10d1e142c33f436b8bce0daa10dc90100be01842d485b311f208dc3ed805b00a23fdc3378d490a92196c2af885f0d1623fc3338389073219d433b8f2111063fbc3e087c70f7e085410d83070d421c5c19283350f661adc1dc83b704aa08d412b8c81079a04046358fc50c5224540d980e11d7508de02f8061046e3fec47c890112063eac7bf885e846f240445280b5018a0c043ed88fb0bfa240c33186750f8e1a8411b45fd920623ec48080b5018a0c0402f88a505c6354c2fb88ff1202229447d86630cea1f1c3508703016a031418082e31b061f6c7d988f90ab2178c11b825d084e3fca11bc2e31b06018402e805b00a208dc7de8d75191234146c2842902b2109c2fe8d811a5635fc06e81b3007638327dec5890c51360e030805f1b16360c2c48d509f67018402d856b10e216e467383e7097210ba7d5c901114a0b8c05a80c5060215ac02f832d1f5623fc7d98f6d0b7235427d9c06100be157c7fb4fab8cce2294767806100be016c79285f7042a23ec0d38ff70cb63e760aa83289eff3dfc1ad8d491f2b220c1be88a49eff17d476788a51d2f0d7474b4ecf8cf6) (q (ReplayFast.packedGroup 6 0x33126d5cdab1971102e27b840a837706ec65b5055865a3aee0649055049512166648c5101b232f40d780c900a612141968fd1095609446598cb70b42166c6608ccb093e245683286ab1d7512166648c5101b232f406586731966096c65c8cbb0dd2332c2428cc10b422452374c0cb016e0324318859b1d6618847a186e8890b06bc15f849f090a13dc66381d3195e3c447d9c0731c6112162428e3700ea36f60068cb7081a16147a146739992314406c8cbd019208047e88d611e7a3304339859b19960afc24f80ff195e074c3484d939b7a32ca35ec4ab00ea32da2b1c29305fd03fe07f8073035e032435e43a1865a092a095ce0707423ca2014c209196e01d41008cb3195a42a416784f7198e07640fa85852156332c24f80290ac6330c0958cc5067603d46588cb904b61f4a2b1c0bb0412082c2b1802f1b26144c3638fb2805332cc65684f7198e07d40148023019e129c2568cc5198631ec095c3cf00b200e473d86950e6a04ac34b50aba11200bc20b9093198142a61048cb7040232cc017802900460ae466580ed1bae331c27b8cc10b46105e259841681db0ae466582ad1972422407650a783aa04f2852c2b1057e32e466580f509523a0a851c4ab196d428609881b302b232c284fc4ad198d42761618f4104a2418c659509b801204c2122c585059232dc02a90650e6e33242d0840b1981003e0df8055066239e47178e3d0dee003c1224e798012002c73c5099859e355465a4911848a1b54488509787621ae437386c10e4e0cb41a083911d4a32b41b18caf1c62118c07c9066a12b06cc0da8cad06970d2c65e509389ee42363438cc681db03d4662908f01a203b462880f5198a03c4658908d196a02e484a8cc12126093284ac0f1196203b462881b300ea014c07a8cc501a21e9427b8ebb198e1a9c35586b920ca0ae46b78cbca12700bc848c0bb082d423e247849119860f6c660508d80ea06cc15a82570fa616b42498495197a35bc6634dcd855a0a143898dcd1ca9422e27b9056898b07040db8cad1962050c2628c50a113166c6644dc989263722842ccbb1c5232ca841c05b01da033a83cc62305f941be1b19067830a05ea832c075056e38ba745c2af056a32e47458cb6a0c7095c65d834119693c361ec8f0ca0c3017c6de8065196600cc100803b00620f6465f505d837e32ec1a08cac9e6718946b74149829232b2262c0591972038c12d803900ca1a9c71284c5196a0abc0fb86d3047e332c19684b5095e331c6618f33038206f46568f07195d131665c80e304b600e403286b10ea61abc38a86a70e6613142c2900f199612d42578cc7198609f427b81471959403e65c825b01c60acc3128f4305ce3ea61428cb6898b12340718e7b198612bc66586250027004c26240eb81d60cec628825b00721e7a123c2470416082410082a1054e0dcc7d480f107763e927d4c20904020a9c2f385f30cfa082c1bc82a1196e091c1248585005e00ac014805f035a05f427e8fa9198a03d4738900f1de2331c66184a9027a332c65685bf09ee3cea7d4c209005632c41418cb704920d8c0fa849101c23ea466582b920b93ea61048201054209247d48cc8a0bf0edc65d505d80b201d472a869f0d7606cc82bc13d19594156100820b0651181624e8605198d41466e58cba9e7f0ef465d479f81ba019239fc15718a11c366aa8cb50402038c39f874d0f3e1cdc3b8849f00b2131400985851e863cf465b82cf1e7e32f40df8cad049e11a61a08cba8027127c3d08e7b0816004c661853308d2331a133c2b904ce1c343015047867e32ea7c2c0751f0940f6196902b996e3c14657442b88563322734c259199231446aa842b198935563698c7b98a21d160ad8cba8da7038c15e82590d65181624b84911986331403f86d285130004005828888d31244302879f0e7e1cdc3a6840918f60f2422d8469197d181615986250922181a234cd550a2e32bc0dc83d19f6a32b2009c00d05661894071849100b21b0c734872900261812143cf43196d004e1e783c907a2004c00680e30922016423487450f26172414382e906fa2a6a7dac14b197535be3438cca8b2f16241e4849f081916462cb859099e3022c0d6446381b2078a230c46319e21184662446388c611746614d6381ba35bc6ab41e78966079c2d1802f082d35767da8c429ab701d481540d3809a100a044c0d30111355e22e8d62827304e40894d479e863d04153417782ee3f0a680c011080d33be6a38d5f04ae326a63ccd5b1a4635746808d5718f2124c10d4cd786f207441b94c5599b6335c62a4ceb83a614340bf4c5b99de316c12c8ceaa077043c0bd4f1388e2142c6aa407980f201ec7895039897a151a815c2b71c61169632b865b0b493a3605f80bd00320ea272dc07d00f6396a3ddc7bb1d1a11f2200c5ef0801409e32b8324a03b17bc2bd4d938cde40e2372c02d09c21b946c9851a86ef0ddc137906086ef00c40bc8376a00301f403f8ea69e6f09cc79b82a701ce025a7fdcddd1b6e01247f04ff387da21a27f7cf4b00313fb628b8dd286cb0d942814e179c2e15b27f3c0dd1c753f861398277045d2a063358a809a5b17dc69688249f8b0b543c24fbd859e3824125820b06493ece1f0851308b13eae10a8ddc9f2b346438f420d8cbe16bc10682cf068a092a7c4c04501353dfe18883249eeb) (ReplayFast.packedGroup 6 0x11641a48cc28dab1a9c0354681858a0b2c65c8cb7025609647c245d1866207322e7cfb5195a008401380b71d5603d465e8e83066232d22c8c03b01fe358c2618cc308b622422aec065000a08fa29ac6d5111512ce161802b074111f6196824e887b1b84393870b0dbe1bdc0fd833104ca08fc16d8ea4885735542158cc48877001471542f38d66314210dc4ad198506ee65d8ed3199102f62e786810cbd02a60108027016e034407f80cf09523312053c5951991028605082ab0056092c05080a719960afc05e40a781420aac0158e9e8143028415580f9005a006c0108027005602dc65a82bd05760abc15a8ccb197a32e465b80a721063144054836320a60dc465781bb04f63edc2848cb30d0e1884663821b09c611646618e6b0aba11f210dc591199106ee65a82bb197a0af4665908d196a0ad465b82bd1996174c66185bb057632f40548371195e0d8c01086e9198a02bc07c84ff08fa1b8c3a1843d08760f3c22f810d88323302054ccb5055e32e405b80270556029c8418c51057632f40108e1f1962033c3748cc5056a32dc15e8ccb015e0284016802b050237bc17983a906321a1c2e88617198e043420b8cad04363302053ccb5057a332c2578cc3096633041e784b5198e00843748cc5056a32dc1578cb9057632f405780ab0152029c15580f90056186413d828105260d8c1b88cb3195e07dc27f847d0dbe1b8c34c8773007214d4628854103751ba615e8ccb016e12a474545d18d06174432f46cf8d12194c2eb46738b7e32da2d1c5b91991130615e84f70b1224421c9c2c70a0a033c18084b510a9018e65881b3065a03440598cb905a202dc03180f719760cfc65e90a507620e4c66487230b361aac79e8d92850f06cc07c80031e22419c72e41e7837e1aac02a80ff20ca32dc35380090d720aec65a90891e8500460df805501fe11a424286a70d561ccc36781310012004420e8ccb03ce330424887a120ca1614143448581fe019a234c1bf00aa03fc0008007000600e40988cb30db238d47a0873d0b0a1e8466085a31996107624a82bf1c5d102e02b8cb700ea1a9c35c8cbb072f32f40df814b19590dee8288cb0816302c40a3c1c1036e32b40a38cb0816303fc24f8059057201d405886b90d861674353873d072e0dec2c48cb51e823f34659832d0072019484e8cad09ee3404481437b80ea0ae424f805901fe1b0c39e86b90d4e0dea1cbc05901fe1b0c39e86b90d4e16141bdcded0f410bb616182ff0602124425681d5198639ec39d877105da32dc15c83498b7e1822176c2c3050612b46618e7b0e6a1a7c1a4873d0d6203fc14984ab04120a546598d4105da00e41cb8065197a418c15f8cad037e1a521a4cf43049a32dc0fa81d7857236d20eac58503aa32d416182ff1a8e17c42dc41d58b0a124407f8059016e162466584b5058e188434385bb197a073c74380cf196e01ec0fd8709195d073e15d805d195a06fc1988f8307560e4c39187251c6a426c05841cd8d0e32f20e4ce151115071e2108cc081ff037407080fe8377055c65840b7816e06be66081498842332205bc1e9198a02dc65a8057035e12440e38cad03aa073c0eb81c9197a32bc6638cb1057601cc2a080e11c5e02c435c87370e4a1d340a48c511b92130431181cd19960d242c28cc9084e32fc01d846118d63f0411c81ba869310241e48cc90493109c65f41cd83d233140a48c51016e32d402b81c7195a072465880e10922073c6578073035e075465e82bb1c5e1aac39b85890397019c0038408829305240e3c1e9198a124405b8cb5035e071c65880e1039613dc66381d903a632f46578f1105760cc47d941cb83d233140e38cb1092203843d28c7a838f07a46628491016e32d40ab81c7039a072c6288caf198e32f406e84f70f89082e20f8cc083d310a4664413b883a330209ac20f050104ce2af85d30b4d04ae06f80db01ff1cfc65840b7816e11a475d40b78e8a02da05ed047197902de6568c51025632c40e58cbd039a331c0e38caf019202dc126824b216216141968ccb1c4e128415f86d701fe1c9c3b880db1b5502de65881cb197a071c65780b70196032406180bd0416082465b837b06d22b640f48923070a27ca095cc51016e03640958ccb216208041048cb3196e00e403286a70d5e1b3c38a81330dd232f2099c1af03a242ac78881328257314406c81af215a415409a8001000600e47188cb305660ae43398cb9025632da09ac0b720aa03640d7813500ca002470e413580a602dc0d780d920aa0d647158caf057e074465e40b78e8a06bc0648c51199202dc79e8f4304a232cc8578cb7065a096c8318ccb00ea0ae465c8cad197642cc19f8e6d090a3314658908f01ba071c7888e30816f33246288053035e02dc06485850b3616842cf8ccb1982127c09a8cad03aa073c0e48cbd195e32c415f807301b234ec35d86c1197e1a7c3b886070c4604ec12584ab03ea32dc132828305ba0bfc65c413b818602f41249063069204ec7868cb2826b33242cd8ccb0b42330424f8ead026a331c0ec81cd08153ab662880b70192092c25582011966096c65c8ead2167314465d825b19720ef41db840b890a32c209accc109ee16140d7832d026a1b6439e840aa163032474fd08904991ba674f86e8a15f32cc12d86e999921ba465c50ad893e125466090a9883a))) (q (ReplayFast.packedGroup 6 0x35ba134cfb5195a029c65a80a101f20cc41348317199610ac71843179f6a32b405080f91c6201c60a48cc1014e32d42c485f5001a331c0778caf005a01d403b8071196e330c256851708b217547fb4269814e32d40068cc701de32bc0a48cc1005a0334134807500ee32dc66182cd0a2e116466585d50b123fdc03842699f6a1b7c65640a7801a331c05382c9196e0b44665807501420b0c65c812b1f6a32b402a82cf197a06fc361874304a6033405b853e84a703bc6578149198213f428b87cd198506ee0df81cc814f03bc6578111005a006c01080270056092c12680a7062d02a62568fec813b008401380b701a203fc06784a719890036015809d196a02a416783a1013a32d405482cf1f6a32b40e08149198213dc0778caf0222043c05080f90056240c36c873d037638f403a8077001a32dc661840d06e216147ed82530baa0d3432f41bb805609a2054c09d196a00ac65e80a9037604ac65c82c304d30c64122c585049906ee65e81bb0292330407c8fb5195a02a448186d90e7a38d404e8cb5038213dc0778caf021e0154050802b1c7a41940068cb7081a0b242c282530ce20d520ddc149198203e47da8cad0152240c36c873d1c6a027465a81c109ee015405081bb1c7a41946de41bb81de32bc088812b19720b0c7498585063102a604e8cb5096632e4095832d1f6a32b40e08149198213dc015824f048a092a04ec43b1972052466080a9199616241348fb5195a070427b80ef195e028405b81bb00ea027473c8cb7001e0cb465e8cbb076e0dc41d441bb887632e40a48cc10152332c2c481bb04d305246608fb5195a03e416082c5196e32f41988535120506ee7da8cad04d203fc18c8cc5066206ec65e40a9887632e47da8cad0382052466084f7014203e416380a91c6610ae0778caf005a00ac03a8077196e10ac661443b9f6a32b40e08149198213dc05080f9025610ec6288157196211f46658e33005601d403b8cb7198610f42e98f5688fb04ac7da8cad0382052466084f70142162473480f2887b03bc657814919823ed465680f906c60dc465e833112063a741c8443b82563ed465681c10292330427b80ef195e0284016802b04b203cc2c48ccb04d201d403b8cb719860b34215c4af0ba60a040bc845884d33ed465680a10382052466084f701f238ca079cedf1b061032077c0f301dd05a60ad8c5081e710ac66580f3196a3ed465681b900e6052466080a101f2008401380b7058e02a40b480cf01ea33142488d391c62174466341698856332c7da8cad037201cc0a48cc100aa028424684af096a1b0c6618cc70e7a05a2077c42b19963ed465681b900e605246608055014232e4095843b0d861cf407784af096a330c6638169879e13dc20340ef997204ac7da8cad03720284039805508761b0c3b986bb0d3e03cc65a80ef19760cc465e832d02d210ac6658687198e10f465b80f3196a07ec0a48cc11f6a32b427b842b199606e4050802d016e14e429b84fd09fe330c22c84530b76172c134836307520ee4658867f0a8211b4662443d829233047da8cad0856332c65c80ef01e632d41988cbd0d0e331c27b812b03720284039805508761b0c3b9802d0a7213f427f8cc30ba6116221dcfb5195a03cc65a80ef066232f42158ccb0292330424e908c81df32e40b480f3196a05246608fb5195a008401380b701de32f421d848d09221814067833b18a21e8c658443b997203bc65e812b0856332c7da8cad037201cc0a48cc1014203e48498e3c81df05a409580f3196a1b840a48cc11f6a32b40108027016e123424880cf198a03bc19d8c511f1632c20b4c12b0856332c0798cb51f6a32b40dc81491982028407c802d019a0b4c1668cbd196e0cc41b4843d0dc205a424b84fd1986186c22c442b81e632d47da8cad0372052466080a10b12127c21d847d197204ac215859518a20cc43408cbc88fb10ec0668149198203cc65a8fb5195a06e407c80b705820b1465b8cbd03f60da419884c10f7a331c37a86dd1f2e05a221dc149198203cc65a85891f6a32b407c8021004e02dc23e843b01a203fc0958319019e331465c8331094e128c65e8cbb198e330c1db8e430f7510ee0a48cc1093e03cc65a8fb5195a06e4039805501421b0470a8609197239a42158d8d08763142304cfb5195a03cc65a859519760cc465e81491982127c0dc80a100e60154361873d0d821dc435d86dd08fa162407c802d016e0edc1d483630c0e18240b486230b7613f47dc8c5106023fc405d8cc508b21b8e73d8cc28b2b05243718cc088fb0524660849f01e632d42c48fb5195a06e403980a101f20cb47188319829233047da8cad01f2008401380b701a203fc0678cc5094e128c6638ddf198503ce015831901e604ac7cf8cb881e70c64079802b08fa1b82079c14919823ed46568021004e00ac05b848d093e12742488ccb198e331416880f31ce2094c06780ef00c6314218cc02b06320b3c1a4d04704950c667da815f1e6a00ac664834901fe04ac6628cb91c9a0b0c3a28e6d06320d5462883bd01b232c21a4c585197a33242ca859b069205246608ccb0dc7127c370cfb5195a01cc0dc86df81f20284718434982923304665849f1f6a32b40dc807300aa028407c802d00560cb42598cb90256092c25586bb0d82033465b86dd0ee20da40b484fd0d8e) (q (ReplayFast.packedGroup 6 0xadc3608fcd1c9a1c2c123826501e507261338cc70b7e086a034c0c1198233243a28c5103d233140348eb3095e330c73d873d0d6207243cf4069891a33043a28c51018207a466280ff00d23a3c6658d8d196a073466184ad198e02c46ac8cb6839b123466080c10e8a31440f48cc501fe3a3c0348ccb1b1a32d46648431096e3e4417641c980723ac465941bb897211846b183cb0f3e17dc353872d087105a60b48cbc8183030465a8cc9037607240e3c631157106ee0608cb5199206ec3188ccb0b12071a0ddc0c1196a33240dd8eb30393332c2c481ae837733240e380c1196a07a466285851992075466385a3198a124407f828319921d14628856b037632cc2bb8293197e32dc1e4807520be32f40e187371976101c0a590228377095c0fb80390f3e087c37886ae818333240608429198903062c28cc91e8632dc05b80c119960b0c43d814919821d1462880b1198e075431b81bb1a8e36e20ddcf410f323f32060c2c310f603047e6805f072505a61dd8cb082af0a141734137856638ba07cd09f198503ce0bd8cae81df124471640bd998232d4157805901fe123400680b71aaa332c25784b51986331c03b83cf028e1b0435c8e2f1c2a1a9c39b8cc9080e422c196855d085a3142054c2d5199612bc66184b5198e0f3c03b81f500b203fc246800d016e08c41008209196632dc1568285098a1b047178a9b0e161cdc78484070812170484584f509de13dc35a8cad06ce0d2a053c0ff059e0b241688cbd196e332c0df80750839015665d80a719720b0c15b8075212a0364196805f016e0d040088cad198a015471b8d5b1e2201ec74a84a52049015607a80b7091a015474140a7856e098c03a909501b20cb402980b705aa029c12d8cbb199232cc84b82010152019c02f800d006600ec65f83d50836330c24b8cc081530ec435380a90e420d8c1c840a9801a02dc35386ad0e421bb4752846320ce32ba053d095065a32e4095800d016e411c65e83b10152029c65d834106860cf46569061050e3872054ccbd196e01ec657902f06d2202a053d095065a04ac0068363062a0e4439187270d5638e4830834f1959028e65d8011865a0d0419f8cad002232f2050c259055e04ac029858505121ae424a8cc90b32332a04fc5590b0102767988cae80e30b442cd887a80c70b0c1a440278bce0aa2007ccb118a2003c0138cb90c6607340308cc1092e330c05180af00be32d406280b5091a0cc47638cb305fe0a7433f846d09a9003e02a80b7001e0b1c738405580fe330c66484970415009e02f80271969003e6588c511972003c24680b7019e009c65a868700c632f41d88c51001e028c0578fd1199232cc2cd87131b4e3ea2013cf8b0399003e16882d3196a3e2c65e400d805a052466080ef195e043c088800d091a127c24e84971996331c6618517017a1162006c00d015232c2006c1491982003c665800d198e009c0ab8c511f6a32b4050805500e2027c04e842b037639da013c00f1996029c65a800d198e008401380a91962055c73f8c5104b232e2054c09f001e332c215800d198e02740388fb5195a028407c81b31c65003e0068cc7013e027403880ef195e05246608fb5195a028407c8021004e02dc0548cb91d2a33140078cb103661e946289083095a330c03b8e32801f03cc04f800d198e00840548cb900e23ed465680a7196a02740508149198216240078cbd004e055c79583bb01e231442568db906023cbc12b8cc30c461cec6598771052619cc30140f3813e003466381491982029c65a8589013a01c47da8cad014203cc0d98cb102ae0bca054c1491982029c65a8589001a331c04f809d00e23ed465680a10042009c73480f3036632c40ab8edd18a21b4c662409f80e2029c65a814919823ed465680a10152027c0b48ccb0b12003c65e82c5059632e465b8e6921321a7466286fd0e7a126c2cb8cc308d632fa04fc0cd00e2029c65a800d198e05246608fb5195a03e404f80ff0256331465c85cf058e0b0409b8ccb196e1b5c2c481c882d301c40538cb51f6a32b405080f905a60b3465e8cb7037e0cc474840a980e2029c65a800d198e03bc6578fb5195a028407c8517198601dc054816919960b4c65e81bf1cf905a605480ef195e00346638517198613f403880a7196a05246608fb5195a02842c4800f1e7632f42df82cb196d02a60668071001a331c7da8cad01f2027c07f812b198a32e42e782c7058204dc6658cb70da21d041294071814e32d40068cc70292330405b807101fe04ac04e8cc5197203342e782c7058214fc6658cb70b12222c740825280e305246608fb5195a029c65a800d198e03bc65780f90042009c03881b3037e04bc6588cbd02ae1a1c62880a91996330c2c483cf02d23b7466287a10e7216748508cba82d302e40668dd3073a05c47c74071814e32d40a48cc104d232f403882c505960b4c65c8cb7199601d40fd85891cd2365a038c169085601c466541699f6a32b40538cb5062e32ec1968269197a0524660800d198e03bc6578055014202dc36186bb0e521a7c18c8355046605a465c8687076e332c78283a9196e0d8c72a8607050641e20b4c25902d10d560538cb501de32bc7da8cad00aa02840158f851b5232dc0fb83711e063c146598f2905060eac3888cb8863316246b7431784d232f40068cc7062e) (ReplayFast.packedGroup 6 0x3405b8cc5067603d46588cb91c4e0ec476a8caf20de118a05ecfb5195a06fc3a28c5100a6001406886b90d4e02d4059800d0972028465c80f719760cf41a180a701d632ca053c2011e1902863a280a318a101a61968fb5195a32f40df800501a21d1462880530b5a3b1c12c8cb3199232e4009c0110d7238c4353800300cd00460028fb5195a03443a28c5100ea002465b81311f5e167465f86ad1c7500160348cc1017a00142588147198d00160348cc10e8a31440088013196a096405e8005195a06fc65e81b9195e01ec03081c1198e375c66580a7198a1894157812b017e1abc38a82eb07060b9a002c0a7198a02840348cc100c200440098cb5055e1d146288259001a02dc09e832d017e1a9c7128e0f047e090c65b80050b0a01f41ed8e61019e330c65f82cd0376332a05fc74518a200440098cb504b204ac03540bd814201a46608011002632d4157874518a2096409580bd197e00ec635828900ee16141ed8cc2817b01a408640ad80761e7a054c1b31961029e034813a814301a46608419197e42a43a28c51007602b40348cc10022004c65a8259091e1e7c66186a701420f6a034c0a9080a00440098cb5055e1d146288259025602dc36980bd0922332c0348cb700fa0b34067805d195a029c3eb8070814f06fc05f8cbc80d3004c65a874518a2004412c86d31996101405e8069197a0b4c05380bf195a3b0c03d8caf037a423205fc1c1211902c6286817c814f004c65a807509221d146288011055e0964095807180a601c2034c013196a01d4248874518a2004415782590256014c03480718d721b52034c1bf07a1004e03482d1199600440f48cc5059232dc03a82cf197a0aac095874518a203fc65980a7035e1254095874518a2332400985851f9203043a28c5100760922009ccc90c4a004c03840a78e8a3144008812b00d20aac1688ccb059232dc1678cbd01fe32cc10080bf00be00346648cbb0842330405380f90b3e02c2053ccbf0e8a31440088cbb025601a415582d119960b2465b82cf197a03fc65981e9198a0f240538fc906861a2a053c74518a2014c2c287a102961cdc0538cac81ff01d4029803904b60a140fc80650d4e1abc38387151e12395402a82e5071a17e435c40f980be1d14628800d04b632cc65d82011f920d0c05840f382b232ea060d05d18d502c618f8f0c80d301a4054c1e9198901a666480110e8a31440a48cc1092201a42c2859b19960acc312801300e2096c659870d0c0d01c6095874518a21e7c0198007007600e43d08cbf19661cec2bb82010e2a08bc14182e680271894248874518a204ac35386b10e661d4c00940698292330400882d50e8a314405b8f3d196600e412d879f0d5e1c54807824d015221ea02ac2ad02ad004665c8149199210a40088cc1018233243a28c51016e331407f849100aa330c73d87370e9e01a465b807d1d0e3a0c65a807101e6188c31884c31996117c15e81cd1f5e095c659407180ba32b43a28c5100e21a5415d81d480e306cc0df816880d333040608cc500d201c465a80b107a101c60348263198203043a28c51198a01546618e7b0e6a1d040088cc9016e017c7d082c31de201c474185df1e02332c03d82b90b7e1f34657869502c62232034c055198633046628011199202dc0348cb5058621ec2da830080d303043a28c511cf61cd434f8cc903f60ad434a81c71976332c1cb81d7058a398a02accc1198a12443a28c5101fe00446648053001a02dc03f8e83196a015403480f3196e0c040e38cbb058a332c65e839720ca1bdc3de832d0662415a079c0b71f063a1a034c011016e01fc7418cb51982124407f80c10e8a3144029806919960b1c067802300ba32b40588cb70ba60a041cc81cf197902c6248874518a203fc0298cbb076e32f41cb833120ca1bdc445406989221d1462880ff0182014c15e81cd04ae32cc65d83bd076e32c465e81b500d232dc20590650e6e072a034c2c10ac5015600880b700fe3a0c65a8cc519820304664874518a218c431b8ccb057a073412b8cb31976015417a82f1076e008c00b805d197a08bc65683311f760d744324055999218c46658cc50c6e19fc3a28c51057a073412b8cb300aa32dc0588cc7092203fc0608f131a7632fa02ac2c11ec9004666080c11992033402a867d002201a40e38e6d0602332c662862301e632d42da8d4681e70a0c246874518a20af40e6825719660a4c65b80b103f60722034c011091a03043a28c5100d232d479f8cb101b207a466280f9199612d425780f3198e330c39b80770386075682f8cbc81f31d1462882bd039a095c6598cbb05260edc65b839701621a5407c41cd8e8a314407f86b281e71d1462881e9095e1b8c662406980220bd433e80c1091a03346648d470b36332c0348cc506f61d1462880d91a76109465f406999921d1462882ed198e02c465b80a30955004606080cd19923acc17f8ccb0e8a314431d8cc501fe188c6dc848d00a603cc65a8069196632ec1de83b7196232f400881b50956245465b40f38e8a314424682bd19760ef41db8cb1197a06d434a8cc3095a331c3e78f7d0ea101a67a08e070b62361202accc1019a33240348763091a0334664874518a2014c00680b7050619fc31b8fa5052a0a7465b8cb300ea07e412b8cb51976372c1db8cb1035a32f406c81b500aa))))) (q (q (q (ReplayFast.packedGroup 6 0x1ea43c18a8082d310a407b416389b21a8a0abc4910f4905261fe8f5c828f0f041df8e7f0d1504ee09d893b06fa24e209dc38306fe259209bc387070a29ba098c38707022992095c17b0302074c28d4123859e3aba086c48b0a4a116424140ff86c20c9207cc5b70af903ce337868c81db128c22940eb8092011c0d540e7861a3b9c21a40d58e3a08a401c40c1820605f205fc4e309c2370a05ec5e51ef102de017827904fe0b347d340b388923ada057c02b003608ba056c5e704e60a9a055c4bd0c4d02a63c8870304722a04818825c814f08b447e40a598e21504654406b825201aa051c60d0d15028633a82e31ca502765a7832880ef3d1c2bf40758aae16cc839401d8abe007c00e85af049612ac06686c680e30d7c762406b844e23f2034cabf156a12f4543406583a6133a031c2f5077d01562198dad1ea1014e1898123122500e62f88580805305bc1bc82970349009e2f18277103e3ae2009c4d9107100462f382730bb9003e2248ec0801b17cc243400785a63cb2002c0e7008e02646df86f28007037c09b400180060cb40038cb51f6a32b40008005001a381c65980ed214500363a280f3001a0012001c74501e60014001800d83d203da001c007196a00047da8cad000a003c65e8003196e03b4659820100c5000e0078cbd000e32d40018fb5195a1d1462880f3000a034400680b70412002c6578359007232cc714829314f5003e00280f5198a001c65a80031f6a32b43a28c51000202bc05580d1057e11a466580650d4e079c7bd400b86e23cc478181830a4e33c2003ccbb00161d14628800501a2001c6598e6b0d521bbc00082bb197a0abc65c83b705fa0a0c10e400b80020af466582af197218c4664400780020aec65e82af19720edc15a8cb7057a332c00280b90526080c17e860d04f5000e000874518a2000c65a82af057a0aec15a82571972332c65e8cb7199232cc65d83b70c620a4c17e4003800202bc00280b30e8a314405b8003197a0ac48528cb9198a028c0504003800202bc0054001800206bc7da8cad000a1d14248849f093a331419d8ccb001e331a000c001000e32d4001800ba08e3ed4656800501a202e43a28c51049609447048cb304b632e466480f501e216846628cb1198200a43d240039f6a32b400180a9000601ac35787150d4e1ccc7da8cad0382331c0dc8caf0002001c65a8011002632e4002833b00160d141a681491982014c6598055196e08241b88f03004e3f6a02ac00501a23ccc02a4053800a0cec05c80b50166003410080a7197e0914077400b800a000c03586a70e0e3ed465681b9195e00040038cb50022004c65c80d101721d14628800d016e014c65b800b2109014e79881ef1e09002e0fc8dcc800700040038cb500223ed4656800501a21d1462880531c56000c01c8e3119660cb40054011801a02dc03a807700e632dc6618caf04120dc47818fdb0306179c288867e800f00047da8cad000a034405c874518a2003405b8007002232cc0fb80ad0d4e1ab43838e250dda08fc1968cbb00d232e46e68cb700e20eac1dc8cb10366118c3e9818500e60272038c74518a202dc0088cb303ee001406880b90002001c05686a71c4a08fc196870700d232e46e68cb704823ed465680711e0a3b5c0dc8cae8023001c0008fb5195a0014068874518a201a465c8011075602b435686af014a1bb438a8cb105ca06cc1c38462815b001c03540a5877232ea008c0691972001c0008fb5195a00143a28c5100e200440e081b3198e32c419d806b0d4e1ac47128753014a33043698d6e814b00147da8cad036632c419d81c1198e06e46578007000202ec05a80b30e8a314400680a5197e3ccc2c840a5809a0f4c01881f504821614730406b800a03443a2806b18a100460038011000901c67da8cad000a03443a28c5100ea01cc0528cb7195e035437d4069800e00047da8cad000a03443a28c5101e232c40d986fb19760cb41db801300ea01cc81540139f6a32b400280f1196206cc008c0d10e8a01c4628400780023ed4656800501a21d14628805304b2095c65c8cc9196632ec07a80f1076e331465881b300221ae471786a70e6e38ec0098cbf000e000c71882390f42106c66040119f6a32b400280f1196206cc03a8073207a0042009c00501a21d140338c5080033ed4656800501a21d146288053197a06fc0008cb900d232d41988ec71992004c6594069800232e40348cbd01431d146288e07196600e40028fb5195a03d466281bf01a2014c2558cb720ca1aac242400180d21d14628800104b6096405e8cb3040232d2000c00501a21d146288fb5195a32f40df80010b5a32d2000c0690e8a314400080391966002e10080050172092a000cfb5195a32f40df874518a2014c00280d11c5601a465e8fb5195a001405c80750002002c65b80a11966080c05e80ad0d4e389405f8fd1196902fe198823e817b001405c874518a209641258cb4815b0014068874500ca3142050c0691f6a32b465e874518a2096c0508cb50662201a050c6bd00d332f40348cb501420024000832d1f6a32b40df800501a21d146288e1d00cd02861968fb5195a06fc00280d101721d1462880530d7238bc35386e70e6e38d405f80a1017a32e465f80ad04b633246598d611e7a33042c280ee817f3ed465681bf000a03443a28c5100a6) (q (ReplayFast.packedGroup 6 0x37c04341f380c23744698805d19f213dc0d34087812e021c0d381251b6e0df443f41a7812e0e143f7419b824a0572043c05d00b636cc26c87c10eae13a408a8f7109b236cc3e0875709d2379401f81150f921dec06180b500ba016c0eb8547034e3f9c3548e1902ba07cc0c28087023203ec07e8ccd033633ca0ebc3930f35069e030805d00b6318427b8c9281c3085446a883b203e08a446940df8ce23d7a04bc0e1115e22ec33180df03ae16e445c880f018a02d4180809700c2017c02d81a7045220d416e8d751a9616240fd40e181c2075e06f8097018a02d402f805b101e0c045f540e181c2025c2d988bb115208dc42b86670cee15340eb88b483c73f8477741c780be016c0d340e181be025c06280b500be016c10a88d1101d037e06f832f115d037e07080df012e03140618ddd1d8a0c941d486570d1506ce266864081c3085407085b71152407c45d40e1812e037c030805f05c9037e06f8857012e017402f83510d063d7a06fc60d116a15442fa8097016a017c00b8023101e0a2c11c8a810b6e071c3168f610f1a22a4460822e812f020c04b88b9065e22bc45d889f1b661f243bd87c10eae1e0404b88b9018e030c02f805b101e037c2db88a91f9e20d4070889511321364274835f0562215c451853f047214bc1e18d670f7231f2070c8a90366227a06fc89f1b661f243bd87c10eae025c45c80c700c2016c01280e1115217a47f280df0af610bc14a8659097211547b685430a8e228c2968abd11321f9c26c819509d10386407889f1b661f043ab8781012e22e4030805b1f9e20d42f680e1085e133444a81b380262262070c89f0cca025c45c83e708463c8431e860d1169037e1f38396812f025c04188bb113e199433a87bf0ebe1f1c3c887c10eae1f64028889909b238143cd8de51bd213ec27c88830366038425d823b032a078a04bc8bb0a5a025c45781d7116a037c2fa886a83af018402f855f0c2e3fda06fc097115e037c2d988a9101e153444f805f00ba016c332867703f6096c12a85fd09ee317206fc097115e19bc030805f00ba016c2d48f5b0b5617d44548549113e1994607867703f6096c4074097810609142fb88b50bfe12842fa86630a5a227c29785331146025c05e86591091025e33a87c90ef61f043a387d9018602d40288017112a40e425e8e4501be0b5435c86e703c606141c0809703ae21cc1798431207e20d2122c89f0b0a091433186750f8e1a843e087570106188c06280c70c4202ac2978895114622646f283e71ffe37aa122c6630cea1f1c35087910f821d5c3ec805d00a2227c04180ab11323be46f2803f02b2091468b842919f909166f284f7108a162c2a98244872f379444c43938cca199c42d43918cfa0b321c6c37f0702253a1c5cf87028d0dee32d86570cba16ac3b585a4859b175c2ee82cd1c8104d61658134826304c44bc436f94ba0e1c4b843698bee0b9c313436787161f6c3528e0286c721a41aec797152d0d662df8d7680f701ec7f14183834a06640c14355974e2ec42978b9c869f144c2568d3e869b34cc66f81891a350d2e6228c2b180241a45ee4349886637c21a2c2db05c62afa02cc3c900b2127c71f43438686343c24c8d108687127424b8d1286830c34733433f89ba2e12196c6651e4907be03f832d03dd0cf632f833b89c61384018432d87c23b9a15dc65905750c666d8865e862f032c22943159b1213dc6c042718bce159c13885d885e709cc74d42ed82f2138c08942eb83a20dbc81d4007877e0f140f8800685cf11742e1411f823e0692172cd991a16357a16cc44f03d10ad61c38a5484fb06940d685271a2906761fb819c84570ad4744827c844717c42db822b0446207a169c3ed202e3372168c0930be61222140c5b505010b3e30b8eda859341b43ba8f52858b16cc7b542c1926a0b8c4ea422b8af61c741158582857f088c83b42bb8226158215ccc3d1f46275209ac6570cba04d2085c10b214d083e32d86570cba083c7ed8f570b4d04ae0958520821f043c0c040558a5e12f402a41cf8abe073a123cebf048d0ade22286e4850b00ac142428185021c6a134c0c904d10ad624b8436856317cc6fb40f98bd203e2157c2971bf50ab62af8c7e8557178447c42958bc63ae2144c05b1bfd0a1e2f68ee8850b006c60842819ece2ac2134c39d149d06762928c7282db149c0b640e581ca3e6a032c51700c9001614d80048163074c081819d0161099e16685d311cd0996727857284a70fb47ca42518766379a126c6a70a661ae2125c2d90bfe18a2124c54b00263fe466e42479b820662122c54b0aaa0fd211dc1b3079200fc37586e70e6e38d434c86b901de1eb411d85550bfe1632121c66b0fb509060ed823f9c9236ca119c53b1d95087e72c818b1acd087626c86650cea1e6c3e087bf0f921d5c3af877b1df2379427d88830a8600fc0d9821b823203843648ea2841701bc04580f6841319c4821831507463fd20fdcf1d0ce907e66b483c483eb152c54041ef86be1fcc0938e0083cf14f40f3851f0a36074432a869083d3033c29d861903af075c0f3c67d0d9d075e28f851b1d42195432c90491ffa1a4478285de83ab14ec75e41cf8c2e3b6c2ef85e71b7507361fe890e83971d9c3bb81950a89051e0a3868c839308e454c41bf8dfe097204fc5e3013d06ee18387b2835f) (ReplayFast.packedGroup 6 0x3b32074c18302b2017c02d867f192e10a40748bea8307017c02d8c6f085234a433f80e9818e031405a80170852108c31c80e90b8a0bfc76884d482cb031c01285e70be61152096c00906c2037a077c7eb070221f2070c83d045d037e004805d00b607b40cd40a99d2e002204bc52b0cfd021e694819318a901663f7852f0fe10026043835f001101461718da28013002402880590452025c1c1883a80b3002446f8017004601441178283042a00240f9866700b2234c33a87c10f023d1446c80e100c2017c122405983e6199c04b8017004601441178283042a0024030805f11a6205446e82e301c207ec33b85f50a923fda028c09700a200241c287ea80a3002404b812511fa08da004c0590152002406f812511fa025c028809705c60df444740df801207cc06f866701520b5402c8097024a23f4194865b01f203bc2da812d103624141b38884825b199c04b8253025a0b6c0b2837d110d05963338367105e370443b412d80a2025a077c09700be016c63a805186fa2022004c059024a021c07780a905aa030c05a806100b6008400b8023001208bc7f285b70bd2056404c81ad0c8a149c21182950305002611480ef0bda037c0f98667010619d402c821501520b5409680090126173426c88e48013025c0548087045207cc02c82d501be0854077812d10360b8416b85ed0cce020c33a87bf0ebe1f1c38187c10eae1f2c0c280c70186017402881591186239477c8de507de0cbc430867f04be149c004853f071e0774097853319f60712096c5ed0cce19d43e08f25205204b446388fb0c1a10a4320412d8bda36fa077c1f301be199c04b80a900b2021c6d787c101060494077882305b62134114890d2052232c0ac8efe81df085404b82df05c62014114881b1e4640a412883e72006204a06fc0a901be03ba083c0930be60aa2077c09704b6247a06fc0a901be03bc04b82d500be016c41383b31a5103be02c80df015207cc04b85b5104e245c09282db0472213c0fe88ea815302a402c81f3024a03bc08380df0106209c0c28097018a02d402f805d00b60cbc48b823902ca07840fe82fb19fe31dc674812d034d07f604180c70186017c01285ed1dfe07fc46685270a7e23dc229852f1aca10cc48e860d0d9d059606380c300c2017c02e8d2119ea349472584f703fe349c293853e820f02a40f9805911d603be0438159024a199c04b86750f821d5c1c1837d01de20fc43f8eff1ed20c3c45e88e112263e641f688e481df199c33a87c10eae020c31180c5016a13646f28ef901de392c7d28eff020e14bc0b2801303fa08ee29381fe83fb220448388f082cb21dc7b488be820f00fc04b86750f921dec3df875f0106061406380c300b6009411f85431106078408c86cd0d9619fc3a986ad0a4e355c033853f08a6328a077c03f012e19d43e4877b0f7e1d7c041818500b603bc11f8543110613ec0f081190d8a1b3436586db0ea61ab40b28d5700ce319c6458065191903be030805d05e610a45f840a980b2021c04b80c7018a02d405480ef024a209c18088231b661f240ac877b01060e0c4028eff102613541798fd281df02a402c81f3018a02d41808185010e025c02f805d00b60494077823919fe31dc674812d006e046436581590d5a020c69081e100cd03be06280b5060213643368185010e025c02881071b5e05643e087bf0f921f2c04187570ebe1dec3958ef909ce00fc0fe823501de08ec00481e110310026004806684770e3c0ee83b481df00fc336806100ba016c6448c5f18ca04b46f4811920fa03ba004c6a70d52386408c8009110614c435c41fd80c2017c02e805b1a9a31dc64f8d2101b234ec2488de8820f04940438159018a02d4180806100ba016c0838c5f19ca33dc682803701b2019c68486a70852109c3998d0701de340a083c083018a02d41808185012e018402d812d020e34ac6768c8903c2069e01b864a820f020c04b891f018a02d418080c7018613dc1c1837d109e224c77f8f69119a135429f8106815323ac02c81f3010e025c333815502b2020c4748e45097a22f477f8383107d01660d3823b012e095405481f3070a374404b8daf0f821d5c0418ef91bca00fc1f387c90ef61efc3af87c70d42136433380c701861f544008f8305ca10a4179879b1bd2220c27c81e103ba0f240fe853f00b23f4c3ff8deb0fd1016631485f70bf601620fec05f00b601446468d4f03fa3c3c7f342f380c2017429689010a820c5468342e58106018402e805b085e12e45f88542847702a404b823b0fba0b8c400425b85c6209a12ac23b100502a60548097070a0952054c23b1006018402d825b0fd23f943fb80871c061f043e3854b0bd613340f9866b02aa1fbc26c81bb0fca1f74054821511f9096e0f98087012e0e0c1c2837d0fbe1f9418788030cce055412989130fed095619787fa848b182c80a41f3810e025c04180df10b6055443788591b66199426c81f30f821efc3e487570ebe1dec6f2803f048a075c27d8f531106077473a42458106025c297885d04761f8c7b4837d10a508ee1c2809683e7216c77c875d0f9236cc43740df82b2021e043809701be020c4678db30f921dec11d87eb03be07cc7a9423b80ba016c0cd814f1b6e08de1be887c81bf237c043c097010e037c0928db706fa224a06fc097010e0e1440140878106))) (q (ReplayFast.packedGroup 6 0x1bcc2ad810c8743102c1d0443d881e12da1ddc663077510ee32d8311062610e6120890e88570ec42158982886f10dc4a4838114bd10de1c3837f12e510d621a89490706261221ac385070e29ca176c31d05d90bae17581d11dee0c9a1dbc37f164104a6192832b0252096a012c02504b60c9a0fec1fd07060df451f41fd95820dfc5204181873a0e5c32183b703fa3ef40c043bb8cca199c57e417587760a8a09cc175027110ae1c38a70884b10941be838314c5109653b837f1651108e2f78df6883b0e1c1c289d8881b0e041bf892088170df41c18a5c88130b942d3425583e20952203c14f02aa0f02200c3fb20390fd647f8ea707c3186422943d5808e01240d643d3853e06b21e8c5f117410ef612b83bd085d0f3e848842e87973ce46f984d48793105c21743bd87b6120a1ddd01905490ee626884c9019d0ec61c18385128d0e86538837f16450e3e539837f164904ee09d838f07020e1c528401f805e007c117439b870a25aa1cbc4cb09a6033a105c29f019e084410543938706296a1c7c3850275060630884130b51040e081818081cf0bc4073438b83e60c920e3c30f00d622c40b781c686ef061c77c436b8b7a119a1b1c4510bad0d462948182816b18342f080b5014503a6436833b0e35031630685e1018902d607480b4869f1dfc3c98aa0869b3eac50f433d8cde0b9432f433b83b2412c1d442d787363a3416b432f8c421a3a18ac09317490bfe0e8905a85f705f406080af11f90026004838a85e7002419e42f180120cea15dc009057507be00481ee800f002400342238012088a15fc009057d051e0048146804f0024013409d8012027205fc009017d035600480d485cb00242b040e78012039a170c0091e190b6e004837685b3002438e42d780123e1a164c0090fe50aa60048504854f0024779429f80122b6214ec0091af10a5600483d484b700245a742578012131a12ac0090c8d091600484008483002440f423780122142108c0090a1107f600482f083e700243e841e98012370a067c009019d00c6004803083cf18341b582730cb6194c75b837900ca1a220f0c1df1acd07763c68a8083af1e543c641cb842a0d6a0e3c0df06d503360ef80bd9ace3f743bc40b3801217ac3068eb5089202cc06680bd03ce09b42848df503d102f62f5860d089202cc05e82110ca60b2c05140cd8012033405d80cb05b107162a681ba834f136433280930b9a19d200bc5f5002d066e26c89e6832717ac6fb41918a5e0b220c5c6570cb60c440518def0555047e0048f4b05ea17ac30686410cfe1344264846d1f0e047c2eb418381262b5c0d58431208905ee297817b1e9e37f43aa818b154d05ee0c781cb20d9059e2f98093054d05963508fc50c5103a6165821101d2378205aceb7016a0aaa096c43306c5047e32980a2820f136481640efa05220b2074c6551a7e0d3c75e40e18cde185c34540df8012386a063c61711c503160518e990cae194c1ba80650bad030e30d868a816b15946a440a98bc223ea041c5e51bed01ee3d780aa807700ec06c8f7280c305bc08f405d80123f543fe826f0675016e30b886a804b00240948ca0804700242f68093054e041c17782f70a523bfc0d5807b099200342218441004623f41434023805609bc785402181e23f7a00bc52d10d50026030800906c2037c00b8815102e1f7433286750f821d5c77c81151b6e0e0440440178152002402f806100120d8406f80170106031c061805d00b60094010817b004621f4429887f1b5e1f043e487570ef63be408a815d064e02d40ed865d0cae14b429788810a4a148c344887708aa183481c888e804700241b080df00460e043f7402381860084004836101be05ec030839301de008c33a87c10eae031408a80e8818b19d43df871700120d8406f805d00b6057419383050cae1a341c483bb01c20cdc19a84f71e2d008e0308393010602d40a78de9097200241b083c501be020c02d8c9900461bcc1a680c481df0184004836101be14b405a811501c236bc3e0875701d33be407740e187021f8a05ac06100120d84041805d00b609040ae406180120d8406f880300be0e04449405f86c236dc0a7900880b313640dd402380b601840c9401780120d8405a812d01d2017c02d80250042005c01180e10cfe059c5f58575045e0a0c14f85f302ca100c0a78db7064e197409580c3018e14fc0108db702f6020c02f818300b2064466c825919a9060e6c7808919bd059e0a7818281c302d40a7832a816b00241b080b4818b00241d588030fd61fbc332867b09b2075c3e087bf0eae1d7c77c84fb006e383205ac0e9025a059c00480c5016a005c01180e10cfd059e00481c72012016c02f8cef0106031c06280c3016a0084192867f0cba18dc17f842902ca04ac29f806180c2017c02e805b02ce095c69180d918f1059e68f8d450a82350a074c00906c2059c074812d0106031c06280c3016a017c02d8021038e33bc2148ddd064a19fc0bd865d0c6e0bfc0b285210a7e064e6368c990a82325a0b3c0e90012031405a8017004619fc1b080e1878a0a7407082fe81d304b4004805f00b6076c0a7815901d223d40c18beb084e0c9c32e80c3004236dc0bd80c700b6005c011867f0aea08bc14f81650a4214fc62c8c6918a6324464a81671931060e06280b5002e19fc14e82ff107a) (q (ReplayFast.packedGroup 6 0xe33386750f921dec3df87170f8e1a843c887c10f2a1d9c2a689191e423c9426783e7042a01045c3889d112e131c77e821f061e23f40e68b850242282c5418217171619bc17282f30cbe00bc13784d705b6335c0c683790a321ecc1c483a50462143c1858333025e000c5b885f304ae1202001c4bd015640e41f48e450bf21a64001423d809e199c33a87c10f0208f45cb839b1e8a0c3c0e5423d8cce0edc1c386750f921dec3e387910e061f043ab862309f22eac45588a7091611ac08a819511fa08fc2a38a13042a14cc298906b07ae08f411c825f04ba037417444f98cce19d43e087810f7e3d1426782150b1e3bf21f7c1551bb90ede33a87bf0f8225fc4c184cf12f90dae1828328868f3be40ca903886370c6c137824586f2335c060411b868e07a4122404f8236013c5c38b950cce19d43e087571df204540298199010b0edc537404f8236013c41486670cea1f243bd87c70f2204940428199021a059c5418ea90919021680285c71dfd013e08d86670cea1f1c3c88125009e014c0cc836b00a6066429181670cea1f043ab81851bca136410e83e707de14b4299852f00ee13e403c808489f32c7c1bf8a6c810b08b433a87c90ef61f043a38185050a02fc16c8abd121e10c424690391dd641fc0424077865201dc18285b31f020432029cf490452014c489865b067f0c441208038809f013c0cc84f4809f08a402982bf011e01b41ff804e857f17c444e82d904460afc5c78a0b0b662a0c5c5411b8236199c33a87c10f2a1e045c38b951756094c26c854d10d23d145bb81bb07ce085459084f90331046e333833f023513c60499006867f19d43df87c1067e066424484f5099e0dae58e837f14d50cfe33a87c10f2a146c04985f317122e5c26c90068237049433386750f921dec3e386a10f821d5c3a3818502362e244568b9709122de410e8de509b20a0c1f785330a5e2e8c293805d03fe2c8c5dc81bb207212f4055808506d5046e33386750f821e043df854d1e8a085419483050d36137c267833f0cce19d43e087811e8a137c10a83290a8a085c17c83130ab62e4c293816d027a056c08d44df96e640a45c1411b8cce19d43e0878110d215343df8f45042a0ca4182869b079a1c5c6a980410f2a24643e4877b030a133c26f8b710d261b1408d81ff0ad640e47e9803b09e2315a096c3ed0259165e10a8a8a8b2b2a0c5cc4591944640a450d45898c9a401a1a6c38507320d344af4587842a08a47a28adc8b07089422b416793b20dfc4f940218042059a2bfc385125915ae33a87c10f0221a41f38f45042a15343ca856b09f229da2becb2d097a2d0a252c37d094a094c59d4577841a1a422b5cb8f04a62dfa2b3c925070e27622b1c37d0706275a2b0ce0909563bba006cf77052a00322aec66709ea094c29a455b8a8a0864534825314cd15165058253141114f65218f4f148d14e66968f20893b12744e34537985203bc5e8453586fa0e0c529452394ce0dfc58c45218bee02aa14ecf490be215f432d829c8a3f0e141c18de51281146e792854d1e4208541f384f88a2f0e0c289c37d14ad14261c289a48a0b0e141c1893e853b41ec14e422b8456162a200c7bf0f822e3c2678bb887af1efc3e08b8b176a133c5cc4399870a0df44a84367870a0e0c49b423d8aa2180411e431d91fa2ce209cc31d0271071e72d81c685af0e6416b41578cc60d9a06cc0d902ad09161a3824486db0f5c6ea42b78a4a0ada142c02d05090d1e2ad8400826b0db409a410b868e042a005c1d10015009e03e802680530c7401444ff8bce3cda06acf4901a90b6e82c82da89f3059c5518ad6856b13e41c082b489f325a41bf893e89ab13541c3837f12e91356530838112950e6e7df839b09a913d627a8a6906fe2c6a27ac38306fa2952277c953070e290209bc1371301138e535838712fd133e2a684ce89c32b041c0895289ab3efc58e44d3971a3be45cd44d193463be44d744cf89b2161c54944c9899229d41bf8b2689930e0c1be8a60898b130c262904f04a6131e534838712f913162b58383070a25047d88107127d130e260897b070e299a260c383070a24f225ac4b514ea0e1c4c344b587060e144a544b38942094c77e44b196fa0df459c44af96920df45c644a189422c641c0897a8953128c5938381130d12965a5837d171d128e1c2837d12e912861c2837d12cd127e4c6838516e112764ca82531345100e025840289371874004449989ba06ea24bc3a71a7a03ca248c33f1705123e332866715e22ba40778afa881b1034491838713ad117e22f838509150d461f3835080bb149c7b488c503b6023c2a2852d00b90dbe1b7837f0702251a235c46b12e20e14591448d83321092245cb971df22e22244c1990741121e243897706fe2532243c381070e298a242cb8f1df22e7223ecb79070a2642236c9bd070a2eaa235c37d0702260a230c66f05e50c0e337846085370a6c18144698cde197a233c66713dd01d6116807488c70dec208825a88c3187c2d3445f933e3be44d54459894e12a4344445597720e144e4444f951a139a222c6650cce2c02108c30f0421110618e821088172d5c2978b50871f15444e2421184220a4c66b438b844608a421d812106510736113812711f90526187838b1b6d04361c7838306fa297a06bc5e9099a05241fe81cd01ae) (ReplayFast.packedGroup 6 0x82c02e84ae84172fd46d28f6d095e11741878264836f12f405590391fa618ac6bf82b3036e38820e5c00317362ebc00181cb178222dc45981850cce19d43e387c90d421dec1118b7d0be6082a111d039097a3f4c05581b70c5614c41598e208397000c5cd85ed0006199c5d7867503962df4105c093171a07de26c85cc8397199c00186750f821d5c5c680ef00722eda0dec2290be60ca40de865b1cdd04be08a8127025d06f61148f490652027432d8ed881fb19d407e87c0833b136c27840fd8f2a146a042c08506fa0e4a053c23116b9029626d8f4f1f3241a42198501007e03f40de8dc680770e5c105402396e23e645ba4021814a0ca2001c003007600840ce81cb0276000c01d8021033a072c1878e5b0cce000c33a87c70f221f043b38757070a0e0c282894512823be408a88fd014e08946f1892102be39644a18525004620f421a8a830f39072e33386750f821d5c0d181ca807308a401c41a384523d240e688fd024203541fd803105620c6a0cec19d0762199c33a87bf0f820e0c1c28505099e25020cec19d08d6199c33a87bf0f823bf4267839a833b068c2c782150cce3c940fb86750f8e1e4438187c10eae0e1422f846d08aa15fc3fc89ab0fea06741718a830142379426c84bb097e098411a803f1a76019c126874883ef0e144cf41a38cce163c10a8f250345069e1e18da51eda057c21884b906f20a5c24141a38cce19d43e387030f821d5c1c2845f08da15fc4d581ff0a4a26d41e180bd076601de3dc82608047155c23040218046000c01d80210332199c33a87c70f220df41c185631d521234541882914bd008e001803b0042066433386750f7e1f0427a8489099e145a010c1250cce19d43e4877b0f821e543b387571dfe146c049837d00ee068c11483d1004600820d1c5f3168a2d740d38b5080ef024c294830f00d62a2c46b8e571226088400684b91dfe076c2a38bf91826308c26c83511bc900ee001803b00ee068c09d8003007601dc0d186670cea1f043b38757061e396c1c283830a0a13044a289410a3e3be41f3811511fa029c4908de302be39644a1817905b2243c0f5894c8347199c33a87c10eae068c0e5c2291dfa00e41cd41a384523d2433386750f821d5c0e688fd022a048406a83e709da088c1c2849f133a24a40f5850880ef068c0cc81250076199c00186750f821d5c1be838309ea14d42b1851714b613646f283e700ee08540e5848d03d712f467341cb87060df40cc86670cea296c27a87c10eae37941f387c70e0640cc41e810d0a4e368c52c83b30179068e09280530077000c01d81a3098a0ec20d1c1990aba122201dc6670076068c259846a834700ec33380030346072c23e846d046211520e5c5ed1cb6199c33a87c70f221c0c3e08757070a11b422f857f022a23f410a8281138a15446d18a8105aa404c12841a3861e199c0e58f24814b0554192403b8cce000c33a87c10ece0df40f5823b00762d7459a8b5116ae102c7a8403b847607ac001837d0cce0afc01d823d094900ee33380030cea1f043ca837d1e4a3c843df8717024a085419483050a9a1ecc15f831117261f2c39587c90ef61f1c3c8828703fe068c2f683050cae085448c854d026a0a8c0ad82d501d20f346a982c507120cec19b8335076a1a2408081f70c6218cc01d80a5194d0b161f3868b0d1a17d431886330a5a10bc2a1840505ce162c59b41358cae3d5c09a868a847707ac001837d0cce149c11d8b5d166a07fc1188b6684770df411d84a5047a0afe5a1826f84a62cca11ec37d0cea1efc3e0819d0afa12f42678b2e83d7049433380031cb60c3c0358a8b1b6e08541108f25050a0b140f582bf02be0de414b8159034908de15d866f082618742d741eb8cfa396c187806b04420a1433382151e4a04940b5823d1f860de47db8297034a07ac11b82a90996190211ec1850cce19d43e0876702be05bc1378031078e0b6c140823c85b70f0c5f69069179508f633386750f821d5c5f988ef181a23cc61384d91df237942a88f81007e08f418583091cc90b1672d830f00d62a2c11082850006199c10a8f25024a07fc15f815f03560abc1bc42bf8cea1f043b3826f0696067425e8bcb1cb22f3a142c28505e22abc45282f307c600c2137cbf917aa41a4611423f992a32742df8c82847b1d5c33384d91df21ecc1858118846312f40cec2511c89013e1148f491d0a0c941fc83ff04b500e66f28ef907ce04540278038831b15343c087b31e8a0c1455d41659512124209bc229039a23f408a812f824213b41f380d4809f196c48940038006013c33386750f8e1e440978137173a138c11485f1141a0b142ca41378cce19d43e4877b0f8e1e443e0875702ca1e7426381371df2159c54184351052130c83f9039032a24ea0b2cf4904520594489865b06260cfa0b2c115024e048477c82be825f199c33a87c10eae010427185b70bd2131c09d8ef91bca396c187811507ce23f4053890f1bc60b640bc883d0e5e035c29540419e920e2a001c04f0cce08f433a87c10f8e000c4508b9717062e7427184df1e4a17cc10a839b02ca23f418781cd0bee048454983d705ca135c23440038cce0edc33a87c90ef61f043b387570802000c5d588ad091610ac235821f022a06540e68ba311fa08fc2a39039044214b425c8b790be614940ce90110061)))) (q (q (ReplayFast.packedGroup 6 0x17dc2a8813682ff291c11c8aa4819705fc67580c901960e7c19743b381be0eca03dc07b207109a61348f2688572ff41f68bd882ef0e9c0bb440188022e42202c123055910061c289a687c70b3419443e1860e1942166c5e50a52197432b865b06260b14166809108922e920e9c1d316560e044c5438b871616021ecc9a71df226ca1c6c60d071a028a1ebcb6b16aa2cf45b4824916990f4660f8c0500262f8a140c28117d10f365dd837d16d10f1e5dd8bbf17022e7c1248b90876f17742eb861b1e4d0ece03f83e10bb90ec62b88f1f0a96312a1d0c3ed155903f61c289cf132e03f44d34399866e0e144e7899713aa270c2fb84bd1a6d0e4e35f8e110d15074e1c2837d12f1030e13c8def018507460bf81d103a61a3218bcdef05960ea40178316815b113430c85d6808b13fc02280ac87231a2c1c6ceaf0d110e2e1ec8f9286c7408433a407d80fe01f406f836300610da629f8e9886cf14fc7ac435d81be0d7432f802f1ba90d7606f80311212175c2ee861b04f10d6e1d08efb02190d461a88b668247185c337805b02461a2a1accb4104a62cc205ac60d016a1a221a8cb3b04a62d2a1a6c435098610ac80682e685f32ee480f8bbc85b70b6c17c8a78869740dc13d80c085f30b6c17c427b819209ec66b433f964a0e044c242878cea1f04215828708690cee5e1837d16d90b4e77e82d308d50cde5e1838513a50cd619a837f07062caa19aca6506fa29e2199c6550ca60f920e5c65d03950afe5e2837d16dd02de2b280b7057d0c7629a852284ff174c13f42f9870a253a174c39102550a5604f85e3052a0b32173c505098d0b6e1c3838313150b4e07784a0858b0c3c12d80b705890b1e0048459087e120a162c65b057e096a161c44f15210afe2238ec085670dbc77d8436850f1e0477d425984b22f9a140c3ed181509666048c4b01fa311a094c48709aa219c21b402582520884113802482630e340984235846a2072126c2c3123508fe4c88995127a265c17c8954810f021c62d423d89aa3c941b741a18de60682078c0f11bb501fe2ec85db00fe037a06cc4f701b108d611a8259047d08d66b583591af508ae3e0875709da0ad2085c35d1e8900de193810b02b900d601b80350001012e025804d0655088e6528c850b7e32aa105cda11ae616fc6cf41f79b3a366c2df8d708397196c1f241c393960e045b441c18b5e0834703865d064906be843862a834f0b1c310419d92620e045014137835e02aa07ec54b05a5010643383690bee08aa001c00300822b84052838512c10296001804115fe000c0208b0b0cca19d40528aed01fa17cc04981f715e902960018041014a2c545858ae1097a27c2052c04100062bfc001804115ea199400180410cea1f043ab8de507ce02942668f7701fb29340cc837f159d0296001804115da03bc0d38b0c8083000c02080fd014a06f409281a300b903f60208003014a19ec3e0878101fa2b6c584838506fa3d144ae8597159503f633d87c10f0204dc07e805d061e06741c2834d12be3d1410a8f9c833b0c3c3c0858706b503f62f9812509e2067432480fd15ba2c141be88d7159904de56a8af3070a0df47a289570b2e2b12052c0a5022d010633d87c10eae010400181c1022e017409b8ad5070a255a0e0c0410006069e052812f824a014a02ec39909c1010602e80030081045e1b384ee808301041c280e392aa257c077895680bb000c02e80a5833207f202ec00300820df40928077039a2a2c1108077061e396c0c2828500b901de5628acd01de2b0a02ec67b091e1f043df87810eae1d9c02e8ae715d6133c574405d80ba2bcc0528b0480bb3d14129821511fa2b12020cad315ba03bc56a40038082000c25a80030082066426440418006199c020805d00ee06f40d181150242049c06a83e701c619d43e0875706fa13b45a440e3971a19e409740778082000c03b84a300ee000c02e8041070a271c4d189c1061e073472d86670cea1f043b387571a320f9c268811511fa0854110901f0cee27342a4866f05e626e40d389ae80ef000c0208bb7130e2ebc45b88b30cce12a450a86750f821f1c3df87c90eae1c0c38b877b171a34641f983eb09a604540ca811711fa151c3cd8215092619dc327854f0d2e1a643548fe704c2097c07182350d76070c0e0833680bb000c020805d00ee0df41c282290b1e25d203bc05d0006010433386750f820e143c08995138e268c1f6857300ee085408a88fd0945017602e80410006199c5c686750f821d5c09b84a880ef1e043ab856d0c9a13aa02ec00316fa2edc001866704a62e32020cdc1008201740e580030cce19d43e08757026e00e41be8b5280bb01040e5800304162f3433386750f821d5c5eb8ef9022a2f6c26c88c90f921dec3e3870304462f8411d8be50b220b8c258811500ba23f429b8215078601dc05e423b8bda0a02111cbdb0cce19d43e0854b203e06ec10a831c8417010433381cb0cea1f043ab80030446094c10582311889082e33381cb0cea1f043ab80410006082c111cc15002630d2105c5ed0cce19d43e4877b0f8e1c0c3e0875704a6242c60c8ef9022a0a0461f837d16ca017447e8a350a6e085411c83c3017a1ee412f40418396000c1058bfb178e010460384bd19ce288a105c6670cea1f243bd87c10ece1e0400188db17f62f1c5f78bff024a) (q (ReplayFast.packedGroup 6 0xe61dd86750f821d5c1c080f9007224aa0ceca0513fa280c500852113e9065e5aa8b6d16d22d340cd8b3c831f281c1be8a188317008400181d282af06f4093812107fa035209bcc47189230dc6218b11026e2f7a08fc24f1f923dfa072c239139e0e145df40b38a9a23040ee40a38cea1f1c35087c10f2a0e040ce892f126614e449340218012179c01080e503fe3ad430680a3007a02cc0e940f9870224a2051c60d01463a6432984f28167002407280210166055c07c83bb0c1a094c08f84a082af0024072860d023e3bf207cc0f90c1a11ac08fcee508521ada07cc2290ab203e2072c15701ca0024010811f0562058e0b1818b070226cc4e78249132d062e1c089ca82c70e044d3415780120084072811f05620f5a072c0090042047c072815705620eec0e5818a82af03941dd80090042047c0ab82b100b319d43e4877b0f7e1c5c3e386a10f820e0402c816313910166814898f00b2264a0b1c3071aa6264449689bd0ff2271447681b680b3152c02c415785620c1c33a87bf0e2e354c3e4877b0f8e1a841c08929131a26744d087ed134a055c0db40e58012008408f80e5056201da072c00900420eec08f867503aa03943e0897120520ac44b340e58012008408f81d5077619d43e082b101ca058c5a89029165d039608a85b904320cac0c78227032e065468e8ce101ca34d210cc36105a507561dd86750f8e1e442dc8b4513ee2d1c11c854b0b1a17d4138824f05160d8477e411f8452027c2138fc68043002408f80210097070c02e873100960e044dd8935138626cc4e789630a5e152c18381bb0f1e1c643b48365048501764bc8b5b16aa2d840bd8b4c80430024010811f03aa017410c83ab012b0eec33a87c1012a0e04136854b04fe06ec4ae895b04aa256213fc4db09b226a2136c9bf135a09544db40958702266c4ab8999012a268210cc3ab040f0eec33a87c10ece081c1c089b5137a09544d5420797f22fcc4cf885f17d9017623583bb0cea1f0477e83bb073601741be84d90376152c19f411f8bce081c04b40218012179c0ff860d0a56047c09584cd004107561dd800903aa081c2dc8219021f19d43e087c90ece1dec11983ab04d208f4087426992da25bc4b582558a5e087211ec4db15f1043e7028115031e0d84193810f1a3908ce5a08b3f12d2087c5a1422b968a2d745ab8b5112e21364205879b1c0a061c1e142198012075410383bb08d619d43e08efd0432152c80f82150eae0e6c26c8ef90f6604541b5421992e60e14592420784520ff404f41d58012179c04b41cb8342094c1c0895483430e044ab419389b630920c5c38112bd06261c0892c819b19d43e080cd09b6094c3d9854b166d03365a380cd167d04ae32d8657071a09b415540218c820bbc1c6865305560a4c010412995ca0e144b140cd89ba309204ac54b093101061e18a0c807b0e741cf83971dc9003e56e8b0912be2c140668afa8013003c32e8311062600f409d80190012010404a81308097012c58186691625012e335866d183d010629282b7032637dc09580310b7211cc1ed846f00da10ba004c1310276006401e800f0cba195c5718313012a012c1b08147001216e40208321003e0a2401b8ec917d61032004c147073e08cc12a8008809704ec00c803d001e0c4c188865b0cae19740c581d505d216e41ed845100620d8403683cb009610ba04ac3bb007a003c182809481e30e3c4e34095881a0dbc33a82b5086e1f042a5901f0f66086426d84d9152900f600783130622195c09d80190876090401e831f045a07a40a3839d073e03c421182c506ce02ec04a82c6820714fc34440f1826204ec007803d01e2006421d83bb06260c4412081e9090e19d4094843709aa1f1c21885f70aa21e443b781ca81e300f4007813b00320c4c0f4865b0bc60edc33f84510a5500f6007813b003210ec01e8131008323d408a8040807b0c4c188865b0cae197404f83ff0529003e007813b089e10e41928049042a006401e8fad045e081c1558103026102de77d83d0807b01240908316801f10e4227813b064a00f405b8131009208bc1038fad003e02bc10a80f1001e040e1dd823c81e3081c08a84e50082376478a8683080d02de01e8439089e04ec1928115084609a405b813100830eec33a87c10f8e1d5c3ca87910d4208ac15a8487086e13547a78ef9008102de21183250092156405b80f1020900f62278325042a00f409883bb0cea1f043c082b2807b04c421c844f02760c940248115077600f427e81030cea1f043e387950f221a8424382b5086e13541158163008315440204103864a089400c85590bc60bcc33f83b701e2142c13f8def0d1d00f609d844f08720c940d083ab020614ac33f85750af233846c88d1d007a05040a781531a1a34d464d81891c1903c62f188ff0d060efc07883c086bb0df45034317844a0c5a05bc5ef200202dc1ae81e9204d077e61b89cb03be2eea227c1550873113c1934369944a287451c8a37049228a218bc2d9087109e64fa89ff13ee280412489f881eb000c19a40c9870a24d2054c60d015218f46dc86f901ea3c641b440b58bc2183405a86530556175c18b8e99095a352429f802f019209e206bc5e90b6e1cbc06b444f86c204ea226cb07155220ac617408782b2056c043444986fa2d3221fc2dd03f50cbe2858688826f) (ReplayFast.packedGroup 6 0x11241be8b3d16d62d845b483ed097a2a3c7b7402b802a001c0928053066900560038125000600540488329005619bc2af861702460ab42d78f15040620a47ec80c308363dda015c0070006005404a802b15be0172048c1250a520f7c189831505990176092852907be17940488093062a017400d802d013a085480f8677171616245d640918cea1f043c0852907be0f8c10a835a80bb2e245d58091174500ae0038015024a14a41ef805d1dfe0c54015801b005a0564164409189b6401a02ec0070006005404a81250a520f7c1f18215015e2e9404882af01be3b04218805c812b001c09280150a520f7c00185e5030a055c2ac83e3042a0edc21883bb0cea1f043e387670e06017481a808502ce0b7412e810d047207f2042cb8f17622e741aa821c80bb158c0428425077619d43e0876701420e0c0bf8da50a2500de4ef8da513c100560018007024a0054337855f0c2e048c2d78dc50fc2038416782cb075219f417f4015800e061402e803715be19d43e087bf0e2e018c03a809501de2e2c58d8ad5170a21c480f854b04720c1c1f483f1042e06ec19c81011136137400a409595a62dec5ba8b7116320c1c0c94075941203bc50540638f921dec3e386a1114e018c5dc403786fa01dc33386750f821f1c3ab86a1006d01b64fb825313e900de333837d006e09e467382e30afa07ec11e84951c0a139c01f807504de094c1ac80cd00da0fac25f8b3710ea21e41e180bd06160c241258e2280eb0df40538b3480c72de45d588ab036d0176003812500a6061402e8167010a0c74212867b20fe1f1c3e4883710661a843bd81b680bb001c09280530ac6021418e81eb084901664188ecc807b100c0698328806f2cec5b380ef169500662198038802f2c6458d82531645001e0038019002e21b438d860f03fe076401b83a91fde00f201bc5ed01720bbc1658175054a11ec32040178032001c00b803700ba01641588197070226cc4d389cb13a6066c4cb405d8cde179c30b80a3059d00de00b8019000e1cc402e837d0702074c4dd89c31366258c4d380370a5e0c1c336805913a6070c2a6902d0f661ec41f987610eee1d743b684fb1ace150c274906d108a06e410d405b8e6230c45fb89e717a500de33785e70c2e0b3c02d868b095a0e7c29f4017800e006402c803700ea0ac400b84450cea1f043df806307020d4200bc0070032016401b80750562005c03b838101c5005e00183ab0cce19d43e387c90d421dec07880f90702025400b80ef09b2263a00bc98d133a3f4c00b80aa81f319d43e4877b0f8e1a8403680f9165a15f45a183612072076c0fc40f98cea1efc3e080ef099e2ce2078c7c90ef61f1c35080f1070226f43fc87f5036e2642078c7c90ef61f043ab8b4516ba2d444b883471669028e197867e80eb001c00c8059006e000c1d580a306c203e4078838100ea25844ac86650cea06343e040f181e22b2a07cc0030756028c1b086670cea1f0407f838100ea063407c89c1135e09544dc40ff8cce19d43e4877b0f821d9c119823d04d238140c6819516be2d6405e8b5281e32b145648ac702f62542051c0a316122c144af8af302f62bea051c66704560e044de899f135609544da4037800e19bc01b8018812b199c33a849d038a1f0203ac27f133213744cd406d967e03bc59740598b663dd201bc55f0bce185c2ec84ab009d0066003813b003200dc436871b0c1e16d40ec8180806f04c409d8059000e19bc00c806d00ea10341b080a3093607c41e282d5028e01bc01b81150d0e17d4175836f056a121c0778629012a1e9c292875720361472051c3610cde051c7de86890a760b5c03781f1006e0f14093812105ca102421081c080eb155c03a865f017e03fa03ac0750b66118a036c0590146103409d8361000e19bc00c81471f7a07441c984d506de01b42fa849b00de07c4243828f006e0f1408a82d50c521e9c3d487570f8636bc29e406d8cde051c1cf86890a7e413420984ad046a0f147fb806d0286053432d82ba8197199423340a3800e19bc09d8059072600642ab85b300ea0d840a38fbd1eb61044164825b044a084a04ac23f070e0e045294063934a27244d884cf13a1016609d80070cde185c345855f06c23ef4027c2ad004310842d7400991fe22242d984ab0265001e004818b0352008417a803d0c26001a025ca1d145e28dc51d812d144900f601e836100c5001e1b0800680430024010804f00b2058c2f98df7009501661eb82b100b900e641281d71505008608780090042062c01c80a3009e0eec08f80590cea0e043e087bf12be133c4ac40598072008402780090316028c087811f0b720eec1d580590cea17cc6e78df70f820254065900b03760d842a880f11a3a0584613411f877619d43e3838103421e444d08a831349043e0108009031600e4051810f07022582087c0210072013c004818b014603e41dd83ab00b217cc6fb8095040d03e61c089a2809f062c027800881470eec02785b9014603e42f98df7021d03e603b8361023e0a2c5b180ef166d028e0518b48809f0d8402740a386c62d2c5628a83168d00e601c8a07070224d201cc02100120eec33a87c10f7e1f243b3877b007217cc6fb80a302ae03e41c0892d1252133c49540f9870224c2051c9fd13f2248c10f89fa80730eec33a87c70d42067401c80a30311))) (q (ReplayFast.packedGroup 6 0x41c416f8041210101ee5168a27078628c201cc3fd002b027c05c8015019a012410a80070072027c187866f0192091425580c70006396c09081f305ca0f7403d85ae819b001c1f78014819317c41148557020a0e2a03dc5f500f500560038039013e031c001830f122623f410a8731066e029402d8f450a9a1dfc3b28793002a30e42e440a597760e144e5407b866e01ec02d810b002b005421980a480f701ec61b40c3869e3d1203dcbdf1892077c03d409f8072030c017c007061e0914255866f1cb6048409382e50cbe375401783dd1f1a0d2a02ac66f000e0c3c2ab80550cbe0db4425809f0695030e01c801d800e23f4003856100aa01741018fad00f200741564079861e01e481b401d8cde185c210801c80ab001c337830f0aae089432f80550013185c0044055a06e09ec6d84039807202e402a8039000e0c3c122827300060c6c0e68e5b024200c408a80c30096005c07e813681870fe406a40558072015405cc52b03fd02d62f6863f010e17d44e58963139e02cc4e940ab97ce2bbc5f180b317bd015600388fd042a0c3c01c89130a563d340018055078e0da400c813707da0292025ca3b009628f42fb8a38814f105c2ed40a5870a265a04ec0c9143101560018055002e04dc1d8877f066e0e143c589d512c62a0c4e7409784060fba03cc27b05f500e616d8039000614ac77a406d8cea1f1c381825d022e08e421a4059883a248201cc0070072016416d401997ee00645e44059861e09142558f89024e048408a82fd1cb6000c13b803100b201b41918078811f054c5f54079842a0eec17e807902ca38141734079877619d43e387030f3a0b8c1c18cd904c20e143db406d9cb6048409380df1bba054463a85b90bc60fe42c040598ace0eec38f87570706277c77c89dc8073016401c806580060b6a00bc003177e005c5e24059800e23f402c82da80bb0c3c1bc8cd705f5016610a805187760a1a01fcdc501da10ba01cc5e3012d00de1dd86750f8e1c0c08b843500a21e72012c0a1070605fc4208506803700dc4f1401797862b9401c801597022f0c2198ba8800f005c00a82b1002e00540038125003607b41b088f50846016200dc01b01e900866ec85688037005c0418014802f001c00d8015024a01e400b8021004a00fc02e866f00ca01b4110822705e200c417284111ce501b60328007003600542938017004200fc02e866f024a01e422b865d0cb60dec10784110826027404783d3054209341814065800e006c00a8017004200fc02e866f024a05b4012813d00f2109c210842d00ca088411382f100620b941f280750896057414f861f041a3c6a032c007003600542938017004200fc02e866f004a049403c816d08ae2e4c32e865b062205647768cf1035a023c01883e508960194067861f0aed0176001819706fa0f1a012c12500f2149c012403f800e006c0368016804b00b40b88eed00490086003801b025e005e07a803f000e00542938ef5002e19bc2af8617080a048c010401785fa04942dc801700ba3f2400f80d301463b340218bea814705640ad81ad07aa3b8c1e7809880bb115c5c98fcb02b631d200bc369002e017204ac01f01a60f2201fc007007e0052048c61b0c32033a03bc3110b0501d61108227063e0bca036c007002a179c7b1401781960dfc00b405d93ee27fc07789f480a72ff461b8c3b182e10ac083403f8bc63d8a00ac007002a391c09281ed11ea006c18888311dfe384c117401995ee302c6028019181100ae25e82dd0a5e06ba00dce47024a07b41b088f506260f141e0827d008e0a6a00bc9e513b6094c4ee4015800e0054754802b002e0294074805d06fa065a00bc0150036001c0158ea9024a04ac1948215002e00fc5d48b81177629245c8403f86fa2cf45a68b5b14922da200bc007024a006c00a812b0652085475480950056014c56f806d002e00fc80f8b7b203e094c5c5403f95be2ed44538add174622ac5c482390cea0c1c26d87c10f8e1efc0dd87570e061c5c2a9855509d2139c12e825f067200fc07d80db1ee501b603a8a1280a7001c092801b002a04ac19482150c1a3aa404a802b0bda014c1be80770cce19d43e087c70f021c0c036901f04ca2d1c1f68b3680db2d8c5ae8da305aa3fac128405386fa27b44ff866700d900ae00a8007024a17a400d89130452195c188812b026a0a7415182ef0c620e4200dc015000e3aa405a80a5066900560038125002a014c337802b014614a41ef809101260c540d5801b005a0c4c088809d0cbe08542af82d107ce1cc40538bbb172240b45e140a788920df419d8b5b14962da2051c05300560054048818f012a028c5e28ba917022eec5d98b91178612f421983ed08ca1d2c7f940a3857e0b8c1be833b167a2d845a68b69097a2a3c7f940958abe179c04a4055947a28745198a2f1452015451d40958cde185c09182cf1b8a16ba048c0150669014e00a8007024a014c294802b01222efc5d48b2b15ca2eec2a583070cd62e4426d87b11c2e1db41f38183066902460488b6f162e28f46198c4d18163124476866b09b6152c1f04091824a14a41ef8335062a006c016809d042a0d741e6809106fa2daa048c2e31df61e241be87051b462b42029c0150056014c02ecbbf17522cac5728b811776152c33583071722136c4234053805600541ae82bf05c6) (q (ReplayFast.packedGroup 6 0x8a40cc8215030a052c0ac815b085210840078c63010203345338a6f106e06da00dc007077619d43e387030f821d5c11481990ab2178c187907b042a061472d80210af60f9c1fc82a707120e0c16180a105c6339c02b826101ba006a010cdb7190208a40cc830f20f6158410a816b030a052c0ac815b085210840078c63013202ec068853f00360e0c1d783ad120234840e48a4480370eec33a87c70e061f043b387570706006c2268a9d15662a141618df91ed9006e1dd86750f961cac1c187c10ece028476782e319ce0af40bf85f5076a12544208889086200942808073036215040f240158cea1f243bd87c70d42006c406801480370e0c4ed89e90462278a00aca09142e284440881b6801f15642f1830f02d6396c03080f703d202b40674005800a04540038015001e006c18782450042000c01682631cb60fbc10a82af052607cc39885eb0cfe0c3c26683f70c82120c2fa8909009a1a0c27480890eb62f0c3c28bba805b0054003800f000a0c3c122801b0042025c03c4021800e396c30682771f4e048409380308037005400381a3001e005406b800f00a20052007c007061e001412280151cb6003c00d866f00420c6c135802d055e04840f982e11212120c24b8256805b001c1f780048043006c01780048037003c003830f000a091425585b9003609cc00183ef06460a4c047809c8037003c2dc8007061e001412284ab05fa006c0018079040637740a88c75003b27ac1c18a188037001c0aa8ffa801f0014003830f001e19bc0648054801f00540ab82db000e001400a8157061e09140078203069609d419180490bde396c09082c902360fec223867f00360e9c12b809e80373f0c06080b11c161a34241841f0665003e2f78e5b0242049c16c8fe8800b001400388fd042a0054187801d018e068c001800f00360de40af80c7066e0e144e589c3136629fc4dd400f91fa068c10a830f04c60a5c007801b93162e7c5d48b9102f62eca007c0c70e62125c007886b0a7e129c256848308020cdc1c283e70081003e2fa8337070a030c4e54005800e23f410a8015061e396c00785eb0cfe021c00d81e700061cc4046837906e6335c0af83a502fa36c41dc8039005a008434286830c7a190416a80050882029c241843100ba2efc5e18ae517222eec5498239037d0176001873100da02a402e8f450efe1d942838385137502a6001840080db30dc4e58c1d00da300a053c41b08e212da046c00711fa006c149829704d6098c00a800f03ce000c04385eb042a36dc04e808d177e2f0c5728bbb016617d40d9408d8bd619fc1878e5b01120e9c1dc8641055201bc0ac80f68113079c1ba815f011217d434783950c810226026805d018630dc4e58c1d00db0644616405d93a630c461081911875013660480c31805006e00a8007001e021c2f588fd042a0c3c72d805d015e007c10182af1f5a139403c804d0c1a031413a83a70772120c32084310baa0b5432f866105b619d43e0876700da006c1c18a0f141a36945084087800e005400781a301ae01462f580378b6e02a2007c00711fa15846db8015061e396c01b81570be616e40078003010e0de41b98cd702be04241d2817d1b6200e401680210d0a1a0c6e78089014e394423b8051017a35b46c58d870b7e0cda044c0030b7217cc141845b08f211c423f833704160a943da8fb90446106404481f719a2338c06c8cd2810f000c2dc85f305060a5c1498401011a021c028cbbf178a01445e14087817a336c0ad80870f6e323a05ec3850581029e0ad83bc811b24d45178a2902f628ca028cae500a22eea02cc0590f4e0b8c31483850bee273a02cc781070a3d144e540518bee02ca020d02d1395003e0038015006e17cc0ab85b911fa089c6db830f1cb609cc45881e319ae01040af83a50a921594028800f007201642f9821507ce029c37f808d054a02f416a8bbf1b462b92046c5f3011a11d404885da817b0a9416a825d070a03944b1403980722862053c7810ece15c461b8c1d1cb230b2007c5f300a216e410a800f07ce016612b815b085d01461ed80a6801f0eec33a87c10eae1e042b8800f00a202f402c816509ce2e2202cc2e300b102f660d8de5180101663e387031b460e144e2405194423e645154037800e23f410a803700a20b6a01bc03700c900e65128935145e28a40c88a32806f00540038039006e0b6a020ccd700b20c6201bc55911fa0c3c020865f006e36c428a83a70d1900de72d830f06f20dd413a83a704ae00dc4448443020500de13183bb0cea1f243bd87c10eae08542fa8267006d027e13183bb0cea1f243bd87c10eae08540f48fa7088e17d401bc4830102027c06980d5006e29bc536893b14d629a41bb80bc81ab278c4ef89d913c2078449040d38f821d5c38780d3019a0e0c5d38b9d13122ec424281870179034e3ce87c70d4241d42b34041861e156402c8655203a36dc47e8e5b029605640ad842901aa057c020809f0272034a06ac65511fa0c3c72d837502261a0c069cfa703d101661b986831e2901061dd86750f8e1c0c3e087670e1e0bf410a826304ea027c44484310886033c07b80810082016405c8025089a3b84548404180821e74066c2dd0521010603d80410521027e1dd85f5013e01643ce8ecf017329bc53683c314d5027e04f843f0f39027e03d81fb0083) (ReplayFast.packedGroup 6 0x23f5c000867106be000c72d83a3208637746db820920820d4c0bc8201024e039c7a14003800200240028229000e08840f78215027e000c0e781d3073611ac19684a88013000409f813a800f00041af8671061a000c00287ab06820504193400380020d7c338830d06ae0504001400580e20002001c8630003001c02f8007061e396c000800308ae05cc29388a506f2081407582f305e22abc2ea82470509000e00080150562001c72d8015002e08ec00a801703fe0034004800b000e00040bb830f1cb6052400182ef05ee3edc10882a90a1a14440074003802a00340038e5b0292005c2f681ff1b6e00140058009044e000411082f102ee0c3c00885f50c2a0aa41cb864500de000c10a8013029e108421380f7055e0de428883e50a9200640524017800e00346db8115000a002c00482151cb60054113800104420bc4187801702420cf200bc00300260f1c09b82591e8a1e1c1c2875d07b100360038e5b002a005c11d800c801f0e5c21e400d800a002c001800f014a001c1d28015002e17b40ff8009064608540098227044200040bb830f1cb6052c1768397006200341bc850d0a22006c31e86890842109c199401b842a396c2fa86830032152403a400d82b605642f68323000e15840bb8e5b052e0a4c05a800d002100662b7877f0f0e1e2c3ae83d103ea04a2007c015002e07fc0038009000205dc72d8eef001e09ac14b8293055205640ad839701ed005e0048323000e396c00a822700020884178830f002e0cf40bc814b0225005e00480050016085400a8007002e0e940018013078e02f42dc815900363fc418080bb034e0cdc00c83988037000c1e38d2f066e006602c82b8802f08540018013078e02f42dc8561061e0dd47778f07052634242008d511afa007419884d9160500560058064802728ec50e8a37144a28a472f8012802305dc72d867f0c820e5c1d2800f9f861434347400d8c5e03dc154400b800a0004003830f001a22c42f381790106003c113800a801f011447e400d8002020c16d8005000e00242b0834d0cde157c30b804e8017001c1878e5b1fc2037c1b985dd00fe1a0c28c4005800a000c004822905b500160008083000e0c3c72d8001001202fc2ac865f001a08b411285e3001603140028371024236dc0a58f348017001c004822d044a000472d85e3061e02fc2ac865f0452026c006817705fa002c090807d0122054c0a78169004d00361b9868311fd002e6db82251cb6052c17681e9004e09042288421066500262c78006800b183403e4001800e0c3c72d800502d6115c00a80010016001400a80010bda07fc0038ea9061e115c0048011044201ac2b0821502d6396c1bc837302be05bc0cf83a500620a9416a82f704220aa400682e5082a3fda006c0030e62003c1cb840f001a1cc421884b70a5a005c02d85030ed21df43ac80b6802f2f7c6168433188d003600180530e62003400c805b1492141c577801717c5006660e8c2d1622310c6d280179b461c043b4400d9812300c5fb8f4514fa141a005cc81052617b41cb803b0c261902000c005000e0c3c22b8015044201ac0b58e5b000214a40498e57001a002c640825680170dcc41083a51fe100060028125000a001c1878457001200540088003044201ac1418561042a05ac0c28e5b1b6e1cc400b85850cde002c1bc837302be05bc78383a5001e00c41728411121216bc2fa861d0d0e0a7c06780d1011633c47aa82d500320004314401997d231246278c330692302a000c7a70f521d5c38082610f6e00d403380010d52386408c811d01f6139c1a18d3b199d002e0b58c81055e002c014816f053e051411b400b8cde00c417284110b5e187414f853f019e069400580f2802f000c398804b0032005c09b801b1aba0fb41408be70bee365200ec137042a0a64149801b1aba0fb41408be70bee02aa00dc84307610046110800700d60c3c72d88b1038e078c0b786830062037c4848010802b0024003830f000a115c00f801b024a005200dc199061e05ac72d8ea90bc2183406283a5072e19046dc853f08a61b3a00ac007000a005475f8198802b0bf40038db7061e00140048457015e066400f8561030a139401e80250b7200541bc815f02b20084021804707aa19f4011801d078e31541a2801b051a35b2011c01f042a0eec33a87c70e061a8401f85db0bba17d404a8549097219dc3138c41161e018c55b882b00f50086003830f0ac200946db801f015e396c1d9867d0145005610a81851f5a0abc019804302b206940af8371002a007401083c6802b008c00a40258abe185c15685931fed008e17e85b91a52321c0da83af05f202e431a82dd191d00560658014801f28ec50e8a37144a0e845174009800e0c3c0028457045200242f48037033100260028e13000a0494003830f000a115c11481990012003c1b988ff07ea3a9c3418908801319bc004400f800e001418784570452003c00e802317022f1453c8b9f175200ac5d94023800e0c3c00284570452003c00e8021868a0e0c00dcab5153e2aac034852f035e2afa007c005030a001c1878457045201dc1dd801505fa006c00383bb0cea1f243bd87c70d421f043ab870f000a06141878457045206642f18559002a0bf40b28085001e15ec1f3802309ce226c44b81b7170d003e6db8c8104c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24929 : (runProg 6 (evenMask 217) (s24929,get4 s24929 0) p24929).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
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
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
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
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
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
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h54 h64 h76 h84 h90 h94 h100 h108 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u100 (R u76 Z2277 76) 100) 108)
  have u106 := (R u108 (R u100 (R u76 Z2283 76) 100) 108)
  have u112 := (R u108 (R u100 (R u76 Z2286 76) 100) 108)
  have u124 := (R u108 (R u100 (R u76 Z2288 76) 100) 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s24929 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4110,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z840 65),(R Z5110 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1757,(R Z5776 u106 106),Z1757,Z1757⟩,Z2838⟩,⟨⟨Z247,Z4390,Z247,Z247⟩,⟨Z1075,(R Z5261 u112 112),Z1075,Z1075⟩,⟨Z1971,Z6818,Z1971,Z1971⟩,(R u127 Z3254 127)⟩,⟨⟨(R u1 Z402 1),(R Z4662 u112 112),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1233 u84 84),(R Z5478 u107 107),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7217 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3510⟩,⟨⟨Z650,(R Z4984 u112 112),Z650,Z650⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5606 u124 124),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R Z2611 u122 122),Z7713,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4176 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z895 90),(R (R Z5151 u84 84) u106 106),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z5812 u107 107) u124 124),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,Z2874⟩,⟨⟨(R u7 Z305 7),(R Z4436 u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1123 u94 94),(R Z5285 u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1997 7),(R Z6867 u52 52),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3335⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z4904 u84 84),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u90 Z1322 90),(R Z5514 u112 112),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2346 u125 125),Z7412,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3606⟩,⟨⟨Z689,(R Z5016 u106 106),Z689,Z689⟩,⟨Z1591,(R Z5625 u112 112),Z1591,Z1591⟩,⟨Z2649,(R Z7852 u52 52),Z2649,Z2649⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4222,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z940,Z5209,Z940,Z940⟩,⟨Z1899,Z5854,Z1899,Z1899⟩,(R Z2928 u128 128)⟩,⟨⟨(R u71 Z326 71),(R Z4526 u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1158 71),Z5418,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2052 u36 36),Z6894,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3388⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z4928 u107 107),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1375,(R Z5543 u106 106),Z1375,Z1375⟩,⟨Z2463,(R Z7520 u52 52),Z2463,Z2463⟩,Z3663⟩,⟨⟨(R u7 Z723 7),(R Z5038 u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5647,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,Z2738,Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4346,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z996 u28 28) u52 52),Z5231,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1931,(R Z6754 u28 28),Z1931,Z1931⟩,Z3018⟩,⟨⟨(R u7 Z343 7),(R Z4590 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1199,Z5439,Z1199,Z1199⟩,⟨(R u121 Z2126 121),(R (R Z6999 u28 28) u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3447⟩,⟨⟨Z609,Z4962,Z609,Z609⟩,⟨(R u90 (R u76 Z1432 76) 90),(R (R Z5570 u112 112) u124 124),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u121 Z2547 121),(R Z7596 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3718⟩,⟨⟨Z778,(R Z5065 u84 84),Z778,Z778⟩,⟨(R u65 Z1703 65),Z5743,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u126 Z2800 126),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4134 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),(R Z5116 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1788 u36 36),(R (R Z5784 u106 106) u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R Z2851 u63 63)⟩,⟨⟨Z270,Z4403,Z270,Z270⟩,⟨Z1079,(R (R Z5268 u106 106) u107 107),Z1079,Z1079⟩,⟨Z1975,Z6832,Z1975,Z1975⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z424 65),Z4676,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1250 57),(R Z5488 u112 112),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2322,(R Z7246 u52 52),Z2322,Z2322⟩,Z3519⟩,⟨⟨Z654,Z4988,Z654,Z654⟩,⟨Z1553,(R Z5611 u106 106),Z1553,Z1553⟩,⟨Z2632,Z7724,Z2632,Z2632⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4184 u84 84) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 Z908 90),(R (R (R Z5163 u84 84) u107 107) u124 124),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z5824,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 Z312 7),Z4446,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1128 u94 94),Z5289,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2013 71),(R Z6881 u52 52),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3352⟩,⟨⟨(R u90 Z483 90),(R (R Z4911 u84 84) u106 106),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5518,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u126 Z2394 126),(R Z7421 u52 52),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3613⟩,⟨⟨(R Z702 u94 94),(R Z5021 u107 107),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1600,(R Z5630 u124 124),Z1600,Z1600⟩,Z2662,Z3828⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4235,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z958,(R Z5215 u112 112),Z958,Z958⟩,⟨Z1905,(R Z5860 u124 124),Z1905,Z1905⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z330 71),Z4540,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1167 71),Z5423,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2059,(R Z6899 u52 52),Z2059,Z2059⟩,Z3415⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z4932,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1381,(R Z5547 u106 106),Z1381,Z1381⟩,⟨Z2507,(R Z7568 u28 28),Z2507,Z2507⟩,Z3675⟩,⟨⟨(R u71 Z736 71),Z5044,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1663 1),(R (R Z5715 u106 106) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2744 u54 54) u61 61),Z3863⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4352,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1049,(R Z5237 u106 106),Z1049,Z1049⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6769 u28 28),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z364 71),(R Z4610 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1206,(R Z5455 u107 107),Z1206,Z1206⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7096,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3470⟩,⟨⟨Z625,(R Z4969 u106 106),Z625,Z625⟩,⟨Z1461,(R Z5575 u124 124),Z1461,Z1461⟩,⟨Z2556,(R Z7632 u52 52),Z2556,Z2556⟩,Z3737⟩,⟨⟨(R u76 Z790 76),(R Z5070 u84 84),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1718,(R Z5750 u124 124),Z1718,Z1718⟩,(R u126 Z2809 126),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4139 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),(R (R Z5120 u84 84) u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1794 100),(R (R Z5794 u107 107) u124 124),(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z2857⟩,⟨⟨Z291,Z4412,Z291,Z291⟩,⟨(R Z1099 u54 54),(R Z5274 u106 106),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u7 Z1984 7),(R Z6840 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u65 Z431 65),Z4696,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5497 u124 124),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2330,Z7275,Z2330,Z2330⟩,Z3545⟩,⟨⟨(R u30 Z660 30),Z5006,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1574,(R (R Z5615 u106 106) u124 124),Z1574,Z1574⟩,⟨Z2640,(R (R Z7746 u28 28) u52 52),Z2640,Z2640⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4200,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z917,(R (R Z5175 u84 84) u112 112),Z917,Z917⟩,⟨Z1871,(R Z5833 u124 124),Z1871,Z1871⟩,Z2911⟩,⟨⟨(R u7 Z317 7),Z4451,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1137 7),(R Z5294 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2021 71),Z6886,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3359⟩,⟨⟨(R Z514 u12 12),(R Z4917 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1358,Z5534,Z1358,Z1358⟩,⟨Z2406,(R Z7446 u28 28),Z2406,Z2406⟩,Z3633⟩,⟨⟨(R u7 Z707 7),(R Z5026 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1614,(R Z5635 u112 112),Z1614,Z1614⟩,Z2693,Z3833⟩⟩,⟨⟨⟨Z88,(R Z4248 u124 124),Z88,Z88⟩,⟨(R Z968 u84 84),Z5222,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1914,Z6713,Z1914,Z1914⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z334,(R (R Z4562 u106 106) u112 112),Z334,Z334⟩,⟨(R u71 Z1174 71),(R Z5429 u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2072,(R Z6915 u52 52),Z2072,Z2072⟩,Z3424⟩,⟨⟨(R u76 Z586 76),Z4952,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1388,(R Z5553 u107 107),Z1388,Z1388⟩,⟨(R u57 Z2518 57),(R Z7586 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3694⟩,⟨⟨(R u71 Z745 71),Z5051,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1675 1),Z5728,(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2758,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4364 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1056,Z5241,Z1056,Z1056⟩,⟨Z1955,(R Z6791 u52 52),Z1955,Z1955⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u71 Z368 71),Z4626,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1217,(R (R Z5464 u106 106) u107 107),Z1217,Z1217⟩,⟨Z2202,Z7158,Z2202,Z2202⟩,Z3495⟩,⟨⟨Z632,Z4973,Z632,Z632⟩,⟨Z1487,(R Z5598 u106 106),Z1487,Z1487⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7671 u52 52),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3756⟩,⟨⟨(R u76 Z801 76),(R Z5098 u84 84),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1731,(R (R (R Z5759 u106 106) u107 107) u124 124),Z1731,Z1731⟩,(R u126 Z2816 126),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4162 u84 84) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z877,(R (R Z5125 u84 84) u124 124),Z877,Z877⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5803 u107 107),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,(R u127 Z2865 127)⟩,⟨⟨Z296,(R Z4430 u106 106),Z296,Z296⟩,⟨Z1109,(R Z5280 u107 107),Z1109,Z1109⟩,⟨(R u7 Z1992 7),(R Z6845 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3321⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4703 u124 124),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u121 Z1277 121),Z5510,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2339,Z7337,Z2339,Z2339⟩,Z3574⟩,⟨⟨Z679,(R (R Z5012 u106 106) u107 107),Z679,Z679⟩,⟨(R u127 Z1583 127),(R Z5620 u107 107),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2645,(R (R Z7768 u28 28) u52 52),Z2645,Z2645⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4212,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z926,(R (R Z5185 u84 84) u124 124),Z926,Z926⟩,⟨Z1894,(R (R Z5845 u112 112) u124 124),Z1894,Z1894⟩,Z2920⟩,⟨⟨(R u71 Z321 71),Z4458,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1145 7),(R Z5301 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2030,Z6890,Z2030,Z2030⟩,Z3382⟩,⟨⟨(R u76 Z520 76),Z4923,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R Z1365 u28 28),Z5538,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2427 u63 63),(R Z7491 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3647⟩,⟨⟨(R u7 Z716 7),Z5032,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1638,Z5640,Z1638,Z1638⟩,(R (R Z2714 u84 84) u124 124),Z3840⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4330 u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z976,Z5227,Z976,Z976⟩,⟨Z1923,(R Z6738 u28 28),Z1923,Z1923⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z339 7),(R Z4574 u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1191,Z5435,Z1191,Z1191⟩,⟨(R u57 Z2086 57),(R Z6982 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3430⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z4957 u107 107),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1392,Z5562,Z1392,Z1392⟩,⟨(R u121 Z2538 121),(R Z7591 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3710⟩,⟨⟨(R u71 Z751 71),(R Z5060 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1695 65),(R (R Z5736 u112 112) u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2767 u125 125),Z3923⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4379,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1070,(R Z5245 u124 124),Z1070,Z1070⟩,⟨Z1961,(R Z6808 u28 28),Z1961,Z1961⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z387,(R Z4650 u112 112),Z387,Z387⟩,⟨Z1228,(R (R Z5474 u107 107) u112 112),Z1228,Z1228⟩,⟨(R Z2210 u44 44),(R Z7192 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3503⟩,⟨⟨Z644,(R Z4977 u124 124),Z644,Z644⟩,⟨(R (R Z1498 u94 94) u125 125),Z5602,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2605,(R (R Z7695 u28 28) u52 52),Z2605,Z2605⟩,Z3760⟩,⟨⟨(R u1 Z817 1),(R (R Z5106 u84 84) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1741 100),(R (R Z5768 u106 106) u112 112),(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2828,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4114 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R Z5111 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1763 u106 106),(R (R Z5777 u106 106) u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2848⟩,⟨⟨Z267,(R Z4394 u112 112),Z267,Z267⟩,⟨Z1076,Z5264,Z1076,Z1076⟩,⟨Z1972,(R Z6819 u28 28),Z1972,Z1972⟩,(R u127 Z3255 127)⟩,⟨⟨(R u65 Z418 65),(R (R Z4666 u112 112) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1234 u84 84),(R (R Z5479 u107 107) u124 124),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7240,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3512⟩,⟨⟨Z651,Z4985,Z651,Z651⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5608 u106 106) u107 107),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R Z2612 u122 122),(R Z7716 u52 52),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4178 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z897,(R (R Z5153 u84 84) u106 106),Z897,Z897⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z5817 u112 112),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,Z2878⟩,⟨⟨(R u7 Z306 7),Z4438,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1124 u94 94),Z5286,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2007 71),Z6871,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3337⟩,⟨⟨(R u90 Z472 90),(R Z4907 u84 84),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u90 Z1328 90),Z5515,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2347 u125 125),(R Z7413 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3609⟩,⟨⟨Z693,(R Z5017 u106 106),Z693,Z693⟩,⟨(R u127 Z1592 127),Z5626,(R u127 Z1592 127),(R u127 Z1592 127)⟩,Z2658,Z3824⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4224,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z942,(R Z5212 u106 106),Z942,Z942⟩,⟨Z1900,(R Z5855 u124 124),Z1900,Z1900⟩,(R Z2929 u128 128)⟩,⟨⟨(R u71 Z327 71),Z4530,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1161 71),Z5420,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2053 u36 36),Z6895,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3390⟩,⟨⟨(R u76 Z577 76),Z4929,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1376,(R (R Z5544 u106 106) u112 112),Z1376,Z1376⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7526 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3670⟩,⟨⟨(R u7 Z725 7),(R (R Z5040 u112 112) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5648 u124 124),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R (R Z2740 u54 54) u61 61),Z3860⟩⟩,⟨⟨⟨Z141,Z4348,Z141,Z141⟩,⟨Z1023,Z5232,Z1023,Z1023⟩,⟨Z1937,Z6757,Z1937,Z1937⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z344 7),(R (R Z4594 u107 107) u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1200,Z5440,Z1200,Z1200⟩,⟨(R u121 Z2128 121),(R Z7029 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3449⟩,⟨⟨Z615,(R Z4964 u124 124),Z615,Z615⟩,⟨Z1447,Z5572,Z1447,Z1447⟩,⟨(R u121 Z2548 121),(R Z7603 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3722⟩,⟨⟨(R Z779 u12 12),(R (R Z5066 u84 84) u112 112),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1704 65),(R Z5745 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 Z2803 126),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4136 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z851 65),(R (R Z5117 u84 84) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1790 u36 36),(R (R Z5786 u106 106) u124 124),(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2852⟩,⟨⟨Z287,Z4404,Z287,Z287⟩,⟨Z1082,(R (R Z5270 u106 106) u112 112),Z1082,Z1082⟩,⟨Z1976,Z6833,Z1976,Z1976⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z427 65),Z4680,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1251 57),(R Z5490 u112 112),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2323,(R Z7251 u28 28),Z2323,Z2323⟩,Z3524⟩,⟨⟨(R u30 Z655 30),(R Z4989 u124 124),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1554,(R Z5612 u106 106),Z1554,Z1554⟩,⟨(R Z2634 u52 52),(R Z7732 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4194,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z909,(R Z5166 u84 84),Z909,Z909⟩,⟨(R u100 Z1863 100),Z5825,(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 Z314 7),Z4447,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1129,(R Z5290 u124 124),Z1129,Z1129⟩,⟨(R u71 Z2016 71),(R Z6883 u52 52),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3353⟩,⟨⟨Z506,(R (R Z4912 u84 84) u107 107),Z506,Z506⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5519 u124 124),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R (R Z2396 u106 106) u112 112),Z7437,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,Z3619⟩,⟨⟨(R Z703 u94 94),(R Z5023 u107 107),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1606,(R Z5632 u112 112),Z1606,Z1606⟩,Z2663,Z3829⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4238,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z964 u84 84),Z5216,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1908,(R Z5864 u124 124),Z1908,Z1908⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z331 71),Z4542,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1169 71),(R Z5424 u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u100 Z2062 100),Z6900,(R u100 Z2062 100),(R u100 Z2062 100)⟩,Z3417⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z4933,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1384,(R Z5548 u106 106),Z1384,Z1384⟩,⟨(R u57 Z2509 57),(R Z7578 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3677⟩,⟨⟨(R u71 Z739 71),(R Z5045 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1666 1),(R Z5719 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2748,Z3864⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z4356,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1051,(R Z5238 u107 107),Z1051,Z1051⟩,⟨Z1951,Z6782,Z1951,Z1951⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z365 71),(R (R Z4614 u107 107) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1207,Z5458,Z1207,Z1207⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7105 u52 52),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3471⟩,⟨⟨Z628,(R Z4970 u107 107),Z628,Z628⟩,⟨(R Z1473 u61 61),(R Z5579 u124 124),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2560,(R Z7633 u28 28),Z2560,Z2560⟩,Z3738⟩,⟨⟨(R u76 Z795 76),(R (R Z5071 u84 84) u124 124),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1720,(R (R (R Z5754 u106 106) u107 107) u112 112),Z1720,Z1720⟩,(R u126 Z2812 126),(R Z4082 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4146 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z859,(R Z5121 u84 84),Z859,Z859⟩,⟨(R u100 Z1797 100),(R (R Z5796 u107 107) u112 112),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u127 Z2859 127)⟩,⟨⟨Z293,(R Z4414 u124 124),Z293,Z293⟩,⟨Z1103,(R (R Z5275 u106 106) u124 124),Z1103,Z1103⟩,⟨(R u7 Z1986 7),(R Z6841 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3317⟩,⟨⟨Z436,Z4699,Z436,Z436⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5501 u124 124),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2332,Z7280,Z2332,Z2332⟩,Z3547⟩,⟨⟨Z663,Z5007,Z663,Z663⟩,⟨(R Z1578 u63 63),(R Z5617 u107 107),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2642,(R (R Z7752 u28 28) u52 52),Z2642,Z2642⟩,Z3801⟩⟩,⟨⟨⟨Z35,Z4201,Z35,Z35⟩,⟨Z919,(R (R (R Z5176 u84 84) u112 112) u124 124),Z919,Z919⟩,⟨Z1879,(R Z5835 u124 124),Z1879,Z1879⟩,Z2914⟩,⟨⟨(R u71 Z318 71),Z4453,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1139 7),(R Z5295 u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2022 71),Z6887,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3372⟩,⟨⟨(R Z515 u12 12),(R Z4918 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1362 u28 28),(R Z5535 u112 112),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2408,(R Z7450 u28 28),Z2408,Z2408⟩,Z3642⟩,⟨⟨(R u7 Z710 7),(R (R Z5027 u107 107) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u30 Z1620 30),(R (R Z5636 u112 112) u124 124),(R u30 Z1620 30),(R u30 Z1620 30)⟩,(R u100 Z2695 100),Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4314,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z969,Z5224,Z969,Z969⟩,⟨Z1919,(R Z6721 u28 28),Z1919,Z1919⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z335 7),(R Z4566 u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1175 71),Z5432,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u100 Z2075 100),(R Z6944 u52 52),(R u100 Z2075 100),(R u100 Z2075 100)⟩,Z3425⟩,⟨⟨(R u108 (R u76 Z587 76) 108),Z4953,(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1389,(R Z5555 u107 107),Z1389,Z1389⟩,⟨(R u57 Z2521 57),Z7587,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3696⟩,⟨⟨(R u71 Z746 71),(R Z5052 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1689 65),(R Z5730 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2761,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4370,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1058,Z5242,Z1058,Z1058⟩,⟨Z1956,(R Z6796 u28 28),Z1956,Z1956⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z369 71),Z4627,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1222,(R Z5467 u106 106),Z1222,Z1222⟩,⟨Z2204,(R Z7178 u28 28),Z2204,Z2204⟩,Z3498⟩,⟨⟨Z635,Z4974,Z635,Z635⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5599 u107 107),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z7685 u52 52),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3757⟩,⟨⟨(R Z808 u112 112),(R Z5102 u84 84),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1732,(R Z5762 u106 106),Z1732,Z1732⟩,(R u126 Z2818 126),(R Z4094 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4166 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z880,(R Z5144 u84 84),Z880,Z880⟩,⟨(R u100 Z1847 100),(R Z5804 u107 107),(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R u127 Z2866 127)⟩,⟨⟨Z298,(R Z4431 u106 106),Z298,Z298⟩,⟨Z1114,(R Z5281 u107 107),Z1114,Z1114⟩,⟨(R u7 Z1993 7),(R (R Z6846 u28 28) u52 52),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3323⟩,⟨⟨(R Z465 u26 26),(R Z4704 u124 124),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R u121 Z1279 121),(R Z5511 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2342 u125 125),(R Z7359 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3579⟩,⟨⟨Z680,(R Z5013 u106 106),Z680,Z680⟩,⟨(R u127 Z1586 127),(R Z5621 u107 107),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2646,(R Z7821 u52 52),Z2646,Z2646⟩,Z3808⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4214 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z932,(R (R Z5188 u84 84) u124 124),Z932,Z932⟩,⟨Z1895,(R (R Z5848 u112 112) u124 124),Z1895,Z1895⟩,Z2923⟩,⟨⟨(R u71 Z322 71),(R Z4462 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1146 7),Z5307,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2038,(R Z6891 u28 28),Z2038,Z2038⟩,Z3384⟩,⟨⟨Z531,Z4924,Z531,Z531⟩,⟨(R Z1366 u28 28),Z5539,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u127 Z2441 127),Z7494,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3649⟩,⟨⟨(R u7 Z719 7),(R Z5034 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1640,(R Z5641 u124 124),Z1640,Z1640⟩,Z2719,Z3841⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4334 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z982,(R Z5228 u112 112),Z982,Z982⟩,⟨Z1924,(R Z6746 u52 52),Z1924,Z1924⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z340 7),(R Z4576 u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1193,(R Z5436 u112 112),Z1193,Z1193⟩,⟨(R u57 Z2089 57),(R Z6990 u52 52),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3441⟩,⟨⟨(R u108 (R u76 Z592 76) 108),Z4958,(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1393,(R Z5564 u124 124),Z1393,Z1393⟩,⟨(R u121 Z2541 121),(R Z7592 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3712⟩,⟨⟨Z758,(R Z5062 u84 84),Z758,Z758⟩,⟨(R u65 Z1698 65),Z5739,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R Z2769 u125 125),(R Z3947 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4380,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1072,(R Z5258 u106 106),Z1072,Z1072⟩,⟨Z1965,Z6811,Z1965,Z1965⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u1 Z389 1),(R Z4654 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1229 u84 84),(R Z5475 u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2212 u44 44),Z7199,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3505⟩,⟨⟨Z646,Z4980,Z646,Z646⟩,⟨(R Z1499 u125 125),Z5603,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2607 u122 122),(R Z7696 u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3762⟩,⟨⟨(R u1 Z823 1),(R Z5107 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1744,(R (R Z5770 u106 106) u112 112),Z1744,Z1744⟩,Z2829,Z4102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4122 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z845 65),(R Z5112 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,(R (R Z5781 u106 106) u124 124),Z1765,Z1765⟩,(R Z2849 u63 63)⟩,⟨⟨Z268,Z4398,Z268,Z268⟩,⟨Z1077,Z5265,Z1077,Z1077⟩,⟨Z1973,(R Z6827 u52 52),Z1973,Z1973⟩,(R u127 Z3256 127)⟩,⟨⟨(R u65 Z421 65),Z4674,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,Z5482,Z1235,Z1235⟩,⟨(R (R Z2319 u46 46) u61 61),Z7241,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3515⟩,⟨⟨Z652,Z4986,Z652,Z652⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5609 u106 106),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2613,Z7717,Z2613,Z2613⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4180 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 Z899 90),(R (R (R Z5155 u84 84) u106 106) u124 124),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u100 Z1856 100),(R (R Z5821 u112 112) u124 124),(R u100 Z1856 100),(R u100 Z1856 100)⟩,Z2888⟩,⟨⟨(R u7 Z308 7),(R Z4442 u112 112),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1126 u94 94),Z5287,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2010 71),(R Z6872 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3339⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R Z4908 u84 84),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5516,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u126 Z2382 126),Z7416,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3610⟩,⟨⟨(R Z699 u94 94),(R Z5018 u106 106),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u127 Z1594 127),Z5628,(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2660,Z3825⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4226 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z943,(R Z5213 u107 107),Z943,Z943⟩,⟨Z1902,Z5857,Z1902,Z1902⟩,(R Z2930 u128 128)⟩,⟨⟨(R u71 Z328 71),Z4535,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1163 71),(R Z5421 u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2055 u36 36),Z6896,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3412⟩,⟨⟨(R u76 Z578 76),(R Z4930 u112 112),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1378,(R Z5545 u106 106),Z1378,Z1378⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z7528 u28 28),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3671⟩,⟨⟨Z728,Z5042,Z728,Z728⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5650 u124 124),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R (R Z2741 u54 54) u61 61),Z3861⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4350,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1044,(R Z5233 u124 124),Z1044,Z1044⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6762 u52 52),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z362 71),(R Z4598 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1203,(R Z5441 u124 124),Z1203,Z1203⟩,⟨(R (R Z2131 u106 106) u107 107),Z7042,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3467⟩,⟨⟨Z620,Z4966,Z620,Z620⟩,⟨(R u30 Z1450 30),Z5573,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u121 Z2550 121),Z7620,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3733⟩,⟨⟨(R Z780 u12 12),(R Z5067 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1706,Z5747,Z1706,Z1706⟩,(R u126 Z2806 126),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4137 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z853 65),(R (R Z5118 u84 84) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1791,(R Z5790 u107 107),Z1791,Z1791⟩,(R u127 Z2853 127)⟩,⟨⟨Z289,Z4408,Z289,Z289⟩,⟨(R u30 Z1084 30),(R Z5271 u106 106),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z1977,Z6836,Z1977,Z1977⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z428 65),Z4682,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5495,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2325,(R (R Z7255 u28 28) u52 52),Z2325,Z2325⟩,Z3525⟩,⟨⟨Z657,(R Z5002 u106 106),Z657,Z657⟩,⟨Z1556,(R Z5613 u106 106),Z1556,Z1556⟩,⟨(R Z2635 u52 52),(R Z7735 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4196,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 Z910 90),(R Z5169 u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5826 u124 124),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,Z2905⟩,⟨⟨(R u7 Z315 7),Z4448,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1132 7),(R Z5292 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2018 71),Z6884,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3355⟩,⟨⟨Z509,(R Z4915 u84 84),Z509,Z509⟩,⟨Z1341,(R Z5532 u106 106),Z1341,Z1341⟩,⟨Z2401,Z7441,Z2401,Z2401⟩,Z3620⟩,⟨⟨(R Z704 u94 94),(R Z5024 u107 107),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u30 Z1608 30),(R Z5633 u112 112),(R u30 Z1608 30),(R u30 Z1608 30)⟩,Z2664,Z3830⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4242,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z966 u84 84),Z5218,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1909,(R Z5866 u124 124),Z1909,Z1909⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z332 71),(R Z4546 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),Z5425,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u100 Z2068 100),(R Z6907 u28 28),(R u100 Z2068 100),(R u100 Z2068 100)⟩,Z3420⟩,⟨⟨(R u76 Z583 76),Z4934,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1385,(R (R Z5549 u106 106) u124 124),Z1385,Z1385⟩,⟨(R u57 Z2512 57),Z7581,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3689⟩,⟨⟨(R u71 Z740 71),Z5047,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1668 1),(R Z5721 u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2749,Z3866⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4360,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1053,Z5239,Z1053,Z1053⟩,⟨Z1952,(R Z6783 u28 28),Z1952,Z1952⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z366 71),(R Z4622 u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1210,Z5460,Z1210,Z1210⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7121,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3472⟩,⟨⟨Z629,Z4971,Z629,Z629⟩,⟨Z1484,(R Z5582 u124 124),Z1484,Z1484⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7641 u52 52),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3739⟩,⟨⟨(R u76 Z796 76),(R Z5088 u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1729,(R (R Z5755 u106 106) u107 107),Z1729,Z1729⟩,(R u126 Z2813 126),(R Z4083 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4150 u84 84) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z864,(R Z5123 u84 84),Z864,Z864⟩,⟨Z1803,(R (R Z5798 u107 107) u112 112),Z1803,Z1803⟩,(R u127 Z2860 127)⟩,⟨⟨Z294,Z4426,Z294,Z294⟩,⟨Z1106,(R Z5277 u107 107),Z1106,Z1106⟩,⟨(R u7 Z1987 7),(R Z6842 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3318⟩,⟨⟨Z440,Z4700,Z440,Z440⟩,⟨(R u121 Z1274 121),Z5503,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2334,Z7286,Z2334,Z2334⟩,Z3550⟩,⟨⟨(R u30 Z664 30),Z5008,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R Z1579 u63 63),(R (R Z5618 u107 107) u112 112),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2643,(R Z7756 u28 28),Z2643,Z2643⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4202,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z922,(R Z5179 u84 84),Z922,Z922⟩,⟨Z1888,(R Z5839 u112 112),Z1888,Z1888⟩,Z2916⟩,⟨⟨(R u71 Z319 71),Z4454,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1141 7),(R (R Z5296 u112 112) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2023 71),Z6888,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3373⟩,⟨⟨(R Z518 u12 12),(R (R Z4919 u84 84) u124 124),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1363 u28 28),Z5536,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2425 u63 63),(R (R Z7451 u28 28) u52 52),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3644⟩,⟨⟨(R u7 Z713 7),Z5030,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5638,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R u100 Z2698 100),Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4316,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z971,(R Z5225 u106 106),Z971,Z971⟩,⟨Z1920,(R Z6729 u52 52),Z1920,Z1920⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z336 7),(R Z4570 u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1182,(R Z5433 u106 106),Z1182,Z1182⟩,⟨(R Z2080 u112 112),(R Z6961 u28 28),(R Z2080 u112 112),(R Z2080 u112 112)⟩,Z3427⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z4955,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1390,(R (R Z5557 u107 107) u124 124),Z1390,Z1390⟩,⟨(R u57 Z2522 57),(R Z7589 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3707⟩,⟨⟨(R u71 Z748 71),(R Z5054 u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),(R Z5732 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2764,Z3899⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4377,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1064,Z5243,Z1064,Z1064⟩,⟨Z1957,(R Z6804 u52 52),Z1957,Z1957⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z370 71),Z4631,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1223,(R Z5469 u106 106),Z1223,Z1223⟩,⟨Z2206,Z7189,Z2206,Z2206⟩,Z3500⟩,⟨⟨Z637,Z4975,Z637,Z637⟩,⟨(R (R Z1496 u94 94) u125 125),Z5600,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2599,(R Z7690 u28 28),Z2599,Z2599⟩,Z3758⟩,⟨⟨Z811,(R Z5104 u84 84),Z811,Z811⟩,⟨(R Z1735 u36 36),(R Z5764 u106 106),(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2825,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4168 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z885 u26 26),(R (R Z5146 u84 84) u124 124),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R (R Z5805 u107 107) u124 124),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,(R u127 Z2868 127)⟩,⟨⟨(R u7 Z302 7),(R Z4432 u106 106),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1115,(R Z5282 u107 107),Z1115,Z1115⟩,⟨(R u7 Z1995 7),(R Z6847 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3326⟩,⟨⟨(R (R Z466 u12 12) u26 26),(R Z4714 u124 124),(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨(R u121 Z1280 121),(R Z5512 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2344 u125 125),(R (R Z7360 u28 28) u52 52),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3593⟩,⟨⟨Z685,(R (R Z5014 u106 106) u112 112),Z685,Z685⟩,⟨(R u127 Z1588 127),(R Z5622 u107 107),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2647,(R Z7832 u52 52),Z2647,Z2647⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4216 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z935,(R (R Z5190 u84 84) u124 124),Z935,Z935⟩,⟨Z1897,(R (R Z5850 u112 112) u124 124),Z1897,Z1897⟩,(R Z2925 u128 128)⟩,⟨⟨(R u71 Z324 71),(R Z4518 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1148 7),(R Z5308 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2044,Z6892,Z2044,Z2044⟩,Z3385⟩,⟨⟨(R Z545 u107 107),Z4926,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1369,(R Z5540 u124 124),Z1369,Z1369⟩,⟨(R u127 Z2443 127),(R Z7499 u52 52),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3651⟩,⟨⟨(R u7 Z720 7),(R Z5036 u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1649,Z5644,Z1649,Z1649⟩,Z2731,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4338,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z992 u28 28) u52 52),Z5229,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1925,Z6751,Z1925,Z1925⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z341 7),(R Z4578 u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1195,Z5437,Z1195,Z1195⟩,⟨(R u57 Z2095 57),(R Z6995 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3443⟩,⟨⟨(R u76 Z593 76),(R Z4959 u112 112),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u90 Z1421 90),(R Z5566 u112 112),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u121 Z2542 121),(R Z7594 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3713⟩,⟨⟨Z768,(R (R Z5063 u84 84) u106 106),Z768,Z768⟩,⟨(R u65 Z1700 65),Z5740,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2770 u125 125),(R Z4050 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4382 u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1073,(R Z5259 u107 107),Z1073,Z1073⟩,⟨Z1966,Z6815,Z1966,Z1966⟩,(R u126 Z3207 126)⟩,⟨⟨(R u1 Z392 1),(R Z4655 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1230 u84 84),(R Z5476 u107 107),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2295,Z7201,Z2295,Z2295⟩,Z3506⟩,⟨⟨Z647,(R Z4981 u106 106),Z647,Z647⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5604,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R Z2608 u122 122),(R Z7703 u52 52),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3763⟩,⟨⟨(R u1 Z825 1),(R (R Z5108 u84 84) u112 112),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1750 100),(R (R (R Z5772 u106 106) u112 112) u124 124),(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2831,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4131 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z847 65),(R (R Z5113 u84 84) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1787 u36 36),(R Z5783 u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R Z2850 u63 63)⟩,⟨⟨Z269,Z4402,Z269,Z269⟩,⟨(R u30 Z1078 30),(R Z5266 u124 124),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z1974,(R Z6829 u28 28),Z1974,Z1974⟩,(R u127 Z3257 127)⟩,⟨⟨(R u65 Z422 65),Z4675,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),Z5485,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7243,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3517⟩,⟨⟨Z653,Z4987,Z653,Z653⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5610 u106 106) u112 112),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2625,(R Z7721 u52 52),Z2625,Z2625⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4182 u84 84) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 Z907 90),(R (R Z5162 u84 84) u107 107),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5823,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 Z309 7),Z4445,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1127 u94 94),Z5288,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2012 71),(R Z6876 u52 52),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3351⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z4910 u84 84),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5517,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u126 Z2384 126),Z7420,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3611⟩,⟨⟨(R Z701 u94 94),(R (R Z5019 u106 106) u124 124),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u127 Z1595 127),Z5629,(R u127 Z1595 127),(R u127 Z1595 127)⟩,Z2661,Z3827⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4228 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z956,Z5214,Z956,Z956⟩,⟨Z1903,(R Z5858 u124 124),Z1903,Z1903⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z329 71),Z4538,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1165 71),(R Z5422 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u100 Z2057 100),Z6898,(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z3413⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z4931,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1379,(R Z5546 u106 106),Z1379,Z1379⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z7529 u28 28) u52 52),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3672⟩,⟨⟨(R u71 Z733 71),Z5043,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1659,(R Z5713 u106 106),Z1659,Z1659⟩,(R (R Z2743 u54 54) u61 61),Z3862⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4351,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1046,Z5236,Z1046,Z1046⟩,⟨(R (R Z1948 u46 46) u54 54),Z6768,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z363 71),(R Z4603 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1205,(R Z5454 u106 106),Z1205,Z1205⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z7058 u28 28),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3469⟩,⟨⟨Z621,Z4968,Z621,Z621⟩,⟨Z1458,Z5574,Z1458,Z1458⟩,⟨(R u121 Z2551 121),(R Z7621 u52 52),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3735⟩,⟨⟨(R u76 Z785 76),(R Z5069 u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1712,(R Z5748 u124 124),Z1712,Z1712⟩,(R u126 Z2807 126),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4138 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),(R Z5119 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1792 100),(R Z5793 u107 107),(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R u127 Z2856 127)⟩,⟨⟨Z290,Z4410,Z290,Z290⟩,⟨(R u30 Z1087 30),(R Z5273 u106 106),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u7 Z1981 7),(R Z6837 u52 52),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z430 65),Z4695,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5496,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2328,Z7272,Z2328,Z2328⟩,Z3528⟩,⟨⟨(R u30 Z658 30),(R Z5003 u107 107),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1559,(R Z5614 u106 106),Z1559,Z1559⟩,⟨(R Z2637 u52 52),(R Z7745 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4198,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z913 u84 84),(R (R Z5170 u84 84) u124 124),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u100 Z1867 100),Z5829,(R u100 Z1867 100),(R u100 Z1867 100)⟩,Z2910⟩,⟨⟨(R u7 Z316 7),Z4450,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1135 7),(R Z5293 u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2019 71),Z6885,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3357⟩,⟨⟨Z512,(R Z4916 u84 84),Z512,Z512⟩,⟨Z1353,(R Z5533 u107 107),Z1353,Z1353⟩,⟨Z2402,(R Z7442 u52 52),Z2402,Z2402⟩,Z3632⟩,⟨⟨Z705,(R Z5025 u107 107),Z705,Z705⟩,⟨(R u30 Z1609 30),(R Z5634 u112 112),(R u30 Z1609 30),(R u30 Z1609 30)⟩,Z2665,Z3831⟩⟩,⟨⟨⟨Z87,(R Z4246 u124 124),Z87,Z87⟩,⟨(R Z967 u84 84),Z5219,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1911,(R Z5869 u124 124),Z1911,Z1911⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z333 71),(R (R Z4554 u106 106) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1172 71),Z5427,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u100 Z2069 100),Z6910,(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z3422⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z4935 u124 124),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1387,(R Z5551 u107 107),Z1387,Z1387⟩,⟨(R u57 Z2516 57),Z7585,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3691⟩,⟨⟨(R u71 Z742 71),(R Z5049 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1672 1),Z5726,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2757,Z3868⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R Z4362 u124 124),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1054,(R Z5240 u112 112),Z1054,Z1054⟩,⟨Z1953,Z6788,Z1953,Z1953⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u71 Z367 71),Z4625,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1212,(R Z5462 u124 124),Z1212,Z1212⟩,⟨Z2200,(R Z7126 u52 52),Z2200,Z2200⟩,Z3489⟩,⟨⟨Z631,(R Z4972 u112 112),Z631,Z631⟩,⟨Z1485,(R Z5584 u124 124),Z1485,Z1485⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z7650 u28 28) u52 52),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3741⟩,⟨⟨Z798,(R (R Z5093 u84 84) u107 107),Z798,Z798⟩,⟨Z1730,(R (R Z5757 u106 106) u107 107),Z1730,Z1730⟩,(R u126 Z2815 126),(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4154 u84 84) u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z868,(R Z5124 u84 84),Z868,Z868⟩,⟨(R Z1817 u107 107),(R (R (R Z5800 u107 107) u112 112) u124 124),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u127 Z2862 127)⟩,⟨⟨Z295,(R Z4429 u106 106),Z295,Z295⟩,⟨Z1108,(R Z5279 u107 107),Z1108,Z1108⟩,⟨(R u7 Z1990 7),(R Z6843 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3319⟩,⟨⟨Z447,(R Z4702 u124 124),Z447,Z447⟩,⟨(R u121 Z1276 121),(R Z5506 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2336,(R Z7292 u52 52),Z2336,Z2336⟩,Z3572⟩,⟨⟨(R u30 Z669 30),(R Z5010 u124 124),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1580,(R Z5619 u107 107),Z1580,Z1580⟩,⟨Z2644,(R (R Z7757 u28 28) u52 52),Z2644,Z2644⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4203,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z924,(R (R Z5181 u84 84) u124 124),Z924,Z924⟩,⟨Z1893,(R (R Z5841 u112 112) u124 124),Z1893,Z1893⟩,Z2917⟩,⟨⟨(R u71 Z320 71),Z4455,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1143 7),Z5300,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2024,Z6889,Z2024,Z2024⟩,Z3375⟩,⟨⟨Z519,Z4922,Z519,Z519⟩,⟨(R Z1364 u28 28),Z5537,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2426 u63 63),Z7482,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3645⟩,⟨⟨(R u7 Z714 7),Z5031,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1637,Z5639,Z1637,Z1637⟩,(R u100 Z2704 100),Z3839⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4318,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z973,(R Z5226 u107 107),Z973,Z973⟩,⟨Z1922,Z6731,Z1922,Z1922⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z338 7),(R Z4571 u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1187,(R Z5434 u107 107),Z1187,Z1187⟩,⟨Z2083,(R Z6969 u52 52),Z2083,Z2083⟩,Z3428⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z4956 u106 106),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1391,Z5560,Z1391,Z1391⟩,⟨(R u121 Z2535 121),(R Z7590 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3708⟩,⟨⟨(R u71 Z749 71),(R Z5059 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1694 65),(R Z5734 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2766 u125 125),(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4378,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1067,Z5244,Z1067,Z1067⟩,⟨Z1959,Z6807,Z1959,Z1959⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z386,(R Z4642 u124 124),Z386,Z386⟩,⟨Z1224,(R (R Z5471 u106 106) u124 124),Z1224,Z1224⟩,⟨Z2207,Z7191,Z2207,Z2207⟩,Z3501⟩,⟨⟨Z641,Z4976,Z641,Z641⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5601 u112 112),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2602,(R Z7691 u28 28),Z2602,Z2602⟩,Z3759⟩,⟨⟨(R u1 Z814 1),(R (R Z5105 u84 84) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1739 100),(R (R Z5766 u106 106) u124 124),(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2826,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4172 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z887,(R (R (R Z5150 u84 84) u106 106) u112 112),Z887,Z887⟩,⟨(R u100 Z1850 100),(R (R Z5809 u107 107) u124 124),(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R u127 Z2869 127)⟩,⟨⟨(R u7 Z304 7),(R Z4434 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1121,(R (R Z5283 u107 107) u124 124),Z1121,Z1121⟩,⟨(R u7 Z1996 7),(R Z6854 u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3328⟩,⟨⟨(R u76 Z467 76),(R Z4722 u124 124),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u90 Z1316 90),Z5513,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2345 u125 125),(R Z7401 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3596⟩,⟨⟨Z687,(R Z5015 u106 106),Z687,Z687⟩,⟨(R u127 Z1589 127),(R (R Z5623 u107 107) u124 124),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2648,(R Z7840 u52 52),Z2648,Z2648⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4218 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z938,Z5208,Z938,Z938⟩,⟨Z1898,Z5853,Z1898,Z1898⟩,(R Z2926 u128 128)⟩,⟨⟨(R u71 Z325 71),Z4522,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1149 7),(R Z5310 u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2050,Z6893,Z2050,Z2050⟩,Z3386⟩,⟨⟨(R u76 Z573 76),(R Z4927 u106 106),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1372,(R (R Z5542 u106 106) u107 107),Z1372,Z1372⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z7512 u28 28),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3661⟩,⟨⟨(R u7 Z722 7),(R Z5037 u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5645 u124 124),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,Z2735,Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4342 u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z994 u28 28) u52 52),Z5230,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1928,Z6753,Z1928,Z1928⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u7 Z342 7),(R (R Z4582 u106 106) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1197,Z5438,Z1197,Z1197⟩,⟨(R u57 Z2099 57),(R Z6998 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3445⟩,⟨⟨Z599,Z4960,Z599,Z599⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5568 u112 112),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u121 Z2544 121),(R (R Z7595 u28 28) u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3716⟩,⟨⟨Z774,(R (R Z5064 u84 84) u107 107),Z774,Z774⟩,⟨(R u65 Z1701 65),(R Z5741 u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2771 u125 125),Z4054⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4386 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1074,Z5260,Z1074,Z1074⟩,⟨Z1968,(R Z6816 u52 52),Z1968,Z1968⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R u1 Z398 1),(R Z4658 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1231 u84 84),(R Z5477 u107 107),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2310,Z7216,Z2310,Z2310⟩,Z3509⟩,⟨⟨Z649,(R Z4982 u107 107),Z649,Z649⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5605,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R Z2610 u122 122),Z7705,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3775⟩,⟨⟨(R u1 Z827 1),(R Z5109 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1754 100),(R Z5775 u106 106),(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2832,Z4106⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24929 ok24929)
