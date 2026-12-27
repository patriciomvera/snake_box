import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s39025 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3227927) (lf 7969876249829001691198) (lf 155653)) (node (lf 55528894341157) (lf 1026932871938015256) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624713411) (lf 8412670162993851039802) (lf 13624713411) (lf 13624713411)) (node (lf 123710025179345) (lf 7969741112153366380552) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 112709673787525) (lf 3244383) (lf 112709673787525) (lf 112709673787525)) (node (lf 128104447385737) (lf 7822257242551085383708) (lf 128104447385737) (lf 128104447385737)) (node (lf 12175202411205714526218) (lf 8412724216084984234060) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 9076870068535266394310) (lf 8191048000041778364428) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7748434236364146507923) (lf 125353386082328) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11745452199) (lf 7822338313941447966760) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192781) (lf 9371999957110039068772) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856929871) (lf 7453232285785140805654) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 87971467575436) (lf 837755296490422296) (lf 87971467575436) (lf 87971467575436)) (node (lf 532521) (lf 837768494790950964) (lf 532521) (lf 532521)) (node (lf 66526963769431) (lf 1103489673596534846) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023651) (lf 8560262115688654241824) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1597587) (lf 3309863) (lf 8781695118660283990078) (lf 1597587)) (node (lf 125906229436549) (lf 1080981565829988376) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907840311491) (lf 9371999934020294885434) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789603) (lf 8781505937789120135176) (lf 15369789603) (lf 15369789603))) (node (node (lf 385055) (lf 3424615) (lf 385055) (lf 385055)) (node (lf 102815948431523) (lf 8412634117704157593628) (lf 102815948431523) (lf 102815948431523)) (node (lf 1679437) (lf 8412679184486756958292) (lf 1679437) (lf 1679437)) (node (lf 7584161893) (lf 7969849200743446724620) (lf 7584161893) (lf 7584161893))) (node (node (lf 954862087519248530) (lf 1080956277062172679) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 106114751783085) (lf 8855446054063609479208) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430150867) (lf 1103478674856214536) (lf 14430150867) (lf 14430150867)) (node (lf 132507192058063) (lf 7453340372176197894166) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12819112095) (lf 918826688060915736) (lf 12819112095) (lf 12819112095)) (node (lf 1414164371814629418) (lf 8855355988668131672116) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123159866687700) (lf 7674476113383164837896) (lf 123159866687700) (lf 123159866687700)) (node (lf 8523800663) (lf 7010528451209908797478) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 11074117765) (lf 3375413) (lf 8560226109981379395658) (lf 11074117765)) (node (lf 1035920284480454790) (lf 1080992560946429976) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 127008023044291) (lf 954868682172563520) (lf 127008023044291) (lf 127008023044291)) (node (lf 130307766132901) (lf 8781695088973470040072) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1140957193) (lf 3482023) (lf 1140957193) (lf 1140957193)) (node (lf 1351106279510458404) (lf 1026906485001322524) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 130305886822541) (lf 1035944470581657684) (lf 130305886822541) (lf 130305886822541)) (node (lf 131957033566376) (lf 6125012668180596998164) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 5972893719) (lf 1035930175722176523) (lf 5972893719) (lf 5972893719)) (node (lf 8855301943827497320616) (lf 7084387488397454164012) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 119311307415701) (lf 1103489670777962516) (lf 119311307415701) (lf 119311307415701)) (node (lf 9372022478413690945710) (lf 8560226081394077073430) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 87046201075363972785569808) (lf 1144008871808172056) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 69823350956063) (lf 8486511179185817124916) (lf 69823350956063) (lf 69823350956063)) (node (lf 696397) (lf 7010438362724686807048) (lf 696397) (lf 696397)) (node (lf 1720444884563640382) (lf 7969930279830390702118) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 92918464454789) (lf 3227975) (lf 92918464454789) (lf 92918464454789)) (node (lf 57727649128485) (lf 8633850931400998748188) (lf 57727649128485) (lf 57727649128485)) (node (lf 7047012361) (lf 1035933475465379904) (lf 7047012361) (lf 7047012361)) (node (lf 131407277777123) (lf 8781316788803793485836) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 11879587985) (lf 3383707) (lf 11879587985) (lf 11879587985)) (node (lf 1062946280693858444) (lf 8264952085320225423400) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449862223) (lf 1026943868396666976) (lf 7449862223) (lf 7449862223)) (node (lf 1062978719843958954) (lf 7010456384819777716246) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 12550660251) (lf 123154362990688) (lf 12550660251) (lf 12550660251)) (node (lf 99517816152213) (lf 918828890037256236) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441649815) (lf 1103478676735262756) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507057856689) (lf 7969930273233320935450) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 2885984291) (lf 1026922976333217816) (lf 2885984291) (lf 2885984291)) (node (lf 4362592305) (lf 1144013269855305780) (lf 4362592305) (lf 4362592305)) (node (lf 123710025162911) (lf 8560009900915381501960) (lf 123710025162911) (lf 123710025162911)) (node (lf 3211529) (lf 8560289142783976652842) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 286739) (lf 3326235) (lf 7674737351848366751806) (lf 286739)) (node (lf 99517145063587) (lf 1144026463994478616) (lf 99517145063587) (lf 99517145063587)) (node (lf 14161600707) (lf 9371900854828492554298) (lf 14161600707) (lf 14161600707)) (node (lf 123709958062288) (lf 7969759126551875895304) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 112710479093893) (lf 3408225) (lf 112710479093893) (lf 112710479093893)) (node (lf 8560081976655523119240) (lf 9371783744745506291740) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12175328513094792527882) (lf 9371954907919625748556) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9076870068535266164902) (lf 7969714092754625363980) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 46732801155093) (lf 131950455947288) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452263) (lf 8855355982071061905448) (lf 16040452263) (lf 16040452263)) (node (lf 132506252353743) (lf 8855491124144743727206) (lf 132506252353743) (lf 132506252353743)) (node (lf 61030076833839) (lf 8781397859094644441110) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 2214846491) (lf 963856087935844376) (lf 2214846491) (lf 2214846491)) (node (lf 991273) (lf 8265006135112823734324) (lf 991273) (lf 991273)) (node (lf 66526426882073) (lf 1103509465208782916) (lf 66526426882073) (lf 66526426882073)) (node (lf 1859763) (lf 8560036937906308562980) (lf 1859763) (lf 1859763)))) (node (node (node (lf 872488965) (lf 3309867) (lf 7969903274725300846660) (lf 872488965)) (node (lf 8412526037914533249156) (lf 1035951066443415576) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125907840311429) (lf 8265060184905422045248) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772442819) (lf 7969876220142187741192) (lf 15772442819) (lf 15772442819))) (node (node (lf 1187975) (lf 3441003) (lf 1187975) (lf 1187975)) (node (lf 129204361715875) (lf 8265096193911231774748) (lf 129204361715875) (lf 129204361715875)) (node (lf 44535388872717) (lf 8412724220483030745172) (lf 44535388872717) (lf 44535388872717)) (node (lf 7047258153) (lf 8560172032700990390284) (lf 7047258153) (lf 7047258153))) (node (node (lf 5838675991) (lf 954857688062918700) (lf 5838675991) (lf 5838675991)) (node (lf 132504104607919) (lf 8855464068462118993960) (lf 132504104607919) (lf 132504104607919)) (node (lf 1761491) (lf 1103492968507588616) (lf 1761491) (lf 1761491)) (node (lf 140203773485287) (lf 8560145016600784257046) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14966579355) (lf 1026913080728420376) (lf 14966579355) (lf 14966579355)) (node (lf 105015911276715) (lf 8265096207105371308084) (lf 105015911276715) (lf 105015911276715)) (node (lf 15034163412) (lf 5903624711100845686792) (lf 15034163412) (lf 15034163412)) (node (lf 974935) (lf 7305766428382346068006) (lf 974935) (lf 974935)))) (node (node (node (lf 13221798021) (lf 3522869) (lf 8560262142076933308496) (lf 13221798021)) (node (lf 26940786663461) (lf 1144046255204073496) (lf 26940786663461) (lf 26940786663461)) (node (lf 1035945575395639430) (lf 963875881427320896) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9003074085041039229092) (lf 6051198665889813790732) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 3288473609) (lf 3252619) (lf 3288473609) (lf 3288473609)) (node (lf 97318390292645) (lf 1053928082765594652) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062962225558880396) (lf 9371999948313946046548) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1630363545429098538) (lf 7010483405318030360596) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 5972893717) (lf 105562176946240) (lf 5972893717) (lf 5972893717)) (node (lf 8855301943827363070096) (lf 7822284272944942678060) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1098995421161226388) (lf 1103469879702585366) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 62129856716849) (lf 8781695096670051434518) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 106113677893777) (lf 963869282075574296) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691405471) (lf 9371954894725486215220) (lf 106115691405471) (lf 106115691405471)) (node (lf 1826911) (lf 7674521149379438624776) (lf 1826911) (lf 1826911)) (node (lf 140204310388927) (lf 7305703380186586021930) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 92368171745412) (lf 3457353) (lf 92368171745412) (lf 92368171745412)) (node (lf 3288670217) (lf 6862999529118679597084) (lf 3288670217) (lf 3288670217)) (node (lf 7047159877) (lf 1080969471739166784) (lf 7047159877) (lf 7047159877)) (node (lf 131407277777095) (lf 6493929530858903093260) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1204243) (lf 3539327) (lf 1204243) (lf 1204243)) (node (lf 4228259887) (lf 9371756729744811786280) (lf 4228259887) (lf 4228259887)) (node (lf 16040730831) (lf 1035951067651424352) (lf 16040730831) (lf 16040730831)) (node (lf 15906726093) (lf 7674566193072293806102) (lf 15906726093) (lf 15906726093))) (node (node (lf 18143888236565) (lf 125353386246244) (lf 18143888236565) (lf 18143888236565)) (node (lf 134152566636692) (lf 954857687056285740) (lf 134152566636692) (lf 134152566636692)) (node (lf 122609976533143) (lf 1103500666968145956) (lf 122609976533143) (lf 122609976533143)) (node (lf 1085498367919587504) (lf 7231979448788838760480) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12013838499) (lf 954868679756480536) (lf 12013838499) (lf 12013838499)) (node (lf 1441187619047604256) (lf 8412580091001303466042) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 17114587351) (lf 7231862342004387381256) (lf 17114587351) (lf 17114587351)) (node (lf 3326217) (lf 7674728336952530599984) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1106053) (lf 3277089) (lf 7674755366246876266558) (lf 1106053)) (node (lf 99517413531813) (lf 1035944469373550616) (lf 99517413531813) (lf 99517413531813)) (node (lf 8338874188302428700867) (lf 9371954898024021098554) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709555343520) (lf 7674638242969750470664) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 918820095555379332) (lf 3375461) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1400875) (lf 8412580074508629049372) (lf 1400875) (lf 1400875)) (node (lf 13758980291) (lf 9371972922318135263308) (lf 13758980291) (lf 13758980291)) (node (lf 66527500755045) (lf 7453250294686092181516) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 117108525670547) (lf 864776899422322716) (lf 117108525670547) (lf 117108525670547)) (node (lf 62126769446957) (lf 8412670153098246389800) (lf 62126769446957) (lf 62126769446957)) (node (lf 132506252353681) (lf 1080992561483350122) (lf 132506252353681) (lf 132506252353681)) (node (lf 110621361578709332567638062) (lf 7969759134248457289750) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 2080595991) (lf 1053928081825431576) (lf 2080595991) (lf 2080595991)) (node (lf 8120705077) (lf 864790092555223092) (lf 8120705077) (lf 8120705077)) (node (lf 5973385241) (lf 1103500669920936016) (lf 5973385241) (lf 5973385241)) (node (lf 2007253) (lf 8560081973902582349860) (lf 2007253) (lf 2007253)))) (node (node (node (lf 1409392645) (lf 3440941) (lf 8560262135479863541828) (lf 1409392645)) (node (lf 6912598055) (lf 1144037459110920216) (lf 6912598055) (lf 6912598055)) (node (lf 1026932878448541828) (lf 918839885153534016) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 57731139018789) (lf 8560181037701221892104) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1302663) (lf 3260783) (lf 1302663) (lf 1302663)) (node (lf 1053944579064430763) (lf 954848890963263516) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 130306155323595) (lf 9371954912317672259668) (lf 130306155323595) (lf 130306155323595)) (node (lf 132506789404901) (lf 8560262104693537964044) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 117657878806662) (lf 954862086109429812) (lf 117657878806662) (lf 117657878806662)) (node (lf 106114751766673) (lf 1080956277599633448) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728659) (lf 1103463281961631756) (lf 1728659) (lf 1728659)) (node (lf 140203773485231) (lf 7674728322658879438870) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1318945) (lf 92367030124568) (lf 1318945) (lf 1318945)) (node (lf 104466155454618) (lf 8855392017465150701620) (lf 104466155454618) (lf 104466155454618)) (node (lf 14899888330) (lf 7674512142180183867400) (lf 14899888330) (lf 14899888330)) (node (lf 139654554501334) (lf 8781505954281794551846) (lf 139654554501334) (lf 139654554501334)))) (node (node (node (lf 581639) (lf 3473723) (lf 8781695136252470034526) (lf 581639)) (node (lf 3288670247) (lf 7084306414808068325404) (lf 3288670247) (lf 3288670247)) (node (lf 5973270597) (lf 8855446067257749012544) (lf 5973270597) (lf 5973270597)) (node (lf 1892455) (lf 7010429357724455305228) (lf 1892455) (lf 1892455))) (node (node (lf 5436219409) (lf 3449251) (lf 5436219409) (lf 5436219409)) (node (lf 97318390243469) (lf 7527046293573482151976) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465223) (lf 8412724221582542372950) (lf 5436465223) (lf 5436465223)) (node (lf 130307900137643) (lf 7305793440084505690132) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1269787) (lf 1026937272333533268) (lf 1269787) (lf 1269787)) (node (lf 483379) (lf 8633941012189639344172) (lf 483379) (lf 483379)) (node (lf 52232641372183) (lf 1103478676466827296) (lf 52232641372183) (lf 52232641372183)) (node (lf 1657386792259289136) (lf 8560009910810986151962) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 864779649745649808) (lf 1053941275965161496) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 140200551866543) (lf 1026919679140855860) (lf 140200551866543) (lf 140200551866543)) (node (lf 105785658228184424395685918) (lf 6125012661583527231496) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 140204243271870) (lf 7969849217236121141290) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 221195) (lf 3260747) (lf 221195) (lf 221195)) (node (lf 97318121824421) (lf 8264952078723155656732) (lf 97318121824421) (lf 97318121824421)) (node (lf 5973352457) (lf 8265096220299510841420) (lf 5973352457) (lf 5973352457)) (node (lf 128108608413863) (lf 7674521151578461880332) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10403094675) (lf 94567060045848) (lf 10403094675) (lf 10403094675)) (node (lf 7449468971) (lf 8633913988392851816488) (lf 7449468971) (lf 7449468971)) (node (lf 14966972615) (lf 9371999954911015813216) (lf 14966972615) (lf 14966972615)) (node (lf 16175177901) (lf 6272631657866327261206) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214830101) (lf 126452897874022) (lf 2214830101) (lf 2214830101)) (node (lf 516119) (lf 1008900882584829996) (lf 516119) (lf 516119)) (node (lf 9076770979996205891734) (lf 1103489671985922086) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 974947) (lf 8560145022098342395936) (lf 974947) (lf 974947))) (node (node (lf 15235080355) (lf 1035933474257109016) (lf 15235080355) (lf 15235080355)) (node (lf 12953567392) (lf 864793391090106426) (lf 12953567392) (lf 12953567392)) (node (lf 140202699579599) (lf 8560027915313891016712) (lf 140202699579599) (lf 140202699579599)) (node (lf 3162383) (lf 7969930285327948841008) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204359) (lf 3162407) (lf 8560226103384309628990) (lf 1204359)) (node (lf 125906229469349) (lf 1144030862041055256) (lf 125906229469349) (lf 125906229469349)) (node (lf 6778626117) (lf 8855473085556978401338) (lf 6778626117) (lf 6778626117)) (node (lf 7181492323) (lf 7305766411889671651336) (lf 7181492323) (lf 7181492323))) (node (node (lf 385041) (lf 3506533) (lf 385041) (lf 385041)) (node (lf 90068884532267569981440010) (lf 864776898415689756) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129206509461699) (lf 9371999943915899535436) (lf 129206509461699) (lf 129206509461699)) (node (lf 7584161895) (lf 7674638245168773726220) (lf 7584161895) (lf 7584161895))) (node (node (lf 117110136348821) (lf 85770967646236) (lf 117110136348821) (lf 117110136348821)) (node (lf 91882494649641645491191824) (lf 9371900844932887904296) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1080987069898670224) (lf 1103469878763061256) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 140203907735787) (lf 7969786155846221561878) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 6375596055) (lf 774711497837576216) (lf 6375596055) (lf 6375596055)) (node (lf 8120705049) (lf 8265060178308352278580) (lf 8120705049) (lf 8120705049)) (node (lf 66526963769369) (lf 6272523563778688778248) (lf 66526963769369) (lf 66526963769369)) (node (lf 8121147495) (lf 7969876235535350530084) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 10000343173) (lf 3211569) (lf 8560226107782356140102) (lf 10000343173)) (node (lf 127005338443943) (lf 125352379449368) (lf 127005338443943) (lf 127005338443943)) (node (lf 6912925767) (lf 8412670166292385923136) (lf 6912925767) (lf 6912925767)) (node (lf 1603336999258325028) (lf 8560226073697495678984) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1695903) (lf 3375473) (lf 1695903) (lf 1695903)) (node (lf 26941055131685) (lf 8412724189696705167388) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886871693) (lf 1026937271326900308) (lf 130305886871693) (lf 130305886871693)) (node (lf 131957033582820) (lf 7305586274501646270484) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1677910037) (lf 1035926877187244043) (lf 1677910037) (lf 1677910037)) (node (lf 132504104607913) (lf 8264952087519248678956) (lf 132504104607913) (lf 132504104607913)) (node (lf 5704818709) (lf 1103512759985618956) (lf 5704818709) (lf 5704818709)) (node (lf 9372026984762366017710) (lf 7969885235038023893014) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 53330676293657) (lf 954857684640038936) (lf 53330676293657) (lf 53330676293657)) (node (lf 1564735) (lf 8855401024664405458996) (lf 1564735) (lf 1564735)) (node (lf 122059885199514) (lf 5903633718300100444168) (lf 122059885199514) (lf 122059885199514)) (node (lf 1999084) (lf 8560172046994641551398) (lf 1999084) (lf 1999084)))) (node (node (node (lf 1630343) (lf 3522881) (lf 1630343) (lf 1630343)) (node (lf 7046766631) (lf 6862963500321660567580) (lf 7046766631) (lf 7046766631)) (node (lf 7047094343) (lf 8855464081656258527296) (lf 7047094343) (lf 7047094343)) (node (lf 61029808136231) (lf 7674512144379207122956) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 14026940557) (lf 3187075) (lf 14026940557) (lf 14026940557)) (node (lf 792728653582860428) (lf 774711502937882664) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989323) (lf 1080981566367072342) (lf 6375989323) (lf 6375989323)) (node (lf 129207851638955) (lf 7969885233938512265236) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10671595675) (lf 1144030862645379156) (lf 10671595675) (lf 10671595675)) (node (lf 12550824099) (lf 7822338316140471222316) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881991) (lf 1103509462792863776) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507192074449) (lf 8560145018799807512602) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1008911880453079184) (lf 864793387331960856) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1144019871287689374) (lf 1053941276905127988) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 17114603743) (lf 7231844327605877866504) (lf 17114603743) (lf 17114603743)) (node (lf 3227907) (lf 8560172049193664806954) (lf 3227907) (lf 3227907)))) (node (node (node (lf 42334217805837) (lf 3391829) (lf 42334217805837) (lf 42334217805837)) (node (lf 128104984289447) (lf 8855247889082935050268) (lf 128104984289447) (lf 128104984289447)) (node (lf 12101532535097922191368) (lf 954875279242330188) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 135805726941383) (lf 7010456379322219577356) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 12013723795) (lf 112159246352408) (lf 12013723795) (lf 12013723795)) (node (lf 11879702699) (lf 8412580081105698816040) (lf 11879702699) (lf 11879702699)) (node (lf 1712209) (lf 8855473108646722584676) (lf 1712209) (lf 1712209)) (node (lf 8855504637150434525356) (lf 8560027923010472411158) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 86322065875085) (lf 131950456012912) (lf 86322065875085) (lf 86322065875085)) (node (lf 532533) (lf 8855491092258906521644) (lf 532533) (lf 532533)) (node (lf 5973401685) (lf 1103489672657010736) (lf 5973401685) (lf 5973401685)) (node (lf 2023669) (lf 8560199065293870940192) (lf 2023669) (lf 2023669))) (node (node (lf 1351717) (lf 1144019866924613656) (lf 1351717) (lf 1351717)) (node (lf 4765294659) (lf 8855355991966666555450) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018337) (lf 7231871349203642138632) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293455) (lf 8781623053369664536624) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 286725) (lf 3277079) (lf 8191237178713918963774) (lf 286725)) (node (lf 88253503491431971867082756) (lf 1053954470104891416) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161584323) (lf 8634031091878768312378) (lf 14161584323) (lf 14161584323)) (node (lf 123710025179297) (lf 8560036922513145774088) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 95118293082253) (lf 3277151) (lf 95118293082253) (lf 95118293082253)) (node (lf 128104984289417) (lf 8264979100320919928860) (lf 128104984289417) (lf 128104984289417)) (node (lf 99740291179273090748661770) (lf 8634085144969901506636) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9076870068535266394278) (lf 6125039685380314759180) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1220629) (lf 126452897726488) (lf 1220629) (lf 1220629)) (node (lf 12819226795) (lf 8265060171711282511912) (lf 12819226795) (lf 12819226795)) (node (lf 7584096337) (lf 1080989262948466788) (lf 7584096337) (lf 7584096337)) (node (lf 69826572574823) (lf 7674593214670058078230) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 86321998758028) (lf 864776894657298456) (lf 86321998758028) (lf 86321998758028)) (node (lf 532505) (lf 7527136372163099492404) (lf 532505) (lf 532505)) (node (lf 53332287348761) (lf 1103490773108179006) (lf 53332287348761) (lf 53332287348761)) (node (lf 2023635) (lf 6494001601647080685604) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1597603) (lf 3326247) (lf 7674737355146901635140) (lf 1597603)) (node (lf 6641602578041397330052) (lf 117655797940248) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125908377182403) (lf 1144016568390189114) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772475619) (lf 7305793433487435923464) (lf 15772475619) (lf 15772475619))) (node (node (lf 647199) (lf 3457383) (lf 647199) (lf 647199)) (node (lf 129204227498147) (lf 8633995046589074866204) (lf 129204227498147) (lf 129204227498147)) (node (lf 44535388921925) (lf 8634040113371674230868) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129454227497) (lf 8560145011103226118156) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 954862087049461892) (lf 1080956277062172683) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 132503030849709) (lf 1008898683561574440) (lf 132503030849709) (lf 132503030849709)) (node (lf 1745107) (lf 1103486371437723656) (lf 1745107) (lf 1745107)) (node (lf 132507192058031) (lf 7674701301061115166742) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14966595743) (lf 954855485616750616) (lf 14966595743) (lf 14966595743)) (node (lf 1414164371814629402) (lf 918833288083767348) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123159866687700) (lf 7969624018563054534664) (lf 123159866687700) (lf 123159866687700)) (node (lf 1040503) (lf 8560054953404329705510) (lf 1040503) (lf 1040503)))) (node (node (node (lf 13221601413) (lf 3391797) (lf 8560262138778398425162) (lf 13221601413)) (node (lf 1035923583082487942) (lf 128650914381848) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 127008023109831) (lf 9371900858127027437632) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108474179749) (lf 5534689831825006821388) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 2214731789) (lf 3359091) (lf 2214731789) (lf 2214731789)) (node (lf 1351106279510458380) (lf 8634112140179386712092) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1062963875027697860) (lf 9371981933915436531796) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1925227) (lf 7010456383720266088468) (lf 1925227) (lf 1925227))) (node (node (lf 18143619751945) (lf 954868683179196480) (lf 18143619751945) (lf 18143619751945)) (node (lf 8855234388183685070992) (lf 7527109346167288709164) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1098997070630109380) (lf 1103490770289606676) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1974385) (lf 8781587010278994346006) (lf 1974385) (lf 1974385))) (node (node (lf 106113677910173) (lf 864790088797028376) (lf 106113677910173) (lf 106113677910173)) (node (lf 4228341791) (lf 8634085131775761973300) (lf 4228341791) (lf 4228341791)) (node (lf 696349) (lf 7231799291609604079624) (lf 696349) (lf 696349)) (node (lf 1720444884563509310) (lf 8560226090190170095654) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 756683911430455428) (lf 3260743) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 2751766537) (lf 8855211860285916020764) (lf 2751766537) (lf 2751766537)) (node (lf 5973352517) (lf 9371981922920320254016) (lf 5973352517) (lf 5973352517)) (node (lf 128108608643271) (lf 5682272791614206427148) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 14027071633) (lf 3408255) (lf 14027071633) (lf 14027071633)) (node (lf 1433647) (lf 8412526037910170271784) (lf 1433647) (lf 1433647)) (node (lf 14027448523) (lf 9371972933313251541088) (lf 14027448523) (lf 14027448523)) (node (lf 1071985919098699946) (lf 8191048005539336503318) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 12550627475) (lf 1035953267681312868) (lf 12550627475) (lf 12550627475)) (node (lf 134152566751396) (lf 9371864818334892130348) (lf 134152566751396) (lf 134152566751396)) (node (lf 122609976631495) (lf 1103490771363348516) (lf 122609976631495) (lf 122609976631495)) (node (lf 132507057660081) (lf 7674638256163890004000) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2886000675) (lf 102262634922008) (lf 2886000675) (lf 2886000675)) (node (lf 4362592289) (lf 7527136375461634375738) (lf 4362592289) (lf 4362592289)) (node (lf 140202833862863) (lf 6125057697579801018376) (lf 140202833862863) (lf 140202833862863)) (node (lf 3227913) (lf 8781695107665167712298) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548883) (lf 3178785) (lf 7969885257028256448574) (lf 548883)) (node (lf 125905424130211) (lf 963886874261880856) (lf 125905424130211) (lf 125905424130211)) (node (lf 15235342531) (lf 8412724206189379584058) (lf 15235342531) (lf 15235342531)) (node (lf 123709958062240) (lf 8560054936911655288840) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 112711552835717) (lf 3473761) (lf 112711552835717) (lf 112711552835717)) (node (lf 1044928033423917192) (lf 7527136358968959959068) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 113813212455107) (lf 8634103159368411021388) (lf 113813212455107) (lf 113813212455107)) (node (lf 9076870067985174806694) (lf 8560009903114404757516) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 46732801187861) (lf 9060679704) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040583343) (lf 918826691014000680) (lf 16040583343) (lf 16040583343)) (node (lf 132506252353741) (lf 1053968764695822438) (lf 132506252353741) (lf 132506252353741)) (node (lf 69826438324303) (lf 6494019608349008805910) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 2214846487) (lf 1008892084880637976) (lf 2214846487) (lf 2214846487)) (node (lf 991257) (lf 8412580087702768582708) (lf 991257) (lf 991257)) (node (lf 6510288981) (lf 1103512763743715396) (lf 6510288981) (lf 6510288981)) (node (lf 1728691) (lf 7969759141945038684196) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1409359877) (lf 3326251) (lf 8560199085085080240196) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 1053965465221333016) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377182341) (lf 8412634137495366893632) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772442787) (lf 8560172030501967134728) (lf 15772442787) (lf 15772442787))) (node (node (lf 1302673) (lf 3457387) (lf 1302673) (lf 1302673)) (node (lf 129205167022243) (lf 8412670146501176623132) (lf 129205167022243) (lf 129205167022243)) (node (lf 5167947789) (lf 8634085149367948017748) (lf 5167947789) (lf 5167947789)) (node (lf 8121098345) (lf 7969885229540465754124) (lf 8121098345) (lf 8121098345))) (node (node (lf 84023517438318590189256710) (lf 1035922479140667403) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106114751766697) (lf 1026913082071089192) (lf 106114751766697) (lf 106114751766697)) (node (lf 14430134467) (lf 1103496267042521096) (lf 14430134467) (lf 14430134467)) (node (lf 131407411994831) (lf 8781505945485701529622) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 12819095703) (lf 1035920280117379096) (lf 12819095703) (lf 12819095703)) (node (lf 105015911276699) (lf 8412670159695316156468) (lf 105015911276699) (lf 105015911276699)) (node (lf 14967005339) (lf 7010429355525432049672) (lf 14967005339) (lf 14967005339)) (node (lf 17114783975) (lf 7453340380972290916390) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 73735) (lf 3359035) (lf 8781623070961850581072) (lf 73735)) (node (lf 2751782949) (lf 139646433427480) (lf 2751782949) (lf 2751782949)) (node (lf 1035945575865442438) (lf 8412724209487914467392) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 9003056068993060733092) (lf 6124985642184786214924) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 5435957257) (lf 3375481) (lf 5435957257) (lf 5435957257)) (node (lf 97318390292621) (lf 9371999917527620468764) (lf 97318390292621) (lf 97318390292621)) (node (lf 1062963875027648652) (lf 1080980466855444564) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1630363545428901930) (lf 7453205263087864905748) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 2214797321) (lf 1035940071326973963) (lf 2214797321) (lf 2214797321)) (node (lf 1466419) (lf 8265006130714777223212) (lf 1466419) (lf 1466419)) (node (lf 1098997070629994644) (lf 1103486372377247766) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 62129454063665) (lf 6125039693076896153626) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 123705863938193) (lf 1008905279020367896) (lf 123705863938193) (lf 123705863938193)) (node (lf 140200686117051) (lf 8486529193584326639668) (lf 140200686117051) (lf 140200686117051)) (node (lf 69825498701911) (lf 7969669054559328321544) (lf 69825498701911) (lf 69825498701911)) (node (lf 140204310257855) (lf 7969786166841337839658) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 92368641532038) (lf 3490121) (lf 92368641532038) (lf 92368641532038)) (node (lf 7046832169) (lf 7084360458003596869660) (lf 7046832169) (lf 7046832169)) (node (lf 5973254153) (lf 9372026958916594040896) (lf 5973254153) (lf 5973254153)) (node (lf 131407277777063) (lf 7231799293808627335180) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1543675923) (lf 126452897726475) (lf 1543675923) (lf 1543675923)) (node (lf 7449485359) (lf 7084387486198430908456) (lf 7449485359) (lf 7449485359)) (node (lf 13893198023) (lf 9371981940512506298464) (lf 13893198023) (lf 13893198023)) (node (lf 15906726061) (lf 7969714098252183502870) (lf 15906726061) (lf 15906726061))) (node (node (lf 18143888236557) (lf 1053968763756265483) (lf 18143888236557) (lf 18143888236557)) (node (lf 516147) (lf 9371900847131911159852) (lf 516147) (lf 516147)) (node (lf 9076798002144061571270) (lf 1103512761596231716) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1085498367919390896) (lf 7305766425083811184672) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 15235063971) (lf 963875879145439256) (lf 15235063971) (lf 15235063971)) (node (lf 106115691323553) (lf 8486367067296275890234) (lf 106115691323553) (lf 106115691323553)) (node (lf 14967038111) (lf 7305649318299359805448) (lf 14967038111) (lf 14967038111)) (node (lf 3178765) (lf 7969876242132420296752) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204357) (lf 3293473) (lf 7969903271426765963326) (lf 1204357)) (node (lf 95119098552453) (lf 1053958868151468056) (lf 95119098552453) (lf 95119098552453)) (node (lf 1613893) (lf 8855464078357723643962) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 7969786148149640167432) (lf 1859683) (lf 1859683))) (node (node (lf 918828891648401540) (lf 3391845) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 58827831877675) (lf 8486367050803601473564) (lf 58827831877675) (lf 58827831877675)) (node (lf 129206375243971) (lf 8855473095452583051340) (lf 129206375243971) (lf 129206375243971)) (node (lf 7047274597) (lf 7674611223571009454092) (lf 7047274597) (lf 7047274597))) (node (node (lf 117110136283283) (lf 954848891969896476) (lf 117110136283283) (lf 117110136283283)) (node (lf 62125695672337) (lf 8486457129393218813992) (lf 62125695672337) (lf 62125695672337)) (node (lf 1080987069898670284) (lf 1144042956669255786) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 110621361578709332299202606) (lf 8560054944608236683286) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 4228112411) (lf 1080949679992307736) (lf 4228112411) (lf 4228112411)) (node (lf 3557105689) (lf 9371810779537410097204) (lf 3557105689) (lf 3557105689)) (node (lf 66526426865689) (lf 5460866824533992112136) (lf 66526426865689) (lf 66526426865689)) (node (lf 2007221) (lf 8781505953182282924068) (lf 2007221) (lf 2007221)))) (node (node (node (lf 2483134469) (lf 3457325) (lf 8781623064364780814404) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 1035953265466703896) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1026937276495052932) (lf 9371864829330008408128) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1603338648727339076) (lf 7674755336560062316552) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 1433735) (lf 3285391) (lf 1433735) (lf 1433735)) (node (lf 1053944578930204834) (lf 9371900838335818137628) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 114912724082829) (lf 8486529211176512684116) (lf 114912724082829) (lf 114912724082829)) (node (lf 128108608659625) (lf 5903633724897170210836) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 117658348609670) (lf 963869285364187188) (lf 117658348609670) (lf 117658348609670)) (node (lf 132504104607917) (lf 1144006672785539112) (lf 132504104607917) (lf 132504104607917)) (node (lf 1744981) (lf 1103473177566429196) (lf 1744981) (lf 1744981)) (node (lf 140203773452495) (lf 7969876227838769135638) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 35736342732825) (lf 1144006672784883736) (lf 35736342732825) (lf 35736342732825)) (node (lf 104466155389082) (lf 954862085102796852) (lf 104466155389082) (lf 104466155389082)) (node (lf 14899888282) (lf 7969660047360073564168) (lf 14899888282) (lf 14899888282)) (node (lf 8121032793) (lf 7305793449980110340134) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 1122439) (lf 3522875) (lf 1122439) (lf 1122439)) (node (lf 26940786663433) (lf 8412471988117571960860) (lf 26940786663433) (lf 26940786663433)) (node (lf 7047012421) (lf 1008911877701107776) (lf 7047012421) (lf 7047012421)) (node (lf 61029942616135) (lf 7231790286609372577804) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 9731940489) (lf 3473785) (lf 9731940489) (lf 9731940489)) (node (lf 130304007577765) (lf 8264916056523206393896) (lf 130304007577765) (lf 130304007577765)) (node (lf 6376005711) (lf 8855446079352376918102) (lf 6376005711) (lf 6376005711)) (node (lf 131407411962059) (lf 7674728321559367811092) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10404098780955983101962) (lf 1035944469373550603) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12550840499) (lf 8855301941074556616748) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038939215151174) (lf 1103489671583268896) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507192107241) (lf 7231979445490303877146) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1008894837821505680) (lf 1080962874132037656) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 140200551866527) (lf 8855473082258443518004) (lf 140200551866527) (lf 140200551866527)) (node (lf 12913288357382309134366) (lf 7969687068957837836296) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 140204243140798) (lf 8560145027595900534826) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 352267) (lf 3293515) (lf 352267) (lf 352267)) (node (lf 92919941079177) (lf 8412526031313100505116) (lf 92919941079177) (lf 92919941079177)) (node (lf 7047094281) (lf 8412670172889455689804) (lf 7047094281) (lf 7047094281)) (node (lf 131407143526599) (lf 7969669056758351577100) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 12013707411) (lf 98965106622488) (lf 12013707411) (lf 12013707411)) (node (lf 4228243495) (lf 7527136365566029725736) (lf 4228243495) (lf 4228243495)) (node (lf 16040714439) (lf 1080987063925211232) (lf 16040714439) (lf 16040714439)) (node (lf 15906676941) (lf 6493992586751244533782) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214830093) (lf 126451891093515) (lf 2214830093) (lf 2214830093)) (node (lf 319511) (lf 1026915281094344748) (lf 319511) (lf 319511)) (node (lf 9076798002144061472918) (lf 1103490771497566246) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 811091) (lf 8781505950983259668512) (lf 811091) (lf 811091))) (node (node (lf 12013887651) (lf 1053947873035026456) (lf 12013887651) (lf 12013887651)) (node (lf 106115624206496) (lf 9371810782835944980538) (lf 106115624206496) (lf 106115624206496)) (node (lf 140202699579551) (lf 6272640657369000624136) (lf 140202699579551) (lf 140202699579551)) (node (lf 3211535) (lf 8560226095687728234544) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1335431) (lf 3211559) (lf 8781587032269226901566) (lf 1335431)) (node (lf 99517413499013) (lf 1008923970718318616) (lf 99517413499013) (lf 99517413499013)) (node (lf 6778691653) (lf 1035930176930496570) (lf 6778691653) (lf 6778691653)) (node (lf 15504023779) (lf 7674701293364533772296) (lf 15504023779) (lf 15504023779))) (node (node (lf 647185) (lf 3539301) (lf 647185) (lf 647185)) (node (lf 96218878664867) (lf 9371810766343270563868) (lf 96218878664867) (lf 96218878664867)) (node (lf 15772278987) (lf 1080976068808933452) (lf 15772278987) (lf 15772278987)) (node (lf 8121032807) (lf 7969786150348663422988) (lf 8121032807) (lf 8121032807))) (node (node (lf 117110136283269) (lf 810740300963545128) (lf 117110136283269) (lf 117110136283269)) (node (lf 91882494649641645491159056) (lf 8412679160297501147176) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1080987069898653840) (lf 1103472077786349576) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 132507192090831) (lf 8560081966206000955414) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 6375858207) (lf 810740295393411096) (lf 6375858207) (lf 6375858207)) (node (lf 8120508441) (lf 8412634130898297126964) (lf 8120508441) (lf 8120508441)) (node (lf 8120901657) (lf 6493884492663606050824) (lf 8120901657) (lf 8120901657)) (node (lf 8121147479) (lf 7674737337554715590692) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 11074084997) (lf 3244337) (lf 8191327255104513048646) (lf 11074084997)) (node (lf 127005338427555) (lf 1144039658134208536) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217821735768159698950) (lf 8486457142587358347328) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1603338648727093284) (lf 8191327221019652587528) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1695919) (lf 3408241) (lf 1695919) (lf 1695919)) (node (lf 26941055131661) (lf 8486511165991677591580) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323589) (lf 9371972926716181774420) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080992019110461608) (lf 7674521155976508391444) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 18143619768329) (lf 1053941277911760948) (lf 18143619768329) (lf 18143619768329)) (node (lf 132503030800529) (lf 8855247897879028072492) (lf 132503030800529) (lf 132503030800529)) (node (lf 12544182333624451366932) (lf 1103472078591655956) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8855513644349823500462) (lf 8560181045397803286550) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 87045020344130017658339344) (lf 963864884028997656) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 4362592315) (lf 963869284357554228) (lf 4362592315) (lf 4362592315)) (node (lf 794709) (lf 6124994647185017716744) (lf 794709) (lf 794709)) (node (lf 2089087) (lf 7674737338654227218470) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1122313) (lf 3547567) (lf 1122313) (lf 1122313)) (node (lf 57727112241161) (lf 7084324429206577840156) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436399625) (lf 1026926276210622528) (lf 5436399625) (lf 5436399625)) (node (lf 108203214782563847118798918) (lf 7969660049559096819724) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10805715081) (lf 3219847) (lf 10805715081) (lf 10805715081)) (node (lf 1062946280693907620) (lf 7084360464600666636328) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7449731147) (lf 8486529217773582450784) (lf 7449731147) (lf 7449731147)) (node (lf 1071986469458690250) (lf 8560181044298291658772) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 102814874558611) (lf 1035945568885194763) (lf 102814874558611) (lf 102814874558611)) (node (lf 12550824083) (lf 8412634126500250615852) (lf 12550824083) (lf 12550824083)) (node (lf 135804653084887) (lf 1103512761327796256) (lf 135804653084887) (lf 135804653084887)) (node (lf 132507192074417) (lf 8781505947684724785178) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1008911880453062800) (lf 954865381221548056) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1144019871287591070) (lf 9371999930721760002100) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15101321375) (lf 7305631303900850290696) (lf 15101321375) (lf 15101321375)) (node (lf 3318163) (lf 8781541985277836836906) (lf 3318163) (lf 3318163)))) (node (node (node (lf 80999653353768227677749252) (lf 3424597) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 128104447402121) (lf 810733702887145500) (lf 128104447402121) (lf 128104447402121)) (node (lf 12101532535098593296392) (lf 9371900864724097204300) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 135805726941351) (lf 7305604284502109274124) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14161207443) (lf 116557292929048) (lf 14161207443) (lf 14161207443)) (node (lf 11879702695) (lf 8486367057400671240232) (lf 11879702695) (lf 11879702695)) (node (lf 7583965263) (lf 1035953266674679908) (lf 7583965263) (lf 7583965263)) (node (lf 1957999) (lf 6272640665065582018582) (lf 1957999) (lf 1957999))) (node (node (lf 88521223348365) (lf 756690501989793816) (lf 88521223348365) (lf 88521223348365)) (node (lf 434217) (lf 7822257255745224917044) (lf 434217) (lf 434217)) (node (lf 66526426882133) (lf 1103490772168654896) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007267) (lf 7969930276531855818784) (lf 2007267) (lf 2007267))) (node (node (lf 29140078370853) (lf 954875276826345496) (lf 29140078370853) (lf 29140078370853)) (node (lf 5033730115) (lf 918836586618650682) (lf 5033730115) (lf 5033730115)) (node (lf 53332689952801) (lf 7305658325498614562824) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326223) (lf 7305793463174249873470) (lf 3326223) (lf 3326223)))))) (node (node (node (node (node (lf 155659) (lf 3244315) (lf 8560172060188781084734) (lf 155659)) (node (lf 88255274378863047984037892) (lf 1080976068271767576) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15235326147) (lf 8855392020763685584954) (lf 15235326147) (lf 15235326147)) (node (lf 123710025113761) (lf 8781397851398063046664) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 112710479126669) (lf 3318163) (lf 112710479126669) (lf 112710479126669)) (node (lf 792726454291169416) (lf 8633913981795782049820) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 12175328513094859710474) (lf 8855446073854818779212) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 8781695141208057757862) (lf 7010483400919983849484) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 29139004497941) (lf 126450682494987) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452267) (lf 8412634124301227360296) (lf 16040452267) (lf 16040452267)) (node (lf 123709085573325) (lf 9372026978707803340900) (lf 123709085573325) (lf 123709085573325)) (node (lf 69826438324327) (lf 7969741119849947774998) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 87971467526284) (lf 918820090991050776) (lf 87971467526284) (lf 87971467526284)) (node (lf 991297) (lf 7822284277342989189172) (lf 991297) (lf 991297)) (node (lf 8120901719) (lf 1103492972131467326) (lf 8120901719) (lf 8120901719)) (node (lf 2023603) (lf 7010510435711887654948) (lf 2023603) (lf 2023603)))) (node (node (node (lf 873787397950718084) (lf 3162411) (lf 7969885260326791331908) (lf 873787397950718084)) (node (lf 8412526040113757855906) (lf 1144031961552699416) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 125908377247941) (lf 7822338327135587500096) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007363) (lf 7453367386077380771848) (lf 15504007363) (lf 15504007363))) (node (node (lf 647215) (lf 3359083) (lf 647215) (lf 647215)) (node (lf 129205167038635) (lf 8855355975473992138780) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388921869) (lf 8855401042256591503444) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121032805) (lf 7674728317161321299980) (lf 8121032805) (lf 8121032805))) (node (node (lf 7822230220957683957892) (lf 92368037412904) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106114751783081) (lf 9371954888128416448552) (lf 106114751783081) (lf 106114751783081)) (node (lf 14295916739) (lf 1103489669972656136) (lf 14295916739) (lf 14295916739)) (node (lf 140203907735759) (lf 7969849206241004863510) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10671579287) (lf 963862685005709336) (lf 10671579287) (lf 10671579287)) (node (lf 1414164371814563866) (lf 9371864822732938641460) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14564376788) (lf 8559919828922833928200) (lf 14564376788) (lf 14564376788)) (node (lf 7986798679) (lf 7969786164642314584102) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 11074183301) (lf 3424565) (lf 8560289160376162697290) (lf 11074183301)) (node (lf 1035923583015338118) (lf 1144042956669141016) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 963883583311200390) (lf 8265105220901695832128) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 130307497435301) (lf 5682263784414951669772) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 3288473613) (lf 3391859) (lf 3288473613) (lf 3288473613)) (node (lf 1351104630041640972) (lf 9371981903129110954012) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 936861435992506508) (lf 8855491114249139077204) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 61030076604459) (lf 7969687075554907602964) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 2214797333) (lf 1008911876090232839) (lf 2214797333) (lf 2214797333)) (node (lf 8855301943827497320592) (lf 9371783753541599313964) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1098997070630109332) (lf 1103496267847827476) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 62129856913489) (lf 8560262110191096102934) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 123705863954589) (lf 918833285130780696) (lf 123705863954589) (lf 123705863954589)) (node (lf 8523341883) (lf 8855446060660679245876) (lf 8523341883) (lf 8523341883)) (node (lf 630813) (lf 7305586267904576503816) (lf 630813) (lf 630813)) (node (lf 1720444884026638398) (lf 8560262118987189125158) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 79174032212100) (lf 3293511) (lf 79174032212100) (lf 79174032212100)) (node (lf 7046766629) (lf 774704905868115996) (lf 7046766629) (lf 7046766629)) (node (lf 7047094341) (lf 1053947873974894656) (lf 7047094341) (lf 7047094341)) (node (lf 128108608643239) (lf 6051207673089068548108) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 14027202705) (lf 3441023) (lf 14027202705) (lf 14027202705)) (node (lf 3288719403) (lf 8855247895680004816936) (lf 3288719403) (lf 3288719403)) (node (lf 14027448519) (lf 8634112177562782056544) (lf 14027448519) (lf 14027448519)) (node (lf 16175177963) (lf 7010483406417541988374) (lf 16175177963) (lf 16175177963))) (node (node (lf 837756402579759250) (lf 1035953265466703883) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 134152566751380) (lf 8412670155297269645356) (lf 134152566751380) (lf 134152566751380)) (node (lf 118211661586583) (lf 1103492970386636836) (lf 118211661586583) (lf 118211661586583)) (node (lf 132506789224625) (lf 7969786161343779700768) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11208532131) (lf 1144016568389681176) (lf 11208532131) (lf 11208532131)) (node (lf 35738356162593) (lf 7822284280641524072506) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202833862815) (lf 6272631650169745866760) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260681) (lf 7231979457584931782704) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 548899) (lf 3211553) (lf 8560181067388035842110) (lf 548899)) (node (lf 99517413499043) (lf 1008922871206674456) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161633475) (lf 8855446063959214129210) (lf 14161633475) (lf 14161633475)) (node (lf 123709957996704) (lf 7231916385199915925512) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 112711552966797) (lf 3490145) (lf 112711552966797) (lf 112711552966797)) (node (lf 1044931881915957384) (lf 7822284264148849655836) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 13893214411) (lf 8855464088253328293964) (lf 13893214411) (lf 13893214411)) (node (lf 1908841) (lf 7969732107153134878732) (lf 1908841) (lf 1908841))) (node (node (lf 83418980840614172431630340) (lf 139647037456408) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1450033) (lf 9371864816135868874792) (lf 1450033) (lf 1450033)) (node (lf 123709085556881) (lf 1080990362460094566) (lf 123709085556881) (lf 123709085556881)) (node (lf 110621361578709332567834670) (lf 7231889371298733047830) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 4228128799) (lf 1026906483658555416) (lf 4228128799) (lf 4228128799)) (node (lf 4362510377) (lf 8633941016587685855284) (lf 4362510377) (lf 4362510377)) (node (lf 66526963769429) (lf 1103492972668338246) (lf 66526963769429) (lf 66526963769429)) (node (lf 1108019663920054450) (lf 8560054952304818077732) (lf 1108019663920054450) (lf 1108019663920054450)))) (node (node (node (lf 2483101701) (lf 3375405) (lf 7969930296323065118788) (lf 2483101701)) (node (lf 8412526040113757855876) (lf 1080987063388209176) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1026937276964839618) (lf 8633995066380284166208) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1876069) (lf 7674737322161552801800) (lf 1876069) (lf 1876069))) (node (node (lf 1433745) (lf 3539307) (lf 1433745) (lf 1433745)) (node (lf 837765199746654370) (lf 8634031075386093895708) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 12248998395249496195084) (lf 8855446078252865290324) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7584161833) (lf 7969930265536739541004) (lf 7584161833) (lf 7584161833))) (node (node (lf 86871553228934) (lf 94567060668460) (lf 86871553228934) (lf 86871553228934)) (node (lf 97318390276241) (lf 1035920281325846568) (lf 97318390276241) (lf 97318390276241)) (node (lf 14430134419) (lf 1103509461182251016) (lf 14430134419) (lf 14430134419)) (node (lf 131407411994799) (lf 7305793441184017317910) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14966579351) (lf 1053934678895296536) (lf 14966579351) (lf 14966579351)) (node (lf 105015911211163) (lf 8486457135990288580660) (lf 105015911211163) (lf 105015911211163)) (node (lf 14966939803) (lf 7231790284410349322248) (lf 14966939803) (lf 14966939803)) (node (lf 17114783959) (lf 7969849215037097885734) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 188423) (lf 3391803) (lf 8781695128555888640080) (lf 188423)) (node (lf 22542605918217) (lf 6346436651858344083484) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486466157489704943750) (lf 8486511185782886891584) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003074083391570215076) (lf 6272559594774731063308) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 3288604689) (lf 3408249) (lf 3288604689) (lf 3288604689)) (node (lf 130304007577771) (lf 1080949680529866780) (lf 130304007577771) (lf 130304007577771)) (node (lf 1695823) (lf 9372026969911710318676) (lf 1695823) (lf 1695823)) (node (lf 1630361895557480490) (lf 7969714097152671875092) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 5972959257) (lf 112159246712908) (lf 5972959257) (lf 5972959257)) (node (lf 434227) (lf 8412580083304722071596) (lf 434227) (lf 434227)) (node (lf 1761367) (lf 1103472079396962336) (lf 1761367) (lf 1761367)) (node (lf 1657386792662138960) (lf 7010483408616565243930) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 123708011454621) (lf 1026919677798285336) (lf 123708011454621) (lf 123708011454621)) (node (lf 140200686117039) (lf 8634103146174271488052) (lf 140200686117039) (lf 140200686117039)) (node (lf 12913153249393488019486) (lf 8559964864919107715080) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 140203773386943) (lf 8560081977201117233194) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 92368641532036) (lf 3162443) (lf 92368641532036) (lf 92368641532036)) (node (lf 57727649128457) (lf 7527082315773431414812) (lf 57727649128457) (lf 57727649128457)) (node (lf 7046995977) (lf 1144019866925072448) (lf 7046995977) (lf 7046995977)) (node (lf 135805324288199) (lf 7305586270103599759372) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1812127763) (lf 85770966892568) (lf 1812127763) (lf 1812127763)) (node (lf 3154468903) (lf 7822257249148155150376) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 8855491120846208843872) (lf 14966972619) (lf 14966972619)) (node (lf 16175177957) (lf 8560009908611962896406) (lf 16175177957) (lf 16175177957))) (node (node (lf 15944730714125) (lf 1080990363466727526) (lf 15944730714125) (lf 15944730714125)) (node (lf 417815) (lf 8412724198492798189612) (lf 417815) (lf 417815)) (node (lf 8191327264458147414166) (lf 1103478676869480486) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1085498367650955440) (lf 7674701306558673305632) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 11476983971) (lf 1008911876090232856) (lf 11476983971) (lf 11476983971)) (node (lf 106115624206496) (lf 8633941019886220738618) (lf 106115624206496) (lf 106115624206496)) (node (lf 17114587343) (lf 7674584199774221926408) (lf 17114587343) (lf 17114587343)) (node (lf 3195149) (lf 7969885249331675054128) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335429) (lf 3178789) (lf 8560199081786545356862) (lf 1335429)) (node (lf 125905692598437) (lf 1080980466318344216) (lf 125905692598437) (lf 125905692598437)) (node (lf 6778560579) (lf 1026922977675739194) (lf 6778560579) (lf 6778560579)) (node (lf 6913040483) (lf 8560081958509419560968) (lf 6913040483) (lf 6913040483))) (node (node (lf 918828892453732493) (lf 3424613) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 90067113590792198824411146) (lf 8633941003393546321948) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15772262603) (lf 1035940072535146572) (lf 15772262603) (lf 15772262603)) (node (lf 57731273498665) (lf 7969759128750899150860) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 99516339626117) (lf 1008892087498440732) (lf 99516339626117) (lf 99516339626117)) (node (lf 91880723694654925561987088) (lf 8855392010868080934952) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1008921229322190992) (lf 1144046255204139120) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 110621361574202983892762670) (lf 7231916392896497319958) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 6375596059) (lf 85769960259608) (lf 6375596059) (lf 6375596059)) (node (lf 8120606761) (lf 7822338320538517733428) (lf 8120606761) (lf 8120606761)) (node (lf 8120967257) (lf 5534653800828964536328) (lf 8120967257) (lf 8120967257)) (node (lf 2023543) (lf 7305793448880598712356) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630814725) (lf 3522861) (lf 8781695121958818873412) (lf 4630814725)) (node (lf 96218610196643) (lf 1053967664244621336) (lf 96218610196643) (lf 96218610196643)) (node (lf 1026937276964839556) (lf 7896161332227578953792) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1603338648727339044) (lf 8560199052099731406856) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1695879) (lf 3309935) (lf 1695879) (lf 1695879)) (node (lf 1053944579064422562) (lf 8634040082585348653084) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 130305886871749) (lf 8634103163766457532500) (lf 130305886871749) (lf 130305886871749)) (node (lf 132506789404841) (lf 6493929535256949604372) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 18143619768341) (lf 1008905281637974068) (lf 18143619768341) (lf 18143619768341)) (node (lf 132503030833297) (lf 7527082324569524437036) (lf 132503030833297) (lf 132503030833297)) (node (lf 5704933445) (lf 1103490769752735756) (lf 5704933445) (lf 5704933445)) (node (lf 140203773452463) (lf 8560172038198548529174) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 53328528777241) (lf 864785690750451736) (lf 53328528777241) (lf 53328528777241)) (node (lf 102816283967642) (lf 9371900851529957670964) (lf 102816283967642) (lf 102816283967642)) (node (lf 14899822746) (lf 8559955857719852957704) (lf 14899822746) (lf 14899822746)) (node (lf 1693419988264484952) (lf 7674728331454972461094) (lf 1693419988264484952) (lf 1693419988264484952)))) (node (node (node (lf 1237127) (lf 3350935) (lf 1237127) (lf 1237127)) (node (lf 57727649128487) (lf 756690507358601244) (lf 57727649128487) (lf 57727649128487)) (node (lf 4765294601) (lf 9371954901322555981888) (lf 4765294601) (lf 4765294601)) (node (lf 61029942616103) (lf 7305577262904345001996) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 10805715085) (lf 3506553) (lf 10805715085) (lf 10805715085)) (node (lf 130304007577741) (lf 8412490009113151242280) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449747535) (lf 1008923972329013334) (lf 7449747535) (lf 7449747535)) (node (lf 131407411962027) (lf 7969876226739257507860) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10404224882845061103626) (lf 1053958870097805396) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12148170915) (lf 864785694508711980) (lf 12148170915) (lf 12148170915)) (node (lf 122610110882003) (lf 1103490771094913056) (lf 122610110882003) (lf 122610110882003)) (node (lf 132507192107217) (lf 7969849208440028119066) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1008911880453079196) (lf 98964099989528) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 864796144299262110) (lf 1035926878395613236) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15101321431) (lf 8559982879317617229832) (lf 15101321431) (lf 15101321431)) (node (lf 140203706269886) (lf 8781505956480817807402) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 614411) (lf 3342667) (lf 614411) (lf 614411)) (node (lf 128104447402149) (lf 8486313007608072929308) (lf 128104447402149) (lf 128104447402149)) (node (lf 7047159817) (lf 8634031101774372962380) (lf 7047159817) (lf 7047159817)) (node (lf 131407143526567) (lf 8559964867118130970636) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 14161191059) (lf 105562176487448) (lf 14161191059) (lf 14161191059)) (node (lf 7449468967) (lf 7822284270745919422504) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 9372026976508780085344) (lf 16040845519) (lf 16040845519)) (node (lf 15906676909) (lf 7010501420816051503126) (lf 15906676909) (lf 15906676909))) (node (node (lf 88521223397525) (lf 1144040757645852683) (lf 88521223397525) (lf 88521223397525)) (node (lf 974887) (lf 9371972904725949218860) (lf 974887) (lf 974887)) (node (lf 9076798001593970114710) (lf 1103492970520854566) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 811059) (lf 7969876233336327274528) (lf 811059) (lf 811059))) (node (node (lf 15235113123) (lf 1080969471201902616) (lf 15235113123) (lf 15235113123)) (node (lf 12953452704) (lf 7822338323837052616762) (lf 12953452704) (lf 12953452704)) (node (lf 9371954918370892693662) (lf 6494001586253917896712) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3244303) (lf 8191327243009885143088) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1597575) (lf 3227943) (lf 8560262132181328658494) (lf 1597575)) (node (lf 125906229502117) (lf 1026938369496236056) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042086981) (lf 9371981919621785370682) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772459235) (lf 7969849198544423469064) (lf 15772459235) (lf 15772459235))) (node (node (lf 385035) (lf 3359079) (lf 385035) (lf 385035)) (node (lf 102816082665643) (lf 7822338307344378200092) (lf 102816082665643) (lf 102816082665643)) (node (lf 15772246211) (lf 1144026463994839116) (lf 15772246211) (lf 15772246211)) (node (lf 7047274537) (lf 8560081960708442816524) (lf 7047274537) (lf 7047274537))) (node (node (lf 810733704834072708) (lf 954855489039663144) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 91882494649641645356941328) (lf 963862687287787560) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1728595) (lf 1103473177297993736) (lf 1728595) (lf 1728595)) (node (lf 132507192090799) (lf 7231979443291280621590) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10805829787) (lf 837761893560287256) (lf 10805829787) (lf 10805829787)) (node (lf 1531963) (lf 8486421107193269551156) (lf 1531963) (lf 1531963)) (node (lf 123709622509781) (lf 7231754255613330292744) (lf 123709622509781) (lf 123709622509781)) (node (lf 991351) (lf 8560226089090658467876) (lf 991351) (lf 991351)))) (node (node (node (lf 13221568645) (lf 3260721) (lf 8560262136579375169606) (lf 13221568645)) (node (lf 783718705347707014) (lf 1080990361923141656) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 118211393151171) (lf 8634031095177303195712) (lf 118211393151171) (lf 118211393151171)) (node (lf 128108474425541) (lf 8560262102494514708488) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 927837191354318982) (lf 3441009) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 24741897609229) (lf 8855446047466539712540) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 8634112170965712289876) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108541542568) (lf 7969669061156398088212) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 2214797335) (lf 98965107179572) (lf 2214797335) (lf 2214797335)) (node (lf 132504104607889) (lf 810742498980167724) (lf 132504104607889) (lf 132504104607889)) (node (lf 119311307530437) (lf 1103473178103300116) (lf 119311307530437) (lf 119311307530437)) (node (lf 9372026984762365821102) (lf 7674755344256643710998) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 87046200935750735069642768) (lf 1008900880973791256) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 69823350956091) (lf 9371909858729212428340) (lf 69823350956091) (lf 69823350956091)) (node (lf 794701) (lf 6272568599774962565128) (lf 794701) (lf 794701)) (node (lf 69826438225983) (lf 7969885243834116915238) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 2751668233) (lf 3162439) (lf 2751668233) (lf 2751668233)) (node (lf 3288670245) (lf 7822194192156302082076) (lf 3288670245) (lf 3288670245)) (node (lf 7047159879) (lf 9371972915721065496640) (lf 7047159879) (lf 7047159879)) (node (lf 108203214782563847118798886) (lf 8191020978444014092300) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11879456905) (lf 3416479) (lf 11879456905) (lf 11879456905)) (node (lf 1062946280693907596) (lf 7527082322370501181480) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6375989319) (lf 8634103170363527299168) (lf 6375989319) (lf 6375989319)) (node (lf 1071986469458690218) (lf 8560226080294565445652) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 10537361555) (lf 117656804851798) (lf 10537361555) (lf 10537361555)) (node (lf 1482805) (lf 8486421102795223040044) (lf 1482805) (lf 1482805)) (node (lf 122610110881943) (lf 1103473179177041956) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507191877809) (lf 7969885237237047148570) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1335331) (lf 963872580610506776) (lf 1335331) (lf 1335331)) (node (lf 1144019321196232862) (lf 1080962874669400116) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 123710025162959) (lf 7674566185375712411656) (lf 123710025162959) (lf 123710025162959)) (node (lf 3482023) (lf 8560226092389193351210) (lf 3482023) (lf 3482023)))) (node (node (node (lf 81000833945388945089052676) (lf 3359063) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318121808009) (lf 9371756723147742019612) (lf 97318121808009) (lf 97318121808009)) (node (lf 12101532535098593280008) (lf 8412679180088710447180) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 131407143297191) (lf 7453178237092054122508) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 12013756563) (lf 117656804573208) (lf 12013756563) (lf 12013756563)) (node (lf 12819243183) (lf 8855301938875533361192) (lf 12819243183) (lf 12819243183)) (node (lf 6510223437) (lf 8855491123045232099428) (lf 6510223437) (lf 6510223437)) (node (lf 62129856929895) (lf 6494001593950499291158) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 720662262378037388) (lf 774704900767711256) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 434201) (lf 8264979113515059462196) (lf 434201) (lf 434201)) (node (lf 48934106603545) (lf 1103492971191943216) (lf 48934106603545) (lf 48934106603545)) (node (lf 2007251) (lf 8560226086891635212320) (lf 2007251) (lf 2007251))) (node (node (lf 55528357437477) (lf 963882476215304216) (lf 55528357437477) (lf 55528357437477)) (node (lf 5033746499) (lf 9371864826031473524794) (lf 5033746499) (lf 5033746499)) (node (lf 53332287299617) (lf 7453232278088559411208) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195157) (lf 7453367415764194721854) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 286731) (lf 3277083) (lf 8781532989073698357310) (lf 286731)) (node (lf 95119098552483) (lf 112158239719448) (lf 95119098552483) (lf 95119098552483)) (node (lf 13624729795) (lf 954865383637680186) (lf 13624729795) (lf 13624729795)) (node (lf 123709622460577) (lf 6494019600652427411464) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 112711552868493) (lf 3342687) (lf 112711552868493) (lf 112711552868493)) (node (lf 1044931881915957412) (lf 8855274910680699322396) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 12175328511995280900106) (lf 1008918474770874444) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 9076843046387410583718) (lf 7453205258689818394636) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 46731190542357) (lf 128651921014808) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226791) (lf 8633995053186144632872) (lf 12819226791) (lf 12819226791)) (node (lf 132505178595533) (lf 1144039658134372452) (lf 132505178595533) (lf 132505178595533)) (node (lf 61030076833871) (lf 8560036930209727168534) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1302559) (lf 954848888546885656) (lf 1302559) (lf 1302559)) (node (lf 335897) (lf 7896071253637961613364) (lf 335897) (lf 335897)) (node (lf 5973401625) (lf 1103492972534120516) (lf 5973401625) (lf 5973401625)) (node (lf 1859795) (lf 7969741127546529169444) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1089541) (lf 3195179) (lf 8560181070686570725444) (lf 1089541)) (node (lf 8412490009117514285188) (lf 1026943867054456856) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 117111747289221) (lf 7896125303430559924288) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007331) (lf 7674728314962298044424) (lf 15504007331) (lf 15504007331))) (node (node (lf 81605370723245044590002182) (lf 3391851) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 102816082649251) (lf 918820093944234012) (lf 102816082649251) (lf 102816082649251)) (node (lf 42336231399437) (lf 963886876543598676) (lf 42336231399437) (lf 42336231399437)) (node (lf 66527500738601) (lf 7969876222341210996748) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 954862087519248516) (lf 864785690750451719) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 132503030849705) (lf 8486529186987256873000) (lf 132503030849705) (lf 132503030849705)) (node (lf 14295916691) (lf 1103490769484300296) (lf 14295916691) (lf 14295916691)) (node (lf 140203907735727) (lf 8191210135125922136086) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12819095707) (lf 1008898681950502936) (lf 12819095707) (lf 12819095707)) (node (lf 1414162721943142426) (lf 7896161325630509187124) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15034163414) (lf 5534689829625983565832) (lf 15034163414) (lf 15034163414)) (node (lf 974951) (lf 8560081975002093977638) (lf 974951) (lf 974951)))) (node (node (node (lf 13221666949) (lf 3473717) (lf 8191327260602071187536) (lf 13221666949)) (node (lf 1384489) (lf 131949449314328) (lf 1384489) (lf 1384489)) (node (lf 1035941177349128326) (lf 8634040102376557953088) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9003074085041039229124) (lf 5903624713299868942348) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 2214731785) (lf 3424627) (lf 2214731785) (lf 2214731785)) (node (lf 1351106279510409228) (lf 8855491083462813499420) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1062963875027697804) (lf 1053958869091172436) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1630363545429098570) (lf 6125039689778361270292) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1677893641) (lf 1035933474257109003) (lf 1677893641) (lf 1677893641)) (node (lf 8855301943827497287824) (lf 7527136367765052981292) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 9002984002601856041108) (lf 1103512760522489876) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129856913457) (lf 8781623039076013375510) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 123708011454623) (lf 954862082686615576) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691405487) (lf 1008905280631341108) (lf 106115691405487) (lf 106115691405487)) (node (lf 1567305452520833052) (lf 7453160220494521352200) (lf 1567305452520833052) (lf 1567305452520833052)) (node (lf 140204310388959) (lf 8781695105466144456742) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 756683911430455428) (lf 3342663) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 57727112224777) (lf 9371720694350722990108) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436383241) (lf 9371999937318829768768) (lf 5436383241) (lf 5436383241)) (node (lf 135805726957799) (lf 6272568601973985820684) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 7674638256168252833928) (lf 3473791) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3288719399) (lf 810740299956912168) (lf 3288719399) (lf 3288719399)) (node (lf 14966989007) (lf 8855473106447699329120) (lf 14966989007) (lf 14966989007)) (node (lf 15906726117) (lf 7231844335302459260950) (lf 15906726117) (lf 15906726117))) (node (node (lf 1286173) (lf 1080989263955099748) (lf 1286173) (lf 1286173)) (node (lf 1098977826827436180) (lf 8855392013067104190508) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804653068487) (lf 1103496268921569316) (lf 135804653068487) (lf 135804653068487)) (node (lf 1085498367919587536) (lf 8781442900588476366880) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 11476967587) (lf 918839882200645656) (lf 11476967587) (lf 11476967587)) (node (lf 4362477601) (lf 8265006138411358617658) (lf 4362477601) (lf 4362477601)) (node (lf 14967038159) (lf 6493992579054663139336) (lf 14967038159) (lf 14967038159)) (node (lf 3293449) (lf 7969849220534656024624) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244321) (lf 8781541996272953114686) (lf 77978150488493595035746308)) (node (lf 125906229436579) (lf 1026937269984591896) (lf 125906229436579) (lf 125906229436579)) (node (lf 15235375299) (lf 1008908579166224442) (lf 15235375299) (lf 15235375299)) (node (lf 1013431976446263456) (lf 7305703361494888349704) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 774704907479523460) (lf 3514795) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1044931881915941000) (lf 8265006121918684200988) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 129206509478091) (lf 1026932873280389196) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129454243941) (lf 8560027917512914272268) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 99516339626131) (lf 810733703893778460) (lf 99516339626131) (lf 99516339626131)) (node (lf 62125695672361) (lf 8265096200508301541416) (lf 62125695672361) (lf 62125695672361)) (node (lf 132505178579089) (lf 1144040757646000230) (lf 132505178579089) (lf 132505178579089)) (node (lf 110620845065368920025317422) (lf 7305676347593705472022) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 6375612447) (lf 1035913683047514136) (lf 6375612447) (lf 6375612447)) (node (lf 4362510361) (lf 8855301945472603127860) (lf 4362510361) (lf 4362510361)) (node (lf 8120901717) (lf 1103512763877933126) (lf 8120901717) (lf 8120901717)) (node (lf 2007269) (lf 7969786163542802956324) (lf 2007269) (lf 2007269)))) (node (node (node (lf 4630585349) (lf 3391789) (lf 8560226106682844512324) (lf 4630585349)) (node (lf 1368103) (lf 123153356161048) (lf 1368103) (lf 1368103)) (node (lf 954875284410613892) (lf 8855355995265201438784) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 55531981545509) (lf 7969885227341442498568) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1695889) (lf 3162479) (lf 1695889) (lf 1695889)) (node (lf 1053937981860438178) (lf 8855392004271011168284) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 114912724082885) (lf 1008922872817385556) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121032745) (lf 8560226075896518934540) (lf 8121032745) (lf 8121032745))) (node (node (lf 963857191810515078) (lf 864790093561856052) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 132503030833321) (lf 1053934679835361320) (lf 132503030833321) (lf 132503030833321)) (node (lf 1728707) (lf 1103512759717183496) (lf 1728707) (lf 1728707)) (node (lf 140203773485263) (lf 7453367393773962166294) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14966841503) (lf 1080956277062172696) (lf 14966841503) (lf 14966841503)) (node (lf 104466155454634) (lf 8634031088580233429044) (lf 104466155454634) (lf 104466155454634)) (node (lf 14161633435) (lf 7305577260705321746440) (lf 14161633435) (lf 14161633435)) (node (lf 16577781975) (lf 8560145025396877279270) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 319495) (lf 3440955) (lf 8781695132953935151192) (lf 319495)) (node (lf 57727112241189) (lf 6641584557038233780252) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436399685) (lf 8634085138372831739968) (lf 5436399685) (lf 5436399685)) (node (lf 9003074085041038983332) (lf 6493920523659648335884) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5436088337) (lf 3424633) (lf 5436088337) (lf 5436088337)) (node (lf 95119232770189) (lf 9372026939125384740892) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465227) (lf 1144030862041350228) (lf 5436465227) (lf 5436465227)) (node (lf 131407546245323) (lf 8560009907512451268628) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 5972893705) (lf 1008922873824018516) (lf 5972893705) (lf 5972893705)) (node (lf 3959857203) (lf 8486367059599694495788) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 1103473178908606496) (lf 48934106488855) (lf 48934106488855)) (node (lf 1657386792662138928) (lf 7969714100451206758426) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 123708011454609) (lf 1035926877187244056) (lf 123708011454609) (lf 123708011454609)) (node (lf 140200686117023) (lf 8855464075059188760628) (lf 140200686117023) (lf 140200686117023)) (node (lf 12913288357932668928030) (lf 8781325793804024987656) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 140204243271902) (lf 7231979454286396899370) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 106507) (lf 3195211) (lf 106507) (lf 106507)) (node (lf 7046766601) (lf 7822230220953321111580) (lf 7046766601) (lf 7046766601)) (node (lf 7047159889) (lf 7896161338824648720460) (lf 7047159889) (lf 7047159889)) (node (lf 135805324288167) (lf 7453160222693544607756) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 10134659219) (lf 92368036757528) (lf 10134659219) (lf 10134659219)) (node (lf 4228243499) (lf 8264979106917989695528) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 1053965466160939104) (lf 16040714443) (lf 16040714443)) (node (lf 16175177933) (lf 6125057705276382412822) (lf 16175177933) (lf 16175177933))) (node (node (lf 18143888187405) (lf 1080990361923141643) (lf 18143888187405) (lf 18143888187405)) (node (lf 516135) (lf 8855446056262632734764) (lf 516135) (lf 516135)) (node (lf 9076798002144061571222) (lf 1103486373450989606) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1085497268139327664) (lf 7969849211738563002400) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12013854883) (lf 1026926274868150296) (lf 12013854883) (lf 12013854883)) (node (lf 12953567408) (lf 8855301948771138011194) (lf 12953567408) (lf 12953567408)) (node (lf 17114587295) (lf 7969732104954111623176) (lf 17114587295) (lf 17114587295)) (node (lf 3244301) (lf 8781541988576371720240) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597573) (lf 3195173) (lf 7969930293024530235454) (lf 1597573)) (node (lf 99517145063557) (lf 116556286296088) (lf 99517145063557) (lf 99517145063557)) (node (lf 5704884293) (lf 9371972912422530613306) (lf 5704884293) (lf 5704884293)) (node (lf 7181475939) (lf 7231979435594699227144) (lf 7181475939) (lf 7181475939))) (node (node (lf 918828892453707908) (lf 3457381) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 90068884478223274941366282) (lf 8855301932278463594524) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198019) (lf 1053954471044661324) (lf 13893198019) (lf 13893198019)) (node (lf 66528037642343) (lf 8560054939110678544396) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 117108525670533) (lf 1035913683047514123) (lf 117108525670533) (lf 117108525670533)) (node (lf 91882494582086001678942224) (lf 954855488033030184) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1080978823360118928) (lf 1103464381204840456) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 132507192090855) (lf 7305703369191469744150) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 4228112407) (lf 1144000075715018776) (lf 4228112407) (lf 4228112407)) (node (lf 8120606745) (lf 7896125296833490157620) (lf 8120606745) (lf 8120606745)) (node (lf 6510288921) (lf 6051162634893771505672) (lf 6510288921) (lf 6510288921)) (node (lf 8523817079) (lf 7674728330355460833316) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 9463472261) (lf 3178801) (lf 7969930297422576746566) (lf 9463472261)) (node (lf 127004935774371) (lf 1080989262411497496) (lf 127004935774371) (lf 127004935774371)) (node (lf 1630279) (lf 8265096213702441074752) (lf 1630279) (lf 1630279)) (node (lf 13134550210374361710628) (lf 7969930263337716285448) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 1433759) (lf 3342703) (lf 1433759) (lf 1433759)) (node (lf 1417261) (lf 963856090218020892) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 8855464092651374805076) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789388457) (lf 7010438369321756573716) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13745439023113) (lf 1026919680147488820) (lf 13745439023113) (lf 13745439023113)) (node (lf 106114751733905) (lf 7822230229749414133804) (lf 106114751733905) (lf 106114751733905)) (node (lf 5973385237) (lf 1103492968776024076) (lf 5973385237) (lf 5973385237)) (node (lf 9372026984762366017742) (lf 7674737329858134196246) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 53330676293661) (lf 918828887084204056) (lf 53330676293661) (lf 53330676293661)) (node (lf 855786745484361882) (lf 8265105214304626065460) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14094516378) (lf 5682272789415183171592) (lf 14094516378) (lf 14094516378)) (node (lf 2007277) (lf 7969876236634862157862) (lf 2007277) (lf 2007277)))) (node (node (node (lf 1368199) (lf 3473729) (lf 1368199) (lf 1368199)) (node (lf 2751782921) (lf 6641602571436743295004) (lf 2751782921) (lf 2751782921)) (node (lf 5973352519) (lf 8634103152771341254720) (lf 5973352519) (lf 5973352519)) (node (lf 57731273252903) (lf 7453151215494289850380) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11879456909) (lf 3539321) (lf 11879456909) (lf 11879456909)) (node (lf 130303739076749) (lf 8633850937998068514856) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302214727) (lf 8855464093750886432854) (lf 5302214727) (lf 5302214727)) (node (lf 131407411765419) (lf 7674737328758622568468) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 102815008792731) (lf 116557293224020) (lf 102815008792731) (lf 102815008792731)) (node (lf 12148170899) (lf 9371810775139363586092) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748167) (lf 1103496268653133856) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507192107185) (lf 8191210137324945391642) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 8265006124671624773776) (lf 1144013269854748696) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1144019871287689390) (lf 8855491096656953032756) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 15101321423) (lf 7010483398720960593928) (lf 15101321423) (lf 15101321423)) (node (lf 1148553160883421374) (lf 7969876238833885413418) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1155085) (lf 3391821) (lf 1155085) (lf 1155085)) (node (lf 97318121824393) (lf 8633886960198017777692) (lf 97318121824393) (lf 97318121824393)) (node (lf 12101532535098593296452) (lf 8855392030659290234956) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 127008828350631) (lf 6125012663782550487052) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10403111059) (lf 105557411430411) (lf 10403111059) (lf 10403111059)) (node (lf 7449600047) (lf 8265006128515753967656) (lf 7449600047) (lf 7449600047)) (node (lf 8781650092566125297862) (lf 1144037459111116896) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906480301) (lf 7231862349700968775702) (lf 15906480301) (lf 15906480301))) (node (node (lf 88521223397517) (lf 128651921129578) (lf 88521223397517) (lf 88521223397517)) (node (lf 4228177943) (lf 8855473077860397006892) (lf 4228177943) (lf 4228177943)) (node (lf 1777753) (lf 1103490771766001706) (lf 1777753) (lf 1777753)) (node (lf 1666396739890462770) (lf 8560172043696106668064) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 8338730055520019054755) (lf 105561169854488) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1597507) (lf 8633995063081749282874) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 7010510420318724866056) (lf 1843297) (lf 1843297)) (node (lf 3260687) (lf 8560262124484747264048) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1335443) (lf 3260711) (lf 8781623061066245931070) (lf 1335443)) (node (lf 125905692565637) (lf 1053959967663112216) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111747289283) (lf 1053944575440011322) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789635) (lf 8560145008904202862600) (lf 15369789635) (lf 15369789635))) (node (node (lf 385031) (lf 3408231) (lf 385031) (lf 385031)) (node (lf 129204361732267) (lf 8265060165114212745244) (lf 129204361732267) (lf 129204361732267)) (node (lf 1053955576194228418) (lf 8265105231896812109908) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 66528037642341) (lf 7231979437793722482700) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 954848892909928580) (lf 1035920280117379083) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 97318524526761) (lf 8486511172588747358248) (lf 97318524526761) (lf 97318524526761)) (node (lf 5839167571) (lf 1103475376321282056) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735783) (lf 7305766419586253045782) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10805829783) (lf 864783491727163416) (lf 10805829783) (lf 10805829783)) (node (lf 34638576050203) (lf 8633995059783214399540) (lf 34638576050203) (lf 34638576050203)) (node (lf 123159866687700) (lf 7453115184498247565320) (lf 123159866687700) (lf 123159866687700)) (node (lf 8523800679) (lf 8560262117887677497380) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 10000375941) (lf 3309873) (lf 8781695123058330501190) (lf 10000375941)) (node (lf 8486285992611741450374) (lf 126451891093528) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127007486173379) (lf 8855392024062220468288) (lf 127007486173379) (lf 127007486173379)) (node (lf 130307766132933) (lf 8781623031379431981064) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1187857) (lf 3457393) (lf 1187857) (lf 1187857)) (node (lf 26941055082509) (lf 1008892086491807772) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323533) (lf 8855473099850629562452) (lf 130306155323533) (lf 130306155323533)) (node (lf 131957033582760) (lf 8559964871516177481748) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 1677910025) (lf 1144013270459334708) (lf 1677910025) (lf 1677910025)) (node (lf 7084346957107568115856) (lf 9371756731943835041836) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 119311307530389) (lf 1103478675661520916) (lf 119311307530389) (lf 119311307530389)) (node (lf 9372026984762097385646) (lf 7969930271034297679894) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 87046201075363972919787536) (lf 94566053412888) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8523358271) (lf 8412724202890844700724) (lf 8523358271) (lf 8523358271)) (node (lf 794653) (lf 6493929528659879837704) (lf 794653) (lf 794653)) (node (lf 1720444884563640414) (lf 8560199068592405823526) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 79790579942186610048679940) (lf 3211591) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786647049) (lf 8412490002516081475612) (lf 26940786647049) (lf 26940786647049)) (node (lf 5973270537) (lf 8855473088855513284672) (lf 5973270537) (lf 5973270537)) (node (lf 108203214782563847118569510) (lf 8559955859918876213260) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 14026940553) (lf 3359103) (lf 14026940553) (lf 14026940553)) (node (lf 1062944631225090188) (lf 7822230227550390878248) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449731143) (lf 8855464099248444571744) (lf 7449731143) (lf 7449731143)) (node (lf 1071986469458493610) (lf 8560262109091584475156) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 12550643867) (lf 1035951066443415563) (lf 12550643867) (lf 12550643867)) (node (lf 1387137825643986964) (lf 8855355984270085161004) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 135804250415303) (lf 1103475378200330276) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507057856721) (lf 8781559990880253329434) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2617548835) (lf 1008908577555300376) (lf 2617548835) (lf 2617548835)) (node (lf 1581121) (lf 9372026952319524274228) (lf 1581121) (lf 1581121)) (node (lf 140202833862871) (lf 7969714090555602108424) (lf 140202833862871) (lf 140202833862871)) (node (lf 3178761) (lf 8560262121186212380714) (lf 3178761) (lf 3178761)))) (node (node (node (lf 81000834017446539126980612) (lf 3277149) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 128104984289445) (lf 7084387479601361141788) (lf 128104984289445) (lf 128104984289445)) (node (lf 1663051) (lf 9371909871923351961676) (lf 1663051) (lf 1663051)) (node (lf 135805189808295) (lf 7969687071156861091852) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14161240211) (lf 123154362794008) (lf 14161240211) (lf 14161240211)) (node (lf 16040468655) (lf 864783495485456424) (lf 16040468655) (lf 16040468655)) (node (lf 7583965261) (lf 1053967665184194660) (lf 7583965261) (lf 7583965261)) (node (lf 69826572574827) (lf 7305658333195195957270) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 87971467575444) (lf 810733698323546136) (lf 87971467575444) (lf 87971467575444)) (node (lf 991285) (lf 8855274923874838855732) (lf 991285) (lf 991285)) (node (lf 6510288983) (lf 1103512762401538096) (lf 6510288983) (lf 6510288983)) (node (lf 2007219) (lf 8781587015776552484896) (lf 2007219) (lf 2007219))) (node (node (lf 55528894308389) (lf 1008918473160097816) (lf 55528894308389) (lf 55528894308389)) (node (lf 13356277955) (lf 8265096210403906191418) (lf 13356277955) (lf 13356277955)) (node (lf 12986944728738332016672) (lf 7674593206973476683784) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3162391) (lf 7674728344649111994430) (lf 3162391) (lf 3162391)))))))
set_option maxRecDepth 524288 in
private def p39025 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c602a8130825f015409746478f1e191a327c78f0c9d192e3c7864a8c9b1e3c326454b8f22152a2a3c7910a8d150e3c885428a931e442a443658f260d921b4c79306d1112602c844888970164225444580b2111284fc793213d426e203909aa38f037c84651c5807a425282cc05720b1470e1859150904b209414b51c18de61ee20ddc1bb00bd46fe0cf911780aa445a8dec629004946ee37487b89067230441951b98c3a1b828dbc4bf0f7146d602a819f02593b2e37b82da9d0f3a1c0b581691cad3a1e743816d1d9544a617480cd07ca0c52413d129104d46ce01d9094a36300640108446a35f068c30181d2889b016422651ad8bea46ae29485b6a3531c643ea51a781c6145a780c36f06e23c0243ac85510e946960d49190a34700840098432a34303c4012508f8076423a8cfc19f017946760f28226a33700f483d5199860a1d028cbc4f10d151fde01d907a814f1fdc053519581ca464e27280bca32303948c6c4e7017929fe1df8a7e80cf0a0c033406d807a0a0c03647f18096029c02587f111b21f7c8c6805ea31f180c2b8518d848e08f244fc65b118a227a8c5c3fd22f146260729184a30f217c437c8db10dd461617c80bca3070cd405e518181c2074a2e9c7bd0ba520fe053883f025545fe02b82fb017945f628780bc8ff71fec053517b809604ec09551798d8a12228bbc2b9062945d63f880a6a2e7029c3f888d9106e0f9c18d510da21a08ca857d0af0635231646e88c50eed45c60f382e0a2df1d941a3516d80960934016805ea2d71f8c41d516987ca0c6a8b3c76506850cfe15b833e900320044024829910a20a28b2c2ff0e81219e42a88668fe71fcc05341bb901e06ea3f7c7e30fdd0a561cf8294a15b015c856516380e60a5289fc8e3109b237442642d181ae0b4489f50fd85f608f2856c2fb21f9233e46888ce8ff31fe4053487991ba21e2412c825215a0c528b0c1cd07e5457e3d085cb0f8545760d383dca2b744941fa5159806e034c032515786a245561e283a2a24b035489248df91c2237c8745153807601a28a8c4e90179453e01c8068a26b034c89a5105815644128a6c8d9104942d601d90b4903b232440e480f901e1f8e46487e2a29720dc18d484b91c2212a8a4c0e30c0e07628a3c0b907b945164139129062d1fb646d87eca287442418b5141a0c62242889c7772226224289fc041011d44ce039804f03c644cc14b881b227b236c413513b839a0fd289cc04f226544de06282bf062d44d601b808e958b1bfc56247f58fea029a430c8c910c144ce0f1823298330a4c60c513187fa154421d512f80724252846c03b211944b603d831522571fb4894c8db1071449e27180bc90032324400483f900223243fa47db8fb620fa892c17b22091ffe46c87fea247013401680c70276441e02f80a7220e1f7a403c8b3100d44861ee81a107e9447e1f383149033236440c406380a6018a88ec0d507e9217646c885ca23701cc17283e7019a06ec88cc0a7220e202a88bc0ef025944563ff88d90fbd1ff646d87fca227238446148218fb62082888c1cd0c19443e47188a791ba229a886c821014e1f6c3fc422d86060ac2112c225002a08b2885c3152213029c41b910791b21fc2882c03f011d440e0559101815a0f724cccad90716266287fc057060e43f60f2823c8a37146c3e0406980a601a287dc057060e079411f48bf91ce1d3c3eec7dd117d43e63cb87c120cb41943da507f807a41fa87bc4f9098543d610c836287b313c430443d787b202dc1eb50f38e3e1f42870d0e1109543c60f781f10f19437e86f8b6ca1df1e443dc50ed810a132a875c7990d361ed2874c7970f85210e46e8842a1cf07ac01250e58f461f0a871c385169943864708840a1bf16ec5b248c7918e1dda86ec50f0ed521ee468887aa1b7178c86950d9839a184243ec8e110f9435e1d883b306b20aba422c8d1108943561f990d3867a0ca405e50d18ea61ee2867c08503960602866c1c9010a0602865c77b0f71432618182aca18f0c0415750c58dd2125426150c38f7e146e3a688df11c222e2289c513015e146a860c78f0a8542fe0098021085d07a60f481e7076942f61d883b503ce42ee18182aea1730f2c1d850b78ad2158c08050b580a60a0403443638f260d8a859d0b31c6e116471750b3a15238e422e8e2ca1630c5c857c819215b236441b50ab815e02e40e950a988de115c71850a780b2111c3d78444900722cc40150a580b213ac851c4472143198c336878ca13f0d4c1b1509d816a00920f5c1e903d61e322b6c7af0ada01642758446a13701642758444a13313d405e50978f021e1c2b7509581b60196029806483b703bc08f41d583b602ac0ea50938c0a42462738518a11f014c06e827d00cd4236029828100cd422e0708344a1130bfc39f45738ae61e0c2b650878f26086432750858ade15b43d7908389ca420602c83ff088d41fe02980df00cd41f602984e5088d41ee02980df00c941e62728444a0ef14ac296878b0efa0d8c83ac221041e0092839c77d0f7141c618282b0a0df07b4156506d919a224e46e8892a0d71df4834c6f70f71419e33e9058a0cb232c831c8e111bd41863c387830d0e1a04184823ca0bf14942938024a0bb0c443a8505b86a20eec1d0505983da0c04122505786220b0282ac4ff0a06321a829c43908ed) (ReplayFast.packedGroup 6 0x4a241d252978e4e1c9405e81cb252b1444306492b9256170c4a9528d8e4e02f2495d27b0f224a3493d926b12be17643c8892b0f9e1c9439388eb03961834947c7550f71072e0e581c5017924ae3c2879124f624ac946c9170f721bbc2e2894a92571e4403780730f721bb4378926112ca24ac4568835058a07e41008939251704641b35289a4f6214445192610f7149ee935895f0bb201c4039927b250e252c2e085c512a6245c29185b302be2504947926b12be176493d896f250e252c2e089530f22148c2d8884f119e4a243dc86cf0f9d4a263ca87ad12b625cc3559288a50f125494685b0a4f725ac945894b12de49ec3bc87950f5a256c9438972a4f725ac03a80730fa61f3c37d86cb115a214c93d8947070a25ca949c30b0e754a1e3559289119a229c943528ba4d6257c03880730b8217144a989170bb2148c2d885b302be2504945928f86a20e9a945c96f24d6257c03a8073109e214446788a30d961b3493686fb0ee225943e7928b0f0a15dc9478972a5233d5c306528f8f6a0e2434f891f06fe259487a8938a51b1df48dd528b8c12182c2a184e301c6109428b52898f6a16244825287a4da47044b252858d9e1ee2941c33307e94a0619983f2a4ff0a9436e526ba4d616ec93c527d8f1e1ee293dc07100e60ee41d283cb128149e68778952a4ef0a941d7527586a60eba939c3330ed549c60f382aea4df1ba4379896b12ca49b603a807324bd49ae03a806f00e616f42df85bb1296245c4a986f70dd21bcc495896b12ca185c36688ad106a0b140fc8201127249a608c8368a4cf233c4544fab86560fba790c7cb07613c067908f0106e63eaa932c4e724c7144405e526180ea01cc37686e512ca25ac92fc6170d99497608c8544a4b71bac3dc515d86060eb48ae47d78f5a1f5a92cc07509b6223a7abc0d501793c9e00982229dc7010c0484ee19dc206447934ee19dc63b840cc8f569dc7065c0c9819b1dc5075e07181d69e4f06540c98f269d33032c06080c91d31495e0d180e3231949563c9878f0451494e31186daa4a300dc048524f85fe1d74274873a9e433c04790524d8bce492e29485b0a493069407b8164a48f1bdc26452458f5a1f428b3c27f22cd490e07e835302c901b606e806ca483190c218523f8a5217542d8523d81e206740ba8164a4770894113835506c946e637391b8a473059407f85b0a46f0ae40f09144a46b0d0c05d8516a4671de43dc52318a9a17428dec62b237919ce33986790f1948be05388170b9948b620584090f1948ae06e88daa453139422352278a42150a912c7250f9d488e2798446a2df03948b7522180aa06ac05e521f8f5a177c3e9521d835a04b290dc6e90dc1486639787cea42f187432352158dca1c6436f475b85fe1d6c1a15213848e018a8cfc055233d48463b187b8a41f0b4c3dc41d78c0a075a906c1af07a9482e0d081d0a4130f2405e520785fa06bc8c85099835e4262902c11f024e03cc1b1520381ba0192900c71b017947fe2a6812ea3fb1bbc3dc51c3835601548e151fb8ca2111a8fcc12f00421112406c7ed101947de8968432a3eb46d48f9c01300c947a627a91e8a3e30ffc22251ef85ce19543a3870ea1330c2c84c51ed8dca1b820dec80f037947ae2788444a3d31f348ec51e7869e0e828f2c5690889478e2728514a3c31d7c3dc51df87fe156422251dd87fe10ba8edc023086142c617386550e8e42c411951d986161cfa0a9c12b1002054a8ead1d507a9475e1eb83d50f5a475618587cea3a71eb43e751d18356445a8e7c30b239b13cc05e514585ca451414b51cb8f9a0c2c1ed5195803e03e41b2822aa317190c219517b873a0f7c1ea517981b212f404950a387fe10ca412c2bb05ca01cc8518003104945d637582dca2d301cc15c81e1104944ce01d8062a263051c02f512d880a100c3c642d780820b5c2608092a2470f541eb830b221b1eb42ef87cea167038c28a50a98c821ee2852c03b00c91fc602b87f0904b0b9441250a380de44b2470c04f2219237602c90a291b700e403248d98316448a2b6c56d0add234620390a4852b01cc14a48c985d245a2463c07522f1230e03a918a8ba713842e948c189b244c245bc68d2165019e02c8066916b01648ca48b3831645ea457c2ed226522ae23890a880bf012c02f407f80de01fa14bc073052d054e038815282ab01c40aa407b80de01ea241c075090510ee028843a8467013c119412b809a04aa240c0750901121603a8484890f01d4243407d80de01f214cc0730531122603a8488914b234446348a191a2228244ac8d1112921de46e8876905f2374417400f9192003a447c8d922e921b646c88ae90b72364436485990b62162429c85b10a5212642d8848906b216c41a488d911e2232435c88f10d5228e46088aa913b23044514869918221a244bc8c1112d1dde4708776910f2384452488591c2227242ac855116d220e42a888690ff221445a45c79166171a40bc8b31105204645988108fb3236c40b477791861dda2e3c87f0b8d003e3ec800e8377031c02581baa3930c0c38c83cb056943f602b90fca0f3016483c509381c6424a324c78f0c910d9e3c98366a0cf015c833423d80ae08f2122c0570489090602b8240847f015c11f424380ae090a2a2c7910a89111e02c8446825b0154096413380aa04ca035c05300d5)) (q (ReplayFast.packedGroup 6 0x39c42518e6aa69f12942538f30a69b0d0c1fa534b8a42177c3d6856ea6930f1495c53478d6a09129a2c6fb0f814d0e37d83b90fa14d0610c933f8f120d8a99ec897108d4cee2ce88eaa673185c31a53378a4616da997c02900bd3d36330878c9d930a4c1d386c91d0b228c4284e799cf24cbc764816d1d0939e673c8f4ca66b423c1fa53338bbe182a7aacf551ede05ac7505331914a2392761c7190ed539e6761816f1cf14cbe0b4816b1ca13a260b68e88a65b038413881e505f6089c1a186ed0f714cae17d81e504e208fa994c04301254c9e58884191601154e3b887730aa54c960f981f50f194c8e3c681f507694c860f28275047d4c7e26b83fd0876461c244531d8c0617d298dc4db07fa196421d531981da20fa7a9cf6902d63d4a165c0d70596024a98bc1a7075a059298ac79f0f814c4e0709311834202f2987c0e1261b068c05e530b89e6112a984c76509ca145a983c2f905924c160f382aca607068417e83eb07a94bfe97f8e1504ae3e9a980c0db22654bfe135825104d2380a97ec8df11954bee295856708161e3297cc52925454bde2ce925d8a42497297ac6170c714bce3a792f18fba234a977c0e301aa3962976c47108ce3cca975c04502451fbe33e824480f71fbc03d47118d8a1c42974c30301794b9e37486dca5cb03ac0768e44a5c7373c3628dc6907f013441f52e18576078c8b152df8092009296ec3310dee4b6e04382dc904f0b9418a882722c54b6617281e105720a5a96bc0bb015e08fc96ac01500c54b4e3a4831aa5a30694967c0f7025d4b362ac92cb89e2112a4a9c4eb12a54b260d383ad06060f52963c3ad21914b1636483b905220eba961c2d501ae024a1a4c17f0c0616ca1a0c349015a0d0295cc2930dfe3f52957c08d030949e617e83dca4df49bc1fa508989ea4222937d2070c2149861b88f04a307185431a49758cba25ce44288908d4f1a9c3da496f8a5216ca093c0f102c904860938013024125ae37f87c083d307a44b9496586060f6a4afc5d7093d256e37287b892a7101c223494b8dea1ee24a3c5230a852506319892b912a22a221ac6ed0edd10b621680170869245e06c8092895b1e2432641e983d2245c4a984ad0aee1514290858512b5247e2918544922f163c256c91f12ca12b4466892b12ea21de3cb92b88eeb125491f44ad923e259445392af095a1dd44af88a724c2247c4b28877122e170c93c48778f721df43c8896b12a617044a54775909a224c48f896503d201c403985bd0b7e16ec4a5891712a6125429185b70a92057c2098941074e1a943ba8632895b247c4b2896f0d3e229c44981e9125625d43cb806f095a257c2dd89530a4615242a284130aee16f431987b51296184c469926f0fba1ae4281874d0df61b6c25b84af1d5d12b64b781e9128e252c8c1887700ea01bc2918549082613fc2564947923e25944b7869f114e224c0f4892b24de251c4a985230a92104c3198613092a1b8436d85b1060a175c39f4947923e2594453926f092a106c48f89650d3e24ac4ba879700e248fc4ad857b0f6a232c831884d112601cc31985c30c261dd448b86db074e1bec4a089470f814aae2918548923f247c46688a724fa24ac4ba807500e61bb437392ab12dd4b0610e8366a57f0d4c1b352bd86a60d9295ac523253f10942a4529d850e18741848740a4db0ce43b445478a42151a49cc21906d1247e49589750f2e4ad43da86ab12de2416376927c91d714842a243a5910e20b20f4c92b12ea1e5c475890512a616ec2e085c312be252c48b929d24da14743c385310a5e4a7c4b286f303d223343da89390d1a011c324802504161abc48f41e9820623ac4268879074a14ec4a0841302be193402281e900494a7e936851d253a24144a98103253e233443c92bb883614ea94fd26d0efa4a7448289530b82252c49589750f2e1ed434f91fd12dd49b694e890512a6170c48b85c1129616ec4af892b12ea1e5c94f896512d6233495c496b909a229c1d2926d128225ac95bc15f256712542db529f920a254c2e0929712954a76482858f12a524e648289530b82252c37985c3122e24ac4ba879711d61ed4346864f0c8e0114310861f004a043c94e4905925625d43cb8523253e245c95985c512964adc4b286f3084a150c2bb87b5120a1a3435783970c9e247c10c8938a5731a943da52b7a53e4acc49589750f2e1a943da92b58b362412959c9170b8a252c3c888cd114e49bc3dc52b1884a1932957d26d12d54ab63c987b8a55725ac365c6ff0d954aa630e86da928f0ee40af83b10efe1ee21d2c92b12ea01c403983a507720ef44a392a7839a0fc2952c4950b614a8e0af85b2a5431884012529f82324a7649c839712094a6e3c9925aa5330ce41fa52978f1e4702944c1170a9149ee310861f004949ae29185b0a30717044a94e918f0616c2740c07500e61b2a191c323230539ee91987ce9cc7072c306492ba4f649ac4af85d912561e0c3e787190e4a1c9c3e988eb00e201d403780730a5e14a4298844d12b63a442da849f0a1618340d08f571d0239ec2a8812f1cc53a4629887830f9e1c9439387d30b5e069c94b80bd02ca14441d6860d1eae3a42495d27b24d6257c2ec88eb1256245c2d9928902b24a5c3ea5289877224ac48b927b24d6257c2ec88eb00e201cc2d9815f02b2250494b87cf0ef2) (q (ReplayFast.packedGroup 6 0x25d29cac2e927294b4e06892d2a23f033488f50b184aa42c2412c0c51049511e06f88daa26313e4a23407f805644c2019c03300fd4eae17d93aaa7d711849f55403a802500aa21c19502a94c260729308a6270bf4989531d83464c728b3c0e522cd0a5617782949193033446448c789b6231a461c4d71185174e0cd85d291830144460407d8092510a018c03100f9522634791828fdf0c243f75487877e43928e5c1af2395075e0d181d680cf037403352a98dce4aa2837c30120dd52160248430a9071bc437286ef2902520c057946d0129520e37886e50dde520424f946d002e025aa40d46928ea024aa3fc041045551f635a8446a8f7127c291947988021522a3bc49f0046103495182b2a8eb005400b9473855e02ec24f54718f9e1f543c183ad0b6551be0af85b4a8db057ca35c5b30f160ed2a34c0ad015e0abc011849ea8cf13d418280bca3bf13c48ef54658f0a0ebaa31c32b07e5518610082c4a8bf057ca1f545d8f0a42e2161c8ad106a0b0a34ac69503fa460aa2dc2fb048551660f28240a8af1e2434354558c3a1b9c324545386a60ec2856c2712159514615c9128a89f13bc18286d70e753d3e3d685290bd215aa744c5e912dd39fe73f8e891e9d36ce7598dcb027236caa26c1491b4d107651b8a05083a2852a25c6a12889512635086990d5633eaa23c45b283d22de43188b6a7ff0ed416490bc9157218c71c88ab1c79218e9ff8862a88b1ab43558b2a80f700a403d525181a64942a21c27f0592190ca20c1e7044d50fe29185b2a87b06a4093543b8f1a44b4a1cc627004941963cb90650f7d50de1ff9078a86b275c1bf8a4aa8670ed41ee54318cd2488a863c1ed218d01ee060807b00bd50be06d806a94bf052c063805e94a71ba431484930db529365268a5314ae07fc52f4a5383f607f45394a4d949a294c1008a4e8e73079412247378e6e02ec39c49758c2a460c3818974900320040aa47d98fb2206aa16c043011d50ae6d9813f1d7950a62be85830b1232baa13c03d00c9509606e93aca74319649d0541980aa506422a845b1e614fce0ef93f2a78702d400e8011096a4f0c2184e7f82de05a473f5423833250862a8812aa83f507c233846d2071507e8118473204d01f60b780c300f950763c38548a83716a42d38ddd8a4215226edcdd91bba113c6ed541385ce504aa0cc05500a6370ca0bc44f1b914fae22c93eaa82b4bc43a6541385da381aa08c6f30d7106f609d81bd00bd503e05a80a90ebe145c37986c080ff0afc03f540d8526416a9f2d3e508ed502e3c594098f0a15d2a03c4551e65501622e84691c45500ea01902508ea409aa01c46b08da40f2a00c45508c2117c81853ff88be116c2309048a7fb078c470513985da44e29fdc0b5015212ec9ea8516a7f338c42288e2aa7ef1bc43dc53f5903a08ca9f9c249275138ce00e80110f221e3c2194da19c66129c6d053f18962145a9f7c01d002210cc379842ea7db06f48b6486390c611c4239903c90c740dc23a9038800b218c43088030fea001409553eb88a6389a9f4c61b0c914f9e3c387810ae1385670a8e02a7cb21ac46a53e38d821afc30d864ca7c302cc05487610d821bd41a153df90de206a9e4c6150c651a263d793c88d0b1a243c08684a7bb00a4883518b803a00448c5529f8a424a7a9edc7970f7d4f6624a86daa7af1bdc04684caa7ab007400886ef0dda10c29c1c7ab2705461e1fe931b230e12029e9c0b5003a3b429e8c3fd09014c660c893189da31bbc372849e9b5f01646d7845b08ce3b426d7c05900a636b66d7844f1b594f1602a805327894f3e4a58228a79b23fc2818908a79709241268e12a793016402a85210ae136e60a08db8a78b3acc9e28145278f04f46d353c580aa3acc0298da99b7204e46d44eb38296051c09f8eb2a7871b9c24f53c1816a02a428c93bf8dde14529d8c0a9016a4ec270ac2491c294ef60af817ea707016402b871f0d11243e4879382a7770dcc79b53b98dea0874256c4ad06c54ede37992aca76b047c1b44ee980aa014c7748dc9027a3772774c14b027e3ba29d9c61b0d0d4ec68f08518a75f015c9d7826904c63e0a9d7c05700a637d412e8de2923b16ec48e53ad850601aa9d5c27700c6005411e46d98dae1b6434053a985ce23829d3c7870f1607da9d2c561025d4e8e0ef93a185ea08ca9cfc03d00d14e7684e8446a73719c49905399932a260c1c8897ea72f43c411e539587c209ac18d5393809a06643fc53918a564e3e207878ca71b03cc00a835502394e2e023843082a712349264135832203b40b4813502a54e263c99068a70b073c9c2534b89de1b4c207849ea667167499d9333237e4d2a9c3c085098d4e16286860ca70723b447d810b11e5243e9c1890f0212244a9c1c107020a24c29c0c05701794dfe38f937d8f561f3a3ccc7990f694dee20d93798c2e18ca9bbc5290b62254c2ba537588321a9431953738a46181430385b3247a247a9b8c1a125d14dbe3cb87b4a6db06040bf803f01254dae24a84c8a6d31bfc30b936792821b1a9b2c35702260d9a9b1c61726c3224444386c6a6bf1bf430c86c6a6bb1bdc04682dca6b7010c04b535982060da29abc30d0e9d4d5644a88bca6a7084416c4f8586e23e12795cf2b06de3c229a8cf2b06e63ec2879c7ab21e54d3e2e485b49ce313fc3a64e6ba69e) (ReplayFast.packedGroup 6 0x742a82d4a30b86542ca81c5bb157d5366a858ac0a98316ec67754a386fe528aa59c33b0179528e2e194a32a1629daa51c5c3066a530428586090aee52cc23f94a2a987071c86954c1aa1652fe2dd8a70a947528c9bd54b3aa1629caa52c61725ea18d4209868d09961d9c3b780770df60c3436383a5058d528e30b8891112e221c469925f0d8e0a4437d946d0ece536453e4915810a2452a40c7b9270a1dfca4054a186721daaa40c1c721a602f43b583c729015236285860ca917434c1fa5481860a0ebaa3ac78b076d51ce2858766a8d70cec19380bca6f71a949bd538f97921c145e0536186f22a529a2c6fb26c133462e08a8a866b0cd4a36934519a2523c5375345866a33442e28b9525b70dfc63c4cd1a8da17042e18a6d28da170c2e0951a98e3010404b4b598df649b2554c40d271d2a76358951f0d0a42b43b649198af6163466849118c321c1436344ab8d1a4d143b34335843e11fc1488911066a31c45ac8aa9115a12ac55648ad922251d4a4089188957297454e8aab0402497c45488ad112a20d497a84ab05892d660b385c52a662d645ca8c7318f2185c92f820111522254352863498e3087ca409475122217042e18c712a16546a948c3db21ad31c648c8a6c9553087c4888335052211fc5ca8baf1756185c92f88a9176622549ba494f869a0d7a499c4ef017924660af89158246060a489c7830b65244600f802128e50cd6a3a83350046103c200836b8c9a191c35b8222866b127c84e81f503ce10bc326421f9552087ca8c94c129861ee43be87790b661f3c1d6815f25b60cd4a838930866b170c48883851231087e554848d043e51ac0b0815f06d6541419a85af0b7e522a2d7d4a317510cd62dd85c306690dae93e9502866b5414a528a70843f2aa424684912a3a0a7415094b3066a245410f85bf1562244c05e948d2a1e0f241c28a8c843f2454554951d09220a8419a848d1266087c1b5850b0f7216bc835833324e61de44b7876f2862523402a85749267255c657948d0a1652fa1b5c9151552547424882a1066a123410f906b0b665234a50836a843f0a84148848d0922547423f8cb1129e2ea46558797004a52342d9851d0f0e087c1a68ca90c2e24cc92f49159552547424882a1066a1234a5985bb0b861ee43be87790b66523402a8059122a15d42d74aa9aa165484a6094c30f720f443be85b3075a4a4454fca9f18e22a742de8aa898e316fc2e28c70953f17042dd85c3153d5486a8595312a5a5482a9cc041012154c6a8582a12a420ccc3dc94bb0efa127c2d9801d002e0eb4a4683f301c60354939876f05c2466435a9254aa435484a9a95312a6f2ac42e28c78aa6b30942e28a8caa6731d42e28aacaa6354c41c88a6eaa6317141c88b94aa4317042e1952114d95386a70952f97660de462054e186fe5382a45d48b14dd531e99e835ea523531c24f801d017a0c8c288929105b954b619994bb05b60b7424f80410046024405680d924e61dbc3a086b50d6208a2a95c21505b554a606c8090aa4f18cca92d06d26dd548e1c28a6a95b70e2456d4b83870a2e0aa90ca8b07222a9aa8fc61b0d621922a5dc4e32975547629881630b65546e1bf8aa6aa330f2ca60551789c6127aa8ac3b907dd544e3d78680aa23101c275849eaa1f16cca86c78b0761542e0af94a8a5b713bc18592daaa130e045735465a8ca1f4aa83c9430722255aa82c50b0f721dfc1d7950501660f6aa82c32325b60c2c3b55503891a1ee419992dd0efa1dfc16d82dd0b660ebc259808b02c20f1c939876f017a1d0400d86b504514b6e19192db017954062578946a9ff16143da54fd8f5a1e32a7dc6af0d362c9aa7cc7af0d1553de3b5832f0d7953d62718608a9e70e5c4f6535fa6be499c3cc54f18f3a1ed2a77c38b13ad51e6012811d28f153b662d838f147146862a1854508024682944c427251153ae454889526f153a691e860aa9cf0cac17054e58a560092a71c7a3077e1f02a70c38517092e2e1c28b8aa9bf0e145c454dd872e26423ccc6970f31536e35587b4a9b31a349b754d78c361acc34054d58e061a5c87c54d381c61462a49c3cb2925534634f874ea99f13bc39e54cd914e532e45d874c997b33143818cbca9931bfc3828ce6997f1bfc3828cbe916f14b43c648ab916e22aaa63d233244953160248432a9870f4ca6054bf8c1a1ee49b894bea98348cc3e954bf8efe0ec2a5ec507297713bc3b554b9a30a0fbaa5bc33105c124be1c2892ea96b106c80254b382be52c683585b2a95f1bf466154ad8872196aa55c6ff0d3e4192a54d0730b65529e37f90f8a9430e444a14d4b86f2319249dc8e722bd24de45188e70f81087e214821f0c990cd60548087066a0092499c8a5115116be28585a50c110db6381931486d716bc2468491052211fc0b183ad05421ee43bc87d306d65234012850d010e183426580e129410dae3c7877900aa016449b893b127a24c449f85750c2e1e5c49986cd0a3e22a4452836d06d6352aa52cabf07222a3aa51ccaf072230da19ac50f066a132ca50c04905c1527e32b9064a93b0e44663549ba4ce1e62a4cc3050ed1525e19983eea92b07b418082b4a9271f543e987ab289d524605680ab056a007c0b2548f86fe2ac2a46c29d02c202f2a45cab107222a320dec0c7037949060249240a32b03bc8ca49758d1e)))) (q (q (ReplayFast.packedGroup 6 0x6840bf55598d562f12aabc5a70a85555637f9064aaa7550c1d8555182b642ea50dc59b0b0a286aaa1c35906b600924a1c9430a46517c0af85ed0b6e4a5c24f802321761e14aa19548aa9f0ec43c29542aa930de4aa4545da8ba54caaa6c3cb07e155261bf9548aa9705fc0c180d503b155261be89f6aa8f0be4157554585220ecaaa1c3cb21ae0eccaa0c3050fa154ce1e587d29287148c0af85b728be13b4a9e8549022e53742fa85430ab650d4088953306fe54fc01284910b7a250aa9fc37d1215237e85d87890de6124432380250d1a02cc9b790d711960ee446f436b8dda0daaa9ec4252a77100424f553386fe54c61be8a2ea7b71bfc9ed54358f1e0d64310878ca62b0e5ca1a52c58c321c149629314aa5b07241f9552789d21462a91c37f271d546e34386832a3313cc22254dd816e06bc86b546d852251b2a1dc7ab2875524e27787ce99fb1aac3528cfc9277524c49d4a77905e23321c7c12d0ae9087e10f945f071e4e64a6e8a770b8a2e7aa6ed51929ba2b22a8cd3990b8a543e64b839714052f6e1c88bdaaa0b189c3c654ed807e530e06b808ea94b1ebc2d349418c2e24443488940a93b05e42a450bb876a42ec1d854838d4a165431a9479a0da1ed2a36c3b907654e663c891fca71711bc234845d204529ce3c483ae871f087c3c8945f0f721bbc1c78a7314f64d9e2e28ba294e70e3c10f8a7328be0df44ca4a73871e29cc10f4add908a22541af949d0c7129ce3c887b90dde17144a1c37d140d0e3e1c7821f0a4616cc0b087910f72250c37786ed28be0dfc53986171cf615dc56e85c514fa1a94a364add843e148c2d981612a3a517c3c887b90dde0dfc53886ed1cf61674097857714e6185c4a194830de211fc5d28b35138a2e5c3cb86a50f6a233444988a7025218d492f81fd05720af456e83391cd139ee291938a92870f2c4a14c8198a616fc54c420b8c42082c32449358dda186c3588646871f087c1c786ed21dd0e3e10f85230b660584a8e945f126a39ec640945f15320e3c9cc4c81843e24d4291945f2a3a16cc0b08e7b29da11fc2df8c8126ce4e3e1bc8c529cf711fc5e88e7b291e4d9e377861726cd39ee53d8c81a8f2320249ac37f126925663d7878c926b087ca2f9523043e148ca2f85b32a3a0584a5286ef08fe16fc5c58617126a15dc1c28b890a1618342ce86a503a22e1c070879b0ed61ed437d8958926b087c29186ef2a02150c21386090a46150c20986170b6654743c8847f126a4684352835926f2224444b888711a61b1c37d8e7b17924e3c9b7943b0b0a1ebc5db53678a1618340e880e101aa1dac3b784cb0df61a342099366a94b51e4538538b8a86247c200938aa8f3529424f8023003a005ca3c54a5815e138c0e8860ca93b104ca4dc1030a91523e5e385bf14f52a9e6408aa70b7a2afa640c5c50b7e321a550cc810b7a16fc5504a8b951630a42e28a8e951716f42df8a8a990332042e28ab89923338c2de8c9097370dbc45488a10cb929c65cd8b990b8a29c25cdc5bd0b7e29b2539cb9b0b8a29caa40c523009201142a4547783f60b02939c6f124e551c64888691293551b620c9526a757244488792daa68b0e2c4e652db8e0a1e7c3df438d81aa023a19ac3851691087e9a2821f0de21bbc19a838d25b6523a9b0c5511cb94b6e9a2821f071a171437792daa68b087c37886ef066a0e345ca85c514dd4a8606e93aa954717045534955a8da51dc277947092871bbc9e986f10faa5194277872728d202f249dc3cb28c924ae2e08aa2871b17041c6821f0de21bbc19a85c30dde546a1c6c21f0de21bbc19a85c10dde170c5364335915a51b210fd27d066a0e3453289552a3224ec73d87270df6123410f847f254230e461e8b49128624aa950c37912a924ae8be892a94cb05841e985b314b71e0c3e9492b8c2e0804363892b2949256693386c692ab24ec1c695192a622e1249dd27d12752546469889d0cb524ee1c6950b2a32087c2e1893b26c229da49dce7b0df6542ca8c847f12764dfc4a886170d8e22a444a837914b62a4c10087a7069a4bd429a88a492a30de4548493b94d60e1453d493197a21a4c5ea438da4fa0e345328335043e11fc498850b0c12542c2bb8ab314ba2ab45378aab0402185ca528891112e221c46986c70df61d9c346936f156124c623f8a65071a24c4a85948e92632ebc5378bb517562ea40af92f928da16cc5d382910f16497c1d888a3077224ea494c64f0c9210a4950438da4fa299419a848d043e543c28586090aee183423f838d12b224c4494895104024d144aa948118794d16285847f0c2e52944488897110e234c36386fb0ece1dac346936f12ae530c62049518a1618344a89481187124a6285860d125252045a449318a161834498948117092566285847f176a33244ac8b6b1976310ca6182010c2e1dac9a294a4871b54b4a98949d2a0a0e4465c82010c2e5294448888712221b1c66086fb0ece1ad41c68b16aa630e145d9552d976a0e44667550f94ca543c2df837f195d548619c83eeaa1f2994a6c550587222da2a6cc5bf1751528e35b876ea2cb45943b74a65a4fa170c19a848d0922087ca5195050a161834a85950f29b229ec53282011592142c23f8617294a224444d8887106a1b1c37d876b061a0b1c03b84cb08660044a618a98aa1f0de453d5507816e) (q (ReplayFast.packedGroup 6 0x237e46f94f30eee443c1a9835b06b21e243bf834b0f16517c0af85b72aee17242f585e72bfa040c08b938f15ba24b401284910b7a2d8256ec47f0b92185c1008add06be22a442386c70b7a225c37d933925ea1a3420985430ab254fca898025092232749d58c94a71f185c5f0952f271d237eaa4910f06a6237aa79d10f29e61e2cb04c15f2a9e56f2a79d54929e557f62a48183096e51eaa79c777221e0d4c3c2877f0f1624f4ade8915271f16f45d1510fac1257d49c795fd07224e3cafe910f29e54e3eafe910f271d582e3d7878d28731894a1c56098eee0dfcafe56078c4e08dc34355f5aa8a57d2b02c38b145557f6acc910f128657f2b01c15f076158061c589a6abff107c2a455fda21e557c5e355fb8a421524afcc049086257960118226aabf557c3bb5323870a0e2c4e1510f89725514afa93232bca56640af83b506fe16bcade877d052216ecac68ba7175e47f42e58617221e2ec29a7c8cd1196229c831925f21d211fc9a744b9abf21eecaf995f5097157ce0af95f325f112e6afc87bb2b32057cade83b1076a25943be94dd034216d4456818109721ee2afcd5e52bf2517c0af95772be557e6afa95e4abef552446f5323a64657dcaa2c15f217a42ec1da90c72a894c8e991815f0eee1eec4b294dd28bd4c8eacc95490eee2f840af8e89264557de3bb95f582be4c8aaf9c5eb12c94c8e1d887910a46517cade87cb264557c61048217004957be85e817506c92bd61c28af4abcb16ecaf24b3f86fe2cfaaf6c37f15d157a61c58a44abcb16bc3bb815f217a0dfc84f8bb4ab670e14633558f871628623bbc36b2bc656a43bb9531aa622f1aaa2c15f076a07d401183b107924be429485e70b6e327c866849eaa5f24f486691fd017a2f741e39545221d4a460af85af0f160d6cade92a30bd64a44056958e914b1bbc26547778b7616bc657952f2b522ecc6638ccf0c2e057c45283b107661e2c3bf8291254617242de910f0eee31e2452c15f12ae0ee41e483c70b7a31e486680bd091a054c2db8ca70a3a2294472915ea21f1bfcac3910f0d9154bead4952e8b5f16bcaf495e52b660dac6258399144d57ae39295ceabd356ccaf295e78b76575aaf2c5af06d6578e67085bb197116beabb85aeabc34e3c5e355df8e3e4dfc3b492070ecd1fae42d87eaabbb17c43e755db8706290aaecc385187953aea7595beabaf0e14622c38b13d11dde8fe8cca8b5f56ccad495d70b5e31141c28cef16e233545e38201069a1ea43bb4c458b5e314c5a58c4f188a2e24100879b069a1ddaaebc5bb2b525382aeac7b520da4ce2ae9c3850706285aae8c34501ae03840c055cf8e4e434cacdd52d017924560af8523122a16dc94495b89083057cacd8bbf06fa289a3bbc6170a3e1ddc448884125ea14e41af5551803e5542ae6c77711224ce2ae5c0890309563e0ec9588a9935324ac78cf4ab931bfc49b48a5869a1ea445255c78b763322ae2c5bb1769570e9688131003e0d6c85d55c1a2824ce2ad8d5bf221e1f1282bc31107d2568cad89056926f24dcadfc6170d910b1610082c52b764ce2991d323217522b60af88ad0b6956f60af92a30b6e5374ab455bb906a226aadcc4912a8556de25c8180ab33057cacc4915ab6a42ec1da83b1002a006c00f8303264a0f4c05e8523122956d62f6848d0b69473602c91ccab67057caa7533782be4cdaad8c1f9213d56be8968430ab5b283c0948ca0ab271be43dc5029802a007cac94ea7882e40b481484a51d4d56260bf81812b0b00fc0914ba986124e5a1b5c36b2b0a057cac495ad2b362ea2ad6d58506d656a494b958cab1316ecad49585252e5622ad5c0af0be956a60af959a90af1f7442b55a787162852ad2c0fb0261568e1dc829124e9568629594fca1ef11fc87b52f1a5e21d42acfc2190c955676a608cc6ab370d4caccd0bd213d565eabe80430305565624f80172b27048cabe4965876a25941d84cb186221d3a644ccb10b823222ac8c5c11909563e37e8ceaab1b16ec2de8b94ab172ea4ac4c5c11731561694b836b06fe321eac28c86ab0f1bfc3d187beaa9f0f2caa755858b7616f463c4c87995e1704643558389da127aac0c61b0c95547e376951eaaff1bb4327557d82fe060c06a8092aaf70054011842eaaf300f414455778bd24be2abac5912ad52b6e1c28adaaae716546585477861e51daab8d1bf210955beab78bc70b162ecaab7c5950b1e2ea2ab6c37906f62bfaab5ca2f0b16285aab4c4ed0be9559e35589aea853550c1d74c9f803607dc15380bc97872f0c2c58595142e50a46534bc3993e163c5e14c9f993e16146575565888a1a125e1c57919a92e7e029805705190dae1b5852328be057c2db84ed2a790dae1b5852328be17a4aab49438716272a49fc6190dfa1b2246fc9d507062e421b5c9430a46517c0af85430a9217242db94dd0aee044408b811909da17d42ac855b286a42ec3c4836b11be24fc5cf868d0c96088c5e195592ac71aac34c8bd4aab31a1c34082390e792f0eaae8bdc973f2f0c2818b9f2ab22f8437f87a321855566aaa85bd17492e7e2de8b9e978716f45d0493f978e55645e148dfa1761244aa1893f11be24f2ab0c3532abf04641b2555d8716274a5e1cb9917862f245e286ff26de505627f9414aa1354245c84bb7aaba272c2c48bb6aabb16642c089c8aab7) (ReplayFast.packedGroup 6 0x21de2c48a148af315e443b44b98972328cab08ca09def238c4499378994f166c4e349b98b1e166c4dc4ca386d612e416190cf141530d62c7859b14252e361c18a12941716142c78a0a96f3163c2c28ca29417166c50548df8b0a30d225cc4b92bed21ee25887b88af316442bc8a1e897312e41a982c32ac257cc1ac47c38f5e1a0a1acc7c30b220d6243bcca30b0e284a25cc35309711f0e6538587142d0d662bc8a22869349c493a42c385861e4446f8b790f720d241ac86f906fe21ec1b581cd0f221e74a7783f507e248441dc91110b921f0c47288cf10ed0d661b582c316f207343c887b90a464cc21a4cb7905861e443dc834906b21be41b581cd1719327e7988dc308b63cb25c6d29912bf0dec4aac37d13610d66a9f895486930b0c3c88b790f72237c5c686f906920dac0e6861124220fd21a4cb7906d60b0c3c887b911be2e3437c81cd0b3a570c59e893d177627545d181290832148c0af945f0692257c2eb8bdb26da060464f854106b2434ca34947f1dee3c5415c8f0c971b24f44aacb8d12a940a62b8921d0ad52e363c5928902be2e325bccb7911be32825e9c6910d3e2f4a650c37f26452e4e1488b9297b7057c2db4bd78df243ba4afc36b0a46057c4af41c5838a05d44b24baf84560a1a4afd0bb0046517c4af85b68693057c1a44b9388fe1b325c7c0ad01560f6a5c6c78b2b7216da0ffc20103fe2b625bcc8df2bed2d461ff8448967f14249314ae58c2e1b1a53bc28d214a0a1a46fd561058522b63498d0c91530e2c509487b86d6073443d877f0f0a4eac3dc42c386d60b0c454878b0efe1ee49e9836b058622a43bf87b90f16073499886f891530b2c161487b86d607341e5887b075e0fcc3bc832911be006c15742cb82be2554165487b86d6073442083cb075e0fcc1949211055e444400d90da858721ec1618353115a0b0c97c88a9070a21ea454c2c306a61e2c43d836b25764a8c2e49549171e52ac5c944ab8f2e233447184ab0f690b0e1619599115240a2456c38506fe2e32162d37f21e61ad416283d124c90b169bf871f058a43ca353c38b13cd0b162f1876d07a252ca161d59910f6057c25c90bd076242ec1da8ca107720a9c14890c700ee574416182c529ba1a9c466934f105e2f5ca308b788d4f1e5c9b786a70d1a0e441438ae4858b0dfc5c742c386d621ecacc815f09720ec41dc83b50522328403b8baf21761704153801b2aa21a7c53b82c317b64dbc465906321d21724a3788ad091a072cac442c38d3e057c1d883b90972529c59f815f076a0a4425c8311058a0b0c5d24a778d3e532c5c68c6716a2518453b936ea9bb0e445ef54cb8d3e529c5c982c516ad2ebea6e8baf29e6532a5d7c391175d53ce34f94a7176a0b145b554dd970a30fc61e8b490d3e0b12a65c391176152b6af88362a8db1bfc979936e97230e1461f487b90f64be45c853d382be16dc9e981cd2546176c2eb948aa7570f2c1f987570fa14be63bf91fd25f14e3e2ef937e972321ec1b590cf17214a4625f860c97234a445c8533182be56dc2db529186d607341a9835b26612e461a9834b0f164e3caa48b9117662f645ee8bbb17c2185c37f851f0f424a429c7d2bb06d54d168f08610a663057cac452f986a60d6c3c5836b02be4a8c2db85d72b294aee2ec92a2a5234cc4a71510f8dfa52b2867c5d525f1433644994ca9943554485d8183002a048a43dc87b19410b2e1b581cd21760ed40c0801505960fd2814c15f205242ea650c15f217a42ec1b1902890f7255443d4c9f82ae5372632c5a50c1521ee43d95db18c921ee454887a98e756ec16348a98dde0dac0af8c9f003642ea43dcc7306d6057c1d883b505220c0c49785db038a4a8ca37817f0a3a11fc081925f115221ec95d4c7396d231046398cca993f057ca8583b1076a433c2eb85db25d131ce18882c386d6057c1d883b505220c0c49785db038a51bc0c0847f00ee0b0c92f4bcd8c2e08041a695cc92ab057c1d883c7079224be1b5815f2176433c00d80bd091a175ca374919a2265222420c3d302ae0ec22e5c3d12a820eba2d7c50d0a0a02f225cc36b02be17641d890bb14ca51bc1e8801b12aa433cada80bc86d71ddc1b588410eee0dac25c85bb196a0dac3bb84b919fe148c0af945f0b6e13b4afe811906fe2f3225cc4b906a624bc3bb836b1a9512e625c95f5097224bc3bb836b0b5e16ec2de8cbb18e6057caa295bd217a0ec485d83b5219a2464650877d0f061e1c1e490c7193e172c8fe848d196e51bcaaa869709ea13c434686811965352e1bf934497170e2c5074add871628ea25cc92f0eee0dac56e84b8923324642c08ca0970716ec61c4add86a627461bf8b8a925f0dac3bb892f17a21ddc1b5897786fa28e2497c3532abd237e1e5954f0fa2055caf547778eee0dfc46f477791be1ddc88783531285237e3bb910f06a654c23bbc92f06fe274446f89770eee443c1ad83590f16057cade92a30b6e179cafe8117004a16f42488c9693a324bc46f815f2a9e352a497d10f06a6237c496c92d17b11dde3bb837f221e237c1a985bb175d24b61c589d0922b0804a6392f491bf245446f910f06fe1e2c97c815f0b6e11fc2e4957706a61654a778877119a232c453906324be51b48744915a21e1e2cb049549221e0d4c948878b2b7a237c2de8b8306a61e143bf892f1229))) (q (ReplayFast.packedGroup 6 0x5b1e0d48164ad8b06b409953c7828a06c475993c6ad874f14476510985d64424969482783c20ae441356c19c9e39248b48e4cad7f00842184fa981ba0fd27d0c2e506353bbe1b78eee95773e843628fb095270dcc7d4498f81be01aa0dccabb131e06e454956bd83da0c0411e56bb81ba0bec1a3554baa96067c0bf51f3826604c405591f2ad7313ac203844cad575aac2db85b30c965ade2009582acf31b9cb3c56978c365a5ab5ac4e10e295ac68ac8284ad5b1bc416d54f58bb216caa5cc0ef02614d06184824296bf06ac0994b5d8bae53d42d84b5b9e2a52e493a4b35809208aa568cad1166a0df44db4ad196c22b4434696ad16ba1a4434b8b5b16be086437693410c915ab6b5896acad6708e405e56b195a20864a8f86ab16bd2b46568838916c15abe31284410d0d5ab63528b5aad571e1c2d985b7081e560ab54c78b0f0a15bab53c119123d5a9627f84190e9a4d5431956a3878a302ab50c0db03a55a7e3c28362ad3b5a644b55141a1920fba836c69f0836163c31d906d29b525d64ba836f228125861f6896111a52afe55f838b131552eea5d871b0db55a6ea3696998772599a9f2d3e50f695a5e3598648ad2b12742d8529d8672547c35b876f0ed21924274929cad270c24143514186da4504a445691a0b20a1ab47c84b07455336a6686c6ad1b0124af9524b8bd2492ab45c19d01c6449ab44c19d02c95a1e8788240ad0b19c48405683a57a4322b40c1e5047959fe18080bcacfb0ac415681f50db559ee06f8601299559e630e86dcacef1c643b456758e321b72a86c5031dd14a8e0af950c9e431e143c1815f1e424a8ab39c2310cb959c637387b8a93f1964a4f4fa986e23ea2b37c455205d59b6b35953faa7e24f2b35c37f071623ca9abc5c925f925863ee935691ff25841c588feacd31bc41998768accf0c341f7527f8dd649faa55c67d295525d63cf8974a5a70bac9694c898dca3222b1ac6b52c6959960469246a5631bcc9584033818a00ca9b5c6e926d54fb606393ec800b0134002539585d21fe43ed93948007207c3f2805f000608ca98cc0712631598e01d90e6acc30cbc108828eacbf0cc419080bcacbb011c85f811eacb708441b147358f561cd43e8565981ca0fd2b2bc3ed249e1f52b2ad37f0e3e43cc35892070ed1594e023842eaca30d5c1b2564f81c64542b26c1f90c754a360e7964087d30c441f447258e4a4a32b25c211213d592624685b0ac8f48e42da5645ac821f443e983f107de590e17f930eac830f3c1e680bca96f17643065165a2ca1d9a5bccb790baa163c2ca8caaa5fb4bf49b74adfa96e0e5c1cd8adea96f271c1ca89a28107020ca5b563f815a02bc39e563d816e02e439e563b8dba41bc3455639843254c2ab5d4031c5255ac71e5637ab1215baa89c4430e42544ab1ac3270e461db2b19c7830f0a0402b18c78f23f9034e0698092ac5f42540c25523839a4a627b2cf651fce0f9c7b754dfaa46537aafbcca12bed58b633d878cac5707340c256298b6216dc92681a90179589e0e483f4a75710ac9d55625834e0602b11c7170e460ad2975c185030203c49755573808e048aaaad555004931b6ab98c6cac4306840be561f8abe48b2b0ec52b0821586e7cf8e3d049a3f12aa0c2212a8158661c4838b133d0b0614982c0ac2f17544b74fcb884614942a44c898e2e1b7245bc7af116d31ee63d8c889f17011c1b44e95835e0ec258cc5bb16313a367468fcb1d360af47c74e8d9d1a0ae415f8e949d1b3a3415d8f8aac2b2d242dd8b4aac27139c2fa47c38d0a1f0c84d50c382ba430ab08c2f9056155963e19564ac1f0be417f86dcac1b0be415656098c321c1476455fd83ce0acaa15d42b028e04e46e555f5834a03dc0964f27803e3c9aaf9c401004957be05d82acabd70ccc16d83f32bb70c0c15a55d197b22cf2ae6c6c5052d570e02a81ab01f6539409755bd823256ee2a495b98f160d92adbc50b122d56664ab85bb12c155a6ab485b6ab2b0c2c3a0558989e2111aabac551263155ce1dd8c22aadb1244261499d873e2672a79c0d729e555ae2298e2ea44748a4911876caaab14c40ae95552abf560c2db55558b6216cc24f815d213955460ac85b2aa8341d4a84954097e30efc5f85545aa8a3102aa4c3ff2a112fce5f9829318cd55162dd8c529437165450d4bd997020a4c5ec5541821e0d92a98d33f0c9154be370871d0559542e0878024aa130d541ab8024a757108c9d554f3a9ba1daa8bcc04322f1537605680af0e81532e2738514a9671d043b654ab861208fa9d5c11927552fc61e28bf0a7a755d4ab58597195d4eae9b2836706aa009260fc5150ed5306e60f8705183531ee2dd85bd18f54d3e82f802502221512991d3230b1e55ca998c08d098d4c8e667858b19ed414e27f90529ecb0f841f18f6493cb0eec4f252ff8f621e3257fcaff25f30e041c189b095ff2bfc1c389f6a5770f145f2528982b216da1dec3bd074244fc3e25263a5fe09bc13582591be903ce07980f50f19482698f900895d30e2457451b781e20602798c4fd1e61436e0418180a18714c42d94f2d95b63cb2798c4170b1640b2796d56d2a112b6e1bf8ada9e2b0f1c9044f0dabde0d8a46fc8df0af6237c2c989ea994714bc24f44b98dfe430a165c2c309720dac2bb81cd0c22057c16581810efe46da5dcc5851771) (q (ReplayFast.packedGroup 6 0xaec15e8de6a8af1e14a2b46319c9218c472952e3a5c636f26f9cdf30d8a3812703c5210b3a15c26f2c541086536666cc8de5057e381a435c7ab0c4621aa494c6f312515076379864697ff1094a0e92b095071eaca824a8197fe2a0c2dd8a8097ff16fc2e18bfeae93008429797478b6e5b1eb6385b0951b30dc2df8a8cae2f51e49bc55038d4a5c5a558d50315612aae2df85bb15555d1626584c7082611fc9b45553804a058caa95743891a175c2d8494b8f1e252aba0c21105b55cfe35096a4a3a717a48e95343a13e4af40229342901f175c30641c1901e0702b9ec78f0f2235e48518d7aae7716ec5d957398bf6063c0df5737a2b20612657c5bb145d2e262df8cae970b2e142dd8b88ae6b170c4bf5733891e1b6a5e9c68b0d712f2e5e98bcb0d2e2f3ab98c5c113895cbe02184c6ae5b1a2c35e57218f263cb20fecbd115ce07f459e559bacbe566a29bc3951351052629b8148896712cc06c84e30a2d05263c8879302921e441bf9720ae5707343055113a22618ca0a4c149138d3b8e25e8ee2ae53091414257278be24892b92c697146d5c860a48a16ae1f27541008a3882132ac40848a7aacab007c12255c18e4e1da2a75c7232c9d44260689108a9370d3c14983a6a8bb57044b55343854a0aac11351db83460674a2e4f9d93161a2a4efc30721fe08f40f78362937b156484d498b860e4e5a088ca2f0c921e4c08887b890870f2c1f747778a461514187c5b7287a16c2088c30f144e23fc3db81110dd21bdc4218f9d096a26f44ef87771316170c50685230a8a107c21385b72a8603c4a1d4a2b87720e824dec1110dee26f43748a2b0526210c7ce84132e4a28b41878a270f5628bc34f937929d6224437d884b0fa20ee4b87484382221bdc4de86e914565c94516830f144e1eac2bb91db139628bc34f884303f2427c1b189df06961e7414987b5119a213445383a1268656fa8edc57702221bdc4de830f144e08044218a2e9f3b0c3c5139725145a28bc34f81110dee26f43748a2b0fd2210c0fc820113960d8c3c5879d0a865c5c5064843861e289cb928a2d0d3e04443748a2b0f3a57523f4d7210b1e5952088c11113fe1704506411193fe210c5178649061e289cb928a2d145e1a7c08884131f3a07e431d889711a6526c3f44f9d82223e743f4c9ff0a8a04643f44f9d8a820da2435c7290d0111f600a91da82231edc3d581110c4e1e341aa8f9c822315244ff847d02221fa223ec54913fe23fc23e8025022e1fa62e2898a88fb0c3c5139725145a28bc34f87ab2e4e1bac51586170a8615dc4ff865107ee189428985a7083213fc9ba96a50a9a110481790231132224c37d87010d8210ec43588bb0d16091c13a886708fa1d44b9487e9019200b402f57278a92289c4de97270232045c4e5822b04025ca64ff8a2d0a26106427f8f96ae4f26f44ff8a2d131601e4289841909fe3a9401f8096ae4b5c944d386b5145e43cc9bf871f2e4e0e144f6572791fe0f3419c876d24ae4a62187c30f2e4e1bcc9f49725134e08647cec9cb06fe28ba421c5c10a462832358c6f5043a4fa2187c8ff0d6228b44218a2f061e27fc47f86b1145a13fc28997270c361eac3a888bd119e3e74a4dc57729e13e763c788ff2092163cb908a0d0f1a430421584232a121922187c30f11fe1ac451688438d5628ba324c37f13950c3e47f86b1145a5c9c18689ff0f1e1eac27f85132e5222ec4218649134e0c3c4a589bc8c9327fc30d878f0c9207e410c89cb0b822834291878d0f720d2c322949b06bd1926186861b0c923e7437a89bd057e3abc01b828eae5323fc35889ff145a13fcb93861b0f561d3437d8681145e0e244d3837f070a272c4f6959f043224e43e783f507fe0fbc1479653023206bcb5057278d66269cb92c389145d5c8e2338feaacab150c50646b18e3e1ac437696550ecd590e27a9642ae43163c50d852114195c7e24a946eae3b1eb42f987d29d2b06a474a510f8f561ca43414fa78d32443a70acfa71c2a37c27d3cfa704a609347c84fa79f12097c7d3571b809601340288dc481a75b5c12f96d8806f00dc06957198082245ab8bd37b0b1e51e2b8ad33b0b3a5c4e0238542ae230f14b87c35107415c3637f86c8ae171bac15283b3075e1e242d686e0ae1313d4b754c898c463222b83c6f30c9d5c16259803f122d5c0e07880f50b655c0628584c2adff1c5c9294e77860a593a0b7c983070a26520b4c16f02d239dab7ecf81028a3b7ab03c7af2c0e5abc0124beb98c60f145f556fba1920abc95e92a904555be6183823cadef1cdc39d84f50fa55bd618282b4ade7139422556f18d6e5152b77d6410fa55bb620c86329d9b1824071860a9d8f3b1c7254ec59cb63b140b58ecc9d8f3b040b58ec69ea3394c2288e54904b05b44124ad982de05b47a8480d96562b9c1008ad883f707ec0fe8bd081871aa46814031818605bc018880d03815b5e01696d6add70c2c39e53179b824c5c6de56e9827a052c0a68dcaadcf094c00140ed81da04aab72d32505595b8e0d383ad24715b8622f84611dbd5b7e335823eadbb101421856db8c862cd2b6cd16b0629203e407805eadaf097c02f56d58f7212ec90896d381ca145ab68c0ab0172145aa9dc4e32a755b3e23f85b0ad9b116c75c56cb82ca5afe00996bead93008400986e90dce10c21d1c3510745) (ReplayFast.packedGroup 6 0x5ebe236844707fe394a991c0172a31473e32b86551caa473c73051f581b6392c1b98b79a3ea390a385ce4b06ee39422c5ce61017602b426a84df09c2396472a8e5d0ab2396c2c58c890baa14622c5c55911d617542f493230e162de4677858b198d5eb60328d92af571d0c3a497a58a323962130c0730cfa3954028866b1cbe02fc05780ab015a5e946c980df01b65e6472c8e471c9e13443a582e5057209848a1818f1cba4b3c22b8e5aaf4b19f4bd2424d83c20bb41268232a2f70dcc72580ad2f5639548bd8244af5703746c980e52f53116c72c517b804602bc2235163827646d2069c2e50572034c8bd9162af4f15342a8978caf4b395433597a388c2397abd0c4d51cb15e7e36b85b6af3b1b0c15a4009801208cabcdc67125ae111abccc05301ba02f2bcbc45b08be39643008e5aaf2b0634174888e85df01cc17787f4a3130b9c1768e4f23123932bc9c4e90f9a18042fa5791880e41e296fd12d25bd5b7e13d93a986e6392a967c187031606247218e450aba4b3a2e8c07508b2397c2278e5300da393c4158ddf1c8e033c2688051031e223c2e880af284d20ae17182e505ce0bac7268e4b1cc207b413d96de8ba3377c72385fb031e01d42278e5308b2397c0368e4f007a033c2688051106e01a485a824704f620ac7248e4b1cc2077c1f3836f05ce4ea418d8e51014e194421c874323b2205c3dd85d0af1f0f9c0df578d825e390a56ac1e51c9217f496a4ad39c9a392472782d905722b4a2fecd31002a008c0f881ef2f1a07b40fc80af01b6037c06e8e4f05b217f2569c26115a917f60f68e4d0572396c72c8e470bfa008c6988445088e158c338860f1cbe0984569578d968211140578062a6c342649b0578783ca09cc11f542fa85e5e1c727578b873a0f72a17c283285d5e1e06d978720f6018c4158e58af0f036ca138e532f0e00ec72488651c9609ec035486584925d9432c886510424e8aa12d4251c9d5e1e2a697871c86036c0cf812f002641ec0318e5910560a0c7275789833e04cabc3c54d0a9e154472d8e5d238a180c95585a0af0b4714bbf5783a15a3922bc0ce51289f0dc47214ddf88b6113c6c991c51ca520ae6ef871188b6364a1e0c30509de1b5ca27849f00464fdc15743198d8a0b9403992d9057220ac89e885510721fcc38883c106315dfe2298e52aefb0fecba98e52a7fb01cc9fe577b84aa09241298e5f1c92364cbbc91c71cb15de622c8e5f08b642d46c9553b895e54eabbbc0cd031e001abb9c05301be4262387d7731c9a44e441188550e1e1b14bbac5ad1cad5dce27881af00a64ba406d8e470316390c2b492d0800f1d1c32a825505ce23840398071000e393472290b104660eb418182b710460ac442a86c30e1d2386173804f11c21fe48a181dd03c621fc15b8e4d0e1e4b1c86486c3075242eabb8c4eb00b21d1c32a825505ce4ba472681e3227242c441182b910aa392438786c32a2212bc729846d214a364abb4c19b03265da472e576f8ad25db61b98e42aed70ddc72157698b5a39129facd310f7146d60968e42a11b097c7244ddf85d61d2412380d104f60a047258e490cb24e8c227881d1ca620ec8e288b186360f9c7234881835604cc096855d0026396c22b845f1cb241ec6c945f9a11e092c724429783c60a5c72a825127410a5e0f182f5211a392412482b9046619444a98e570d8a0a5c89e88390bf2396483e8021236a447c72345f98e92377a2b2ce6120f241f42a685690ac2194472e8e5b09c2159472882f70f7a066c38988b1102e17442fb88eb27a5159673090790ad2397427085611cb641f432885650a9a139406f80551a6206ac9748e4d05e25da433891c711ba392c72480f903c646d4723818f0bf2173412593f511015da673081ab01be139402a92e91c9a0bc483c85691cba13842b08e5b20fa194472f80bd060e0bf472595651c9e078c31182550466208c42a870f0d8a395ca8884af08d2394abb3c7450e8e396472782fd11695d9632c83f909be10ea8c7d18f0ae93d363338f4caec71bbc9b65761817a1c9491284e70ed55d06ba08e2908b640b2ba0c44f08aa38da9e9d3d3141b163c2cd859514191fa62ca87e8a28b111c01182449a93011408f4d179a2e346409f8d489a2f052c09e8d169de7164c2cc8ca8983b1bc4197974097d72fac1dd8c1c9dd731741dd8c169cd30efc1e28be8968b0efc5f54b418abe155c3c645678ace2d041e28b568acf0efc1dd8b448ac7158c2b390f09bbf03448a249e593ca27e26dcd761048531b66368ddf027e3baa636c14f1b712fc65f88c6c9ccb399415e82b91cd1399673282bb1de55d8639c828eaebf19f49854ee7829604fc7734afb87c62beabaec4f3295619f4011844caeb7005c2235759807e0492babc04702495d4e01e806291b3138446c53c7865e0cccb90471185e21c427c4c16128a509961328f8904de378a132c26304ca380a36ac7890daa50ca70ac0fd02c9366e70a97531b364f1c70a97531b36379abaacc090776310aba9ce1504c2099c1278df4a78f09546f14eb38dca583c38e87689b533acc9e38da8aea3116c2278e2aae9f119481b574d804610caba5c52112b13b1619c828e9cff39fc762550581a2209aa0fc7850f121a02741c68d08c2507a6cdc25b04da099c7c14d9982da3a0a6cbcd992a0a365c15c8d9aaa0b))))) (q (q (q (ReplayFast.packedGroup 6 0x45fcac0863115a50c76bcc8e4e849f093c12a8e49211e393a067c4f12ede1112065c0cb019e0c7218acb791c8d0bbe1868286813302641778e428133026472581ab2f650bbe04c93a885d30b248b341ad8eba14620d2d3250569061e15a839d02a9026604c81871c8e2de40cf97931b25061e04c82ef030e06c418a8d9304f609dc09e8e5f1c9e390c1f380cd035606940d68e5107da391472e807105d2396426985fb0e964e54306894485d3026417783151b2604f472182771c9e09ec72f80ab2336019400b82e91cc21d1cbbf85651ca90ba617783151b2609ec04c919b1ca6053472d813d1c860ba48fa8e54862b052c04c42e98cfa1584b79409985de061c1748e4f04ee364c18a9781009626747288e5d0fca1f8c40886d91c8e031c1f181bf2f825ce42fb8e431cb206947228071107a1d74730809909c21fd241ec0b90156146236cc19f289d0ba6174854f819a032418ece4716f2364a18ac31d0ffe0bbc0c381ab034e1b6472192e51caa23640958e610a9e1fba174c2e907ce0f8472381a11ca10ba618e87ff05de061c174883b107a1f8c408899d1b262de413d8e471cbe06fc47b83151ca923de2fb8b791c8e0c340c380b901561b6472883ed223e39742fd88f71cb21d0c28c511f835a513a47bc05109ba23dc9ca43158bee0bbc13d8e5f063a21b418a86510cfa4b5473088d91c8606ac0d68e511cba1ef427082eb0e250c5605c80b722890ba618682ef2f8e447c1748e55062a3924147867120b239341729176862b079413a87ef1cbe0bdc73042e9a23e364c18e87ff05de5f1c36c8e5105d20c5489482752f4544a615b82e9061a0c7443682ef016e392414782b906e2393472181ed20b20abc0d686510cd61b0c72e8e610f7a5ad288fc31d0ffe0bbcbe380b716f209ec1398e471cbe392417b8e610cf639340f690671caa014436c8e5122520adc15786d71cae01d426b97948db3061c0d581a7035e390c97294211cb90c7617797c7030e1f7c4058837133a364c5bc827704e6391c7278e4907ce03340df85f7063a4164726867b85ca0ae488f431daf8e0bbc13d8e5f04ee393c5bc8e4707ce033417b8e61016e194411b867d0cf6395496a88c9063a3e8472882b71c9a06ac0d782af0db2390c72e86c31cae154498f52d5817202ac3a1874b2f490bde17582f6933b0bbc4ce8e5f04f209d47278e4901925b5a4cec2ef2f8e4b5472782711c9200b44ce8a5f1c8e11840cf8e551c8619f446c8e60a5ab0bbc05c80b7019211b4b6b8e5308ea11847248e5b1caa1ce433e91f11cc2158446c8e42933b017c065846d08c2396472990831ca90bbe17797d91b250bbe4ce819f1c8e052c96a899d033e391c063804b035a39740d28e4503563944be38187015602dc02f87df0fce1f8c8a687db047a5af40ee81e51c9a3924a2882ef052a393c27084d3056e0d0c730875d1cb14b5605b802d2d0239224ced7c71c86267496a8e60a95719c411f499d9c865f1c4ce94ab2fb604fc6c957db9c862de409e8e46933b02ac00a80631c86364c4ce97db1c85267609f80b7047a391c0d08e51033a3914be381ef03da267472657db9b265f1c063813b2fb63984a5581e51c9200b402f87df0ffe5f040c381a70a9e4b9409557dba5aa5f1e12397c7048e5f66055806a84d709ac72757d789be3982be3cd93016e08f40f297cca95702dc11f866b1cbe52ac72a80ab2f8e5f4abc0c1ad035e5e02be3ce5f00c64e7c01d95810c6226a24cec3b713395e4e09f8e42aee3052c723536189be138426d8e5523df39744de8e5691b3091cbe081a1034e06bc7238e451cba2364038813b2ee2364a46cc1a7035e391472e80712ee2364c04c91ef11b24d82bb8c4e104f609dc72f8e4f05d61d1c06683e727261f6c18d51ef835e397427081a71c8a01c40c380b9016e364c06380992aea47bc72a409985d60264be352d5815602dc11e96bd048607947268e4900e60bc4be088d925aa364a9b0c1e51c910bde3a3831a813302e405580b11b26026417882f705d639347288e4f26e206ac0d381af1c8e390c9728e5d027642b4724802d04ce017c3ef87ff1166508c2a68e5523e24c662368e52a3df01c498c87f10a9a00bc8f88e52a39f016405e92e905c60c1c17e8e4d1c96393c0f191cf04660324411885508e647bc72c86c52ee2395a46cc1a1035e391c46c8e5ca5ab08dc96a531d8b5a50ca8bdc0631b25153e0f68e4d03ca392400d854f0cfa09849b08e548a9f1534011801b2faa39542a8854f1cba396c27a90990f9a06bc8bd931d2f26039abeac4f308995f461788e6105ca393c130917aaf9f5f3c72682e3116a3954be897d388c2364abe8c2772d795f3e17282f11c9e398407284e922fd5f361318e48a33f03848cf57398196052cb9c57cb88b63952be4c4671ca55f1e72f82791c9d5f1618484f30e755f0e13d942f88b2397a8fac4531cbd2de68fa942f1ca2036c1b88b78af7344cc724507daf7241f2be0c3711ca15efe2a68132af7b392cbddc30b2f655ee600b8062af6f005c03257b386de3942bc2c36f1c9550be06d942f00c609ec72f97b32f0a3952bdacddf1cb150be01e942f04f65ed472f542f802a0c1c11f97b71cbe19c43358e55285e3982bdbc03d2f6b394cbd984531ca95ece02980db03420c1c05e84e51cb24714bd8c4651ca5) (ReplayFast.packedGroup 6 0x392c02780f71c8a01c400780190132121405e80bf014e201c4418e5101d20552244c8831ca203dc07d88810b650556bc58154813f02644418e5101ee03ec07c8d310b9e17e404f86d50f19027e04c80f701f2220c72885f9013e12222fcc5cf090a220c72880fb01f2008469895950e7a19cc72a85f91cae3b443dc45f98032026424280bd017e220c72880a51c9603dc722800f01d2135c2fc88811cb917e60278071032a029c40383dd073a510a2e7c8831ca203dc07d85ce8b7312140528e4b01f603e40108d3115f6397c2dc88dd1ca916e604c8485014a392cbbd8e4f2f3216e22e7c7cd0b6512263e49432890b02947258489090a173c72a44858912091c0528e4b0bf2121472684cd015e013c07b8e4500e2003c27884eb09e6397472b8e61032a1fec43a88c72efa16e612b8d92891303dc07d84891caa13c427585b8891319d472c8013091119d62fc84851c9a133405788831ca2029472580f71c8a003c27291c309ce39547308e5d0cb206549fe45f981ee03ec06586748b9f5dec72782570bf2364a242c0f71c8a12140ca81891cba391c27884e72f6a3952242c013090a13ac2718e551cb212260578488890b03dc7228071001e13340528e4b009e029c40387fb10ea173c05780e90026007c24282b5073a510c72e84f109ce395472c848988b65eb2242ce57099a01c4007804f0ff621d436192a9099a00840098489090a0fec25084311ca5173e26680e9003e13cc27a84ef1caa397472b944307fa173a57dc09904aa096c72797991b252b4e2b497d491b3006404c80bf019602f42748e5891070294bc24805900a029a404c0f901ee008427084d509be397472c8e55216e41e2402c80702a919d672c84e309ce16e2318d7c30e21029607d80f9003e34c412280a51caa174633b867f0f19029607d80f9003e091411e80f71c8a003c05245cf89120e74bce40a59a62027416480a51b250b2673084df00a210dc123807116f218c413d8e471c9e397c0c483e7019a1fe43ed82f6814b34c404c81330f5e1e3433297a281430cdc46c400f85c6006404c80a10592398400f800f048a1cac05e866b1cbe029472a8459062b396406f97d285e75e8c6c942c985d6393c37d80a5001e0b8c00f8099048a08f431882791b26397cbe7826188e63962052c00f05c6007c04c8245047a1fbc3388e611cbe0bac72788b504ee39642398d928143003c0508e6105e239341758e4f218e0b349fa40a1801e0b8c00f8245014213cc72a84e91cb2003c335942e8143003c1718019003e026405e80a1056a39341728e4f014a0984bc140a58e760cec11f40a185c6006400780210026007c69895430a62091404ec6752c59003e17180210026006400f80991c960bd417382ed1cc2393c72681f11cb2003cbcc8d93013a550c05082af06461cec2988d310ce65f2a050ce4b05da39341798e51013a0eb417a8e61013f14c4bcf409d9c960b9c727809905c6003c1798e51003202f41768e4d003e432419883d4801f392c1798e5105c6026405083dd05ea39842778e5709e639541fe84f51cba00640f88e5905da39341738e4f05e63944052809f013a03a40108013073a550c1d68e4528862014404887509121b0c9ff8e4903be003c01685d11b25028617a8e6109de395c2798e5507fa13d472e801903e239641768e4d05ce393c1798e51014a028404f809d05c603a400f87bb0e5e0abc15a82c9073a0eb47248e4503be510c4028809001e220c01685cf1b2617ec18a41f185ea398404c84e9231107be5698d3103de07c45a08e5b0046005422380af08e2364c13d806295a7008c224499d89aa137c72c88b51ca9251613c88f788e6397a46cc09906e239441ea92bd2bed0ba617c82e8902313cc04c82ff2f31173617380cd0316077c119881f1042205c4088e5d09a64e4c2fd80751cae426c2a685cc90234b348ef86691ca6119472f47e588ae395236cc0e5275919ee17f91508c630a0c13b86848acb0f7c06583eb1c8e063c88c973888bb39340ee83e385e25732067c0552ed901b60338e5516f2391c27380df00da396c96786010a32033c8e387651c92393c12e8b791c8e1d9472780cd0eb2398417584df238e39243a180df00a2014c04c83e31c9659fc72680730572450a1f1c7651c9e1d6473082eb238e392406f8630819f139c06f806d1cb6180428c80671caa2de472380530132397c05e80cf1cc2194c1f18e4f22fe481c19483271c961a14728825915f50f8e06784e701be01b472d86010a3259ec377830d0ed1033e02984e701be026405e806d1cb6180428c83090e4a392c2fa855d2ed901b60338e5500da117472f406d80ce39540678e4f00da0f8a067d1c71c92037c27380671caa20ac2b2907f048e09ec72580cf0c632de472383e703be033402980992742207c40e8811107619ec18d8e4d2f564ba42fb8e51031a06fa2b2c0671ea10f8e2288e52819f3984bb997b280cf033c00b83e31cbe41ec00b80671c9e101c72b807507fe394c72c84cf0aca118c72d456590562de472380cd259a4b3c33486711cc2392c3a4804f111e0f9c128914a87c7033c1ff8e5307c6119472c43e3819e037cbdb40cf89e2014c04c9589088a156472d80cf1c9619c472f846f1cb2037cb5983e2863b026417182eb06390f8e72f80530132037c83f91332cfe)) (q (ReplayFast.packedGroup 6 0x204c40587db111e4b4c03982511c9a5af4725406d81ba01aa002d4250592390c00296df0592037c03180172f360a5a002c82b0a9e1a3407f8e610592390c5bc8e47027a01b472e84e10316395483d8551002a00f40028e532eca0fe4725843b04f6194412045b98a9e5e3a2c5cb791c8e063c72e92cf0ad301b40a68e5a890b39545bc8e470ac6392cbbc86591c924e8c40e883b0909158ebe18489a73e113c729448587ce4b4a226c19923690ede47b827903de52aa1cfd2cd08e2396a18ac09922fe039472c894528b50a5ebb68e4a8327187432640ff81fe13e472f819325de037c6c984e90eb20a5c72582f386e6390c164c003013204b214bce4f04d2391c1f380ad0a9e19ac990873b0d864164b60425b87fe50c20c9c4e90132064c72580cf2f7602f20c9c09906124e0207fce5f01fe19ac0c98e4a832f5b54729419381320dcc7218055001d03fe72f84e901ca493c3ac8d312376145a07ec003013247fa053c4611ca9027e0018099025e15342b4809b8ba63972007c0e50cf5001e00380572751001ebe08e471b260dcc72584cd0132001c69887cd013617d400785ad1cae135c72a867d0ac60912007c0990f9a001c9728e452f16003a04dcd930132180493291e90cfa19acb708e54801f1f3405184cd0bea153440088b2800f0c24185870a8007000c72a80a71c8a001c26e84d72eea3972003c0071c864ea404d8e5d000e390c026800f013e0c0418382fb061239347288e4f1cc201cc0cb854f0ff621d40538e45000639542d688c31cad027e04f80fd1b26000c72a801f2f8608f207ec0031caa116c04fc09b1cba027c0538e45000639540038e43009a003c0108019003e026472c925709ce391c05e818b01be364c09d85ad1cae01d41fe87f30fe221bc017802d09020c547298e490942490472f409f8032026405f80cb017a139c72c409b8006395400f809b1c96027c183823d01fa153c727827904ee0bca07ec0a71c8a172404f801f0136392c18382451a6203fc07e809d020239340398651047a001c7218199000639542a8804d001e03a400c883f0ff618c44338e591182395c09e968b1c8d04069be915c81f71b5cb7a40a7800e390c05393a881f30bec12240a7800e390c05383072f81029eb2a801f013e0c1c053823c81ef14c408040a781f2393c0a8809f060e03dc0038e43032201c40018e55009a003c07d8e61014e0b2426f82751b26223c72487df027e5b5a07dc0fb1cb2027c18380031caa006404c866b09d2397c18a80bc81f7000c3188e5481f3007c07c8e5921fa09dc4a28d9281f3054404f830701ee01c40018e55000e390c007801901320394903867b017a397405384cd2aea09e436c916f07d636a207bc003000e007c2a788d91c9e029c13c90fc814f58cca0f86810f0e0402001c09f000e390c02680031a62029c04d8e4b01f239140c8800f00e219c472f867d1cc203dc11c867f0ca20084009801901325d9c07d95430a6217420c3c4e51cb103ee1ee87bb0f9e1c4c2788855017a02fc3fd40f981fa03fc2e840f7800e390c9d4801f047a0c1c04fc09f1ca1026e003976c8007001c72197c10006364c26680a70042006404c809b017a4ba4185858b1cc241e4bd0409b81be019c72c84d31cb9000e0038e43013604fc001409b899a029c00f8099013602b407b8e5f04da096c727917f1c9503de33882571c95026e1238099047a392c12d82531cbe393c334899d1cc1000e04d80a3099a029c32880071c86003c0748021088a153409588030006392c33e8671014b398472f93610149029e0108447000e390c00f80bb048a4ea204fd44f000f027c0038e6106125ef2003c09f000e393c17d8e4b001b0bf4bd9400781f603e400f8d31000e392c0068e55014e174412040a7801a39540038e4b013e02ec0108239088d003607480f71c8a027c0038e4b060e39441808e4d073e029c2a78071001e00346c9804b09be2012006c0f71c8a027c0038e4b060e39441808e4d073e03e41db80ad0026484c7288b791c8e0f942a7830d104e392413983ed15d5001e04f80ad0026001c123825322f5001e2a780a7013e02ec07b8e4500e2003c01080071cba13840068d93030e39548fd854f27fa393418197b2830f153c32c93f31c925de40aac7f71cb10036053804f01ee3914038800f0fea21843fc88210132055472a865927420034bdf843a82ab027c05d80fb01f2008404c8d3111ba47e472f8561014b11d472d40078042001c26a84df1cb2055472a4007809e153c053809f01ee391403880fb01f2003c01087f910425ecc2a780bb015a0c0c0038e4d1cbe078c14b93a11b26029472a40a7813e02ec05680f71c8a03ec07c80210032028c0ca8189032639747238e5121322de498983071cc2364c7278e4b04a6029472a845b08aa5e5c72c8e53299612bc2db40a5813234c48e785691cbe4284226409f81ee391401084850912395404f819523ca397204fc0190132121405e80a71c8e4bbc04f8e61233e393c3a484d50b7202fc4418e51014a392c07b8e4500e2173c47040a7813e398440480a682ab15a483c40a781ee39140c485cf013e39842dc80190132121405e80bf014a392c0278071001e03a400f80a70ff2201c43f815527fa1c5472686c3030d173e2448e55090a00848fd415581ee39140c487bb014a) (q (ReplayFast.packedGroup 6 0x5f3207ece55000a364cbd4803b009e040426680bb016a397c0028d93013203fc3b2919109c639841a18e5d1cae03f4017802d1ca6392432186c081fb0adc3b280fd1c96061c72482e91c9a1b144574187a7461f640c340fd87fa03f421d885f227a43f4b5e845c81fb154407e4187856e077c102862d0d81040605d80b51cbe00146c98099048e09fc13c8e491c96040473093a31046219c22d8e592322138c72e8e5711824c6c07ec0fd1c85040600281871b25013e01d80051b26013c72581011caa1964730818781fe5ea2080c03b1cbe19440808e590eca4c24841895328221322080c0051b26194408084eb08ce394c1ff924d089104060278e4b019f02641b78e5105fa019a051ce59013f0014388400d801a3942036d3a51c8501a68b18e4680cf016405e404f8ca200ec72f827928b500ee0028d930132013c32880671c96015c18a80691caa194c01d8e6080d30bec0028d93076e061a033c04f0132195432b8e611caa0bfc8e6404f809e015c0678e4a809f00146c9826f009e3984346809900da019c725868500d2461405e8e4d05fa44e4728881f102e027cbb5406780ce028c72a4067800a364c17d809900cd028e00297d280db00146c98069014e0014bd78d9280d300146c980990176118472a8067916a0982027c0051b26026401dc00f04c100361f58e46800b00ec72a800d000a397c02780a31cb1013e036803b8076001472f80671cc2013c06f8e5909e60404223403b800a397c0338e611022393c02780df1cb2014c00186510cfa392c173825500d220ec40e823303ba077c724803b004a04061ff97b080d3019c73088111c9e001472f867d1c960954173804f01be39643a58296809f019c73088111c9e13cc00680051cbe2de47238053013202f41718309060a0c2c7258e4d1ca209540f1804f0ca208cc40e883b28a25ee2027cb791c8e019c730830b1ca206341828e4d00e6204472780051cbe0c247258255009e0b8c2a7800d00d239643a588c9106e223c26784d306ee395c72e8e43080e2b4a033c00d000a397c03386510caa194c7258e55037e3924bc380ad020106fe0028e5f00ce194c72a86551c96194400681bf015a17f411f41bf800a397c00680670ca2194c72a86550202392a0aac2b9062d040603192d72eb501a606f907c80cf01a472c80051cbe019c0aa8e54814741fcbbf406980da019e00680051cbe019c05784e51cb25d4cbd84067800a397c033826b00ce001472f809901ba45fc1278e4a80cf02640338e4b00d2393c06e917e80d300340338e4b15aa2de472380691ca206341f281011cb213540514101801a263a051c0051cbe1d1c18686fb001a39643b6892312424422034c00d2df1019e0028e5f063a2de472380671cba063c0518e510202393c2a7874700d22322080c0671cba028c72887bd16f2391c0c784e1063a014c04c80dd230a393489c93fd103e208c065881710aa396438996b50e861b1428c8e570bee48c4bc840a389c2001472f8b791c8e0264bbb8e4f05fa5e62033c0051cbe0c745bc8e470132019c051818d0312394472297670e1d019e0028e5f063a019c727854f0e8e0a5c034c04f00a6000c41d8837103a496411993a31cae0774724840700760092033c099037d003604c80671c9e09dc725806901963964080800d116904060338e4f04ee392c04c8101037f0034bcc41019caa091c0338e4f04fa392413b8e4b0132001472f805300d2032c72c800f1cc219549d1882310ce000c27184e71cae397498d88c10a9a5e32034c0671c9e09dc72580051cbe014c03481f105ea39647308811020101a60028e5f0132019c727805300d23984007881102023962034c0051cbe02640338e4f00d25e6426682771c96013c13e8e49048e2de47238655274620740df87f5031e397427392cf09e239643f28e5a837f397c72586550df601d40f48e5709d61a12034c0671c9e09dc7258247000a397c5bc8e4705c60bfc17e82f91cc239447268655031a4ff426a84e126c239642b48e5c80cf019c72c80df214a001472f80691cc21d1c02980671cb2037c04c81bf09ca02f4171854f061a091c5bc8e471c920fe4725967f060e08e41f68e4d05b20f9c2c58073057248dc49391430e0e2d3a1fcc0051cbe1d1c171854f16f2391c32a81df046642c440e82b91076393446483031ca101a6002805300ce396406f8099037e139405e830d061201a414341bf9caa019c72c80051cbe05568cd977e80d30554033c24716f2391c0348e4b07ce0b24721818b027a019c036c06d1ca9019e0028e5f0e96153c5bc8e4700ce06fc40987db1f420bdc72690671cc1019e5bc8e470bf6019c72e406d800a50ba034c0051cbe000c04c80691c86116472a93a500d90a5e2a78b79116101a60028e5f00d2040622c8e5480d32de4723818b05ce013c0028e5f0e96153c12380690202396c8b984cf09a647ba080c00508de397a034c0051cbe01a4036c46f1cb501a603a8e5709d6101c0388e4500e639345bc8e4700a6000c69889bd2136254c85385570ca2598c1bb8e491ca2173408040058592390cb6f806d1cc2001472a9431002e01a2002c00509123962036c06d1c9e0a5c72a80051cb2158c725977b09090a5e0028e5909aa01b4727882b01962de472382c91c86062c026813d07ce019c72e85fb0b72) (ReplayFast.packedGroup 6 0xafc15d8f8c801b069cb10400985fe1d741a240078dee132a002c7370e7e13bc37040038dd2494a000c2f31c960b247218001001a02b400190ad1c925f4472680a12d79000e0028d93000e00040068e4f01ce0bac0018e611caa118407f4007801a4bbc0028d9301c2393cbe5800380020b9472682eb1cc20b9c8338e4a80030b24721800d0006001c000807d25dd001e04d8e4f000a364c129803b1c95000600180050136003407380071cae391c0368e550592390c6c980731c9600043ef87ff1032426c4a9854d0ca2002445940078592390c00284db09b2001a000ce4700e6392c1648e43000a364c09d809b001a039c727800300da395405f805f00d200047299083286e19442a696e7100622ca039c0051b26000c0368e55001a02b40398e4903ca4e6c3f780a480e70b2472180051b2604ec04d8e4f001a02fc05680992dae1f7c3f3914d0fb6027c726945100e6394204fc7e70fb61f7c436809b1c9e000c0368e55001a02fc82c90670ca219c47308e5f0e8e0bdc18b88c907be0adc7288b8f218e1eec361870c8077026c7278003000a364c01d908c8137000c1648e43001a039472c807da75201b472a80051b26134c26a8e5d1cc219f41cf406d8592390c006800509a2137c26e8e5925de001e73080071cb900ee0f2800d015a00146c98247047e00ec727826d1cbe4e6c33597d71ca900ee00680ad013203944ce8e591cc2134433e8e54800700ec1798e4b0006091c00680ad000a364c12190ff1c92097c1338e4f1cbe039433897cb1cb1000e1648e43000a364c09f806d000501ce0f080d2800700ec1798e4b00e6003405f80051b26012c8838027005e00b40018e5280e734c403980711c9a39140f683ad258e496ca4a406d801a0b24721818b1c8e4bbc0cc8e5d000a364c2338e531bbe11c472a91df1cb5000e72481e5001a02b405480051b26000c11e802507fe09d4bd18e5480d300146c9802f001a02fc0028d9300060264233805f25de01a201dce510592513a006c003013246d49d480051b26003472c97cb001a396401d80bb000a364c03696852f9101b6006806d1cb1003601d83011c9a0c24730800d0a9e00146c9807d1cbe09b43a3809b1c9248dc36186c51cae54ec98c409b80fa397c0f280051b26015c001846d1ca6012401283ff014d01f601d83011c9a0c1c72883091cc2003403e8e550ce2254c72b86c5013609d4a2c409b9c9a153c0028d931c92097c1f0916880fb00ec1808e4d00e60c1c72883091cc20b8c006854f000a364c02584df013e01f472b953b080212bc361967908625da402487f91c9220a496c407d80760c1c72883011c9a0c24730800d0a9e0c34362807d048e09d41f096c080fb00ec1808e4d06123984362809b09be0c1c72880bb001a153c18680051b26012c03e94591c925b0418c83e50e86061c723409f800a07a46c9409b80760c2418083071ca20b8c05d8057001a00146c9866f0cca08e411d809b1cae07a40df8c892a75026e73084df1c9a01cc18680051b2611fc36286e300fa1154729809b1c920b6415c8ad68137153c0028d930096000c69880490c864b7c114822706a60adc57883e10786442a03ec00504d2364a01dc057001a00146c98099007639648938e5701363954134807c813700ec72c80570132464a03ec03b1cb2015c04c807d231a397203ec03b1cb200340028d9300060264230845f1cbe03fc72d8e61089a0bac1fe84d700ea153c0028d930096000c04c87f510c201f4bd3843a80fb0bac2a78075000a364c02587fb10ea496441b87df013219449908e492dae5dc4175860722920f7c18d87430dfa144c2508482807700ec036c00511ee364a01dc03b013e3952027c2e502a900ee33881ef048900360028d931c9e00ec72f80a3001a39640278e4b05f619c41db404f800a364c12b806d1c9201f47268e4f009e44e440d913d0136033c051409b83c60bb4039809b001a396472780a3000a364c02580bb099a13c427584f306de397472b8e611ca20f8c2b2833e80fb003472c8e4f0076397c0028d9300fa5f22036c00d1cb2393c0518059009e00146c9809900d9026e0068e591c9e028c02c804f0076397c0028d930132091c13f82791c92392c036c06d0fbe206412693a31c9a3984279918480db00146c980cb000602648b68471027e01b472d400d9c9e028c02c804f0076397c0028d93013234c407f876509ca39848c285191c9a0bc48bf8e4b03c60034123827f0466392440c802d0fbe297c72386071cb611ac0cb400d813200ec72f80a309ca45fc725800d00b2461472681e30eca03fc730804f068e0d0417e82b71ca203f440d881f227a205c1f182951cae391484d854d1cc216b404d40fd800a04046c9400d8076397c3b280a309ca34c40ee80ff1cc2026402c91851c9a0bc498484a1009e078c006834305fa4fd472884b10976395c72984db0d8a0fec2418873105221fc14c83c50e2900360f180051b26091c13f82331c92206401687df14be0dbc00640a38076397c72a80fd01461d9428b80051b264fd425d81e988aa394a0eed0690a2d06fe2578516830f00146c9845f0a32181c72d410184ae44e2051c0a31ca903f601d804f1caa040405d8e5f000a364c07e81870eb60d0c3b28761255a098c12b8e491c96089454e932a830f00146c993f505a6)))) (q (q (ReplayFast.packedGroup 6 0x4cba083cecd03a2182a082c10b0212041c0828bb28217285c4ca810b13a939162ce8bcf267509361268a469c8716f42e28abc9c4b0eec1d14a8f951e3d8c3a38f7e951f1d2c3a28f66951b2a342e185bb151d37c66748cef25b633da6f2c50b0edd15b691f85d50ad9377e294856d0b61372629485e91d121eb4924856e9b271f4c0d385629a6309e4a4a82d89a2b5afc2a44d13ad7e5d1a2b6c52912de49242b64d0fa0b2091418496788ae31e142b84d0d8b1e2ec267cd34b0b6132269bb855d8aba49244b74c739cd23baa636c0df0509303e2b9856f080e13ac8534bcfac2e1754a744b898a5217a48e98e890f5a49ac924857526ee1ca4a884b798f0a1dfc3c581a4969f0dfc5e74afb8f121e143c59325292a5bd43414af1a87a5a243074aeb878a457a56bc6ab27c9200e31188029043038c4104867a376219a56ac2e725c12b4e37694a2959b1164ba84ab18f225d2a54ec4912e912996376929c94bf1b94a5d42cb8c5a0b2a161c62d0585231646290f289af135c9e843e78ef60f9a0d6c0e503590a563d78294946319f4be2400981ca0022505c7cd2e1109de13b96ba93cb1bbcb8049bd8c46443a4cec3332d59263e3d796ae92bf1b94b3a495180ae59fa1fcc17b07f12516373921692671eb4b9349278dca5bfa491c5212e29248606c8ee291ef1bc4af548e189ba55d246ec5292c512366372952e918f0d4c78648c5a706577a460c01323290d665058358917f0e1497c48b386fe257a458c5ef14c922be35294fa915b1bbca5e488f87fe10242a44883808a439a076c19101d9220600b8021025a02ac03244b78086100425b843090ff0c1436b9270847708ecba0845f08ae1144713423b847621fc23584631c5921fe81184711c4508ee11d902487cf1e043c483e68bfb4dfc2fe90f290eb544493548738a46555a436c4f90ea1219e834836a8b571e2c3c195330b5642e2430c3372c4d217e2f6922490af1c0c28d48558c364ecc3408309105120fe3098632905749bc953482989ea1cf2411c6f721dd2086274806c903f487c036910c8fe71fcc2a1481782a2585a11dc23b206d204e37a832b2a5520463ec9059075d202e216972f0865154631a933d06bd10ee21d8d0d0e0a344221dc6ff0e06342a118cd0f1a2a1bf4689404b80de012c06093dc835b13a40d6400b818200a402f87df0ffe2174037804b03321374a118551220e002c118843a9013202405e85ef2ddd20262f69218900f58a424d80bd100b17acaa848038e52494c37186eb20dd200624a830f0a62047c023803f26d51fee37f90cd26f11fe637086db060a1cfa3fbc0471bc9195632a8e651ccd1fd6291933b0b3a175491f84012a7615b48df860e8fe71824ab8860a85df15c40779028845f08bc177435f869e0d7a3f8c15f21751f9614287d9860e09123e4c1a707b5197e32f87d28f8b0f2c32f953283271b9c0c947bd86a223123b2c0a30f0e4aca1dbd1bd23d9099613283b68eaf16b426347158836106463b4713917e1f12388cc070b76303a387cccb0e1b16ec679470b99ea16ec666470783021f340d7830b0377057c1ee418b8f9a13d48f4895b2b2904ee09d818b03751b663ab87b88dab1574b6246c98a46125418785488cf75904b8e87248ceb19ac9a0466f8f56178c332c7330f9d197e1f883ef2c861f4232cc0592a91195e71384a51c4917e67358f2e8b9b17342fc8b048cab01dc7328ef1057e3c2a329d22d088918c600a801f023d17f6183920c8bf702b4a8341bd831606f22fcc417264d174e08a810f2871173e02391f68b9b106c99345b981aa02522c5cef72b0d15a637f95be8acb1eac3e94563a3aa1f4a2abc181007e05fa2a7c04b04a60b9c88344d3852624fa268c0f529c912262c2843912a243aa242c6c91d0a0e82241d1992b2a0eba22ec6f121dd113693d821d037d0ff674584a71eed0fee01f952887f303541f4c03f01210f9e916844887cb1e4ca84878c87c31a2c34386fb0d1a41921e1d4df2bc1099612c8264868351241a086a50d3633e21a0d4490682340a1dbc26504ae092c6f8439f8bb655421bbc6e927b10d1e3bc9068868318b4a2488ac867f039c3529478863b008c15682b3060a294a18cc49524290c5e31580a2862b1bc4bb14301803e004c11342fb98e618d217cd27b0c950bde280874c85e71c643e842e9864e5702164c6f106661dba15ec71d24010a66325878906cd0a5e2138548852b1894220868084db0e64088426b8dee0b82133c31107d2215c3a742618042005c08e425580ae0c24499424f89da4c3201dc03b1d3a3a3c15c8e96849b2b340828bdc8487090c75d81471b91090e09c813f1b6108fe21c865e84775d042338e2e8453188c30e86b8840b1b9495496dd0db507c6072909083df5ba463641ed8a461e5c48f85490aee07a6209971682db0d3c100949b052651840b6835e83c70d5c08792c0837f1bd43264197a8aa5aaa0c3c2932e210556209964c82030a4c7ef40ff8b4e151207ec32b07e9039e352863a81a70e2c51840cf835e17d2065c6eb054a1b82053d36b083e009431582ab0145029608d9481257d028e24a921a8143086c08d8366813f2ac42e18b888137036404740998dee4cc203ec6f5042a5a5a039d42b0282053ca26406d86164c42034c9e5077e0f144ec403b80763f3415e8f908077) (q (ReplayFast.packedGroup 6 0x88c00d892511de1e4ca0787b891df23d43c9805900a60fd43dc860727f623bc2cd956a8247087417040b38dd24ab200ec3dd07d9006e11188f5016602c400c81230036007448d913b2a7e4af41b283ef07ba05943c594f492374cec846966b121e015c02992ad12720a34142868d03f2246a00ec223003a1a268468924803b048c00d88f500ae014c00c801122760a34142811d04324ab400e859d0d11007600e88f5003644ec008801902460474485895d1bee15040948ed380b201540299419193e433479b4df792ba048c02b8053051a0a1410c92ad1bee242c02c805502523ce46e5845b1e7d37de48585770b0e1a244ae401d8246006c47a805700a60064008801d0aee18440e6811d255a0a3414286410d12243e2cd858511f91a26344922727aa1ae200ec01b11ea015c0298019002200740fc890f222204749568219051a1a3448dd4f1119a224c1c589011dd24ce420c89070dd223e2487c01b003a07e447a805900a60064008913b023a0fd410c86031ff208ea00ec05700a60a1200dc1230446015c029890f1bee3b4c290891f0aee41f448d828d050a0074008801b0a925b6c32188230861246e48d839711dd41f683e908d871623ba83ec369043207e42a48ff988260e2c774cfd312013b4e48781230b4e59b4719cff906c937de48781231b5f23fc02a80531216090c28184fd12f24e644a6490f91fe048c11188f5016202a44878925121654fc08c81d325323ba42818978923b02c4054805500a659b408c81d320fa242a487c1232cd623d405880a90232074c1fa41238446016402b8053121e048c2b888ff0b3e08ec455918b050a24722b8c8f5003200442b84123921e23d400c8011024615c689d811e8247243c091805900aa014c2d4823b1156462c1b1878b0ae1048e00c80110245243e487822300b2015c02a80530b5236ba487c22300b2015c02a8053121e36be11d807311563b4c477490f91ea44ec6fb890f1b5e38cc76bd3ef0f713b4e8c582849bef23d402c805506ca0fd43c58785231e16926d7c05900a636bc76b8ed308aa36c249ec36f1bed088e123805700a6004400d893d24c6423492a87b90c82088c360493d848e02cc054805700a6004400d893d255a4f8486d8264927b0e241bd893ca14f429c1b351198232429c945510f825217e2885c1191ff24a2a111c0110036088c83f8226a21349e41f850db85a6436c1a150eb80b20154a0542238022006c8758222a20f1bbc95650eb8022006c92a93cea11b423412b93aea1cf047c1b350db920a089a85cc05508aa116c0a390b90a824fec75d50cd88ce371285cc05900aa014c7738607193d42de08c8548a1631c1449b50a78f1615220bec09302f9258e08c854a8d2f1a5c4b149718d3e1a3c4b8426b811a09aa850c603277923d647a83850706242a549c05900ae01545498f1e9bef015c02a80531bee0dcc6e04ed19f5e3b42846c053275e092c6f3c2511bcd3b9e02a80531b873b9c6e18dd9827a376283fc6f125593ebe02b80551e0f0dc41b78f069da3015c02a89499da23eba47ac8f5129141f62d381ee91eb0e2c47a507b8dfa1d32833c3770f0e4a92825c25f1c0140ae0e490da906b1e2c73582ab076905b6448889b109620d4424816c8d3b40ac34e86a919f540ae595869316592b365668e392cde40e2811c23120413e8e7d182571c15405616990ee97531e243c2878b0d0e2ea4a0f4ff98f1615125e9c27517a53fbe36d86e1060a5b927edc30316f13f6634682c901852b368988acd1c613f4e3ce833e8e03141c8be419b833648ba27dc70109f61d327e6c0af01253f2681090150d8a3f4a33dc67b2c8249127d0c1af26fa0f5a3a2c7450e963fe27c8d49505b533f667e8cff0d42344226ac4d522113e3606d83f4965320d416040c381861a94a2286af1651030ea2580c316613e16219842f1eff1bcc9f44f798f9e0f7273ec4532e9d0bc6847930107e90bae818903d089e4122139c27322a50b961728fef05e23f22172c2e505d63f6a037c06f00ea39f21fec3fd1ef1238603888e09cdf1e34735c5310a5e009257ccaf916560e0462d4af987120e1457c4a5194a20e041c48a9894a329541c28a508bf339ac2fc8e6f09523cf20d1c611034618227bbca7f0ff13d9e3e9860b104218227b1c0cb09de49fa55fc5bd0b8a2afa7a8c59b0b0a2882797c5110ed53c3682c82848c57169c73d42a38dd618ac15186dc9b5704fc09c8daa9d6f3adc0a38dc09c8708441b442d785ae0612642d4c919d921de2bd88769513390c55285bf19090eae0b180f68217069c1d58e148213042c0848a889e170f2c1d747998f32499c49f4ef1843e49aa775c3731f093b8e81a8fd90d8a40aa723ce47212d063e0c781991dd93b461b98f289d9b14a42b74e9d8b8a27ea74bc37f138d3a3e95e83d6954754dc2e18aa29d1718a424e86e29cd3412c3a38ff09ccf2cf41be89be9ccb1f44b2187d29cc300ac063814300bd397e3c6836501ea4b7a21dc0e50a3108c621d82309cbb0fbc94683f49cb7142c3b784c701ae395272cc78b0a4a149caf8928a9caf1e143c486829cab131ca1684c29ca71a4c30a96ec9ca3125400145018a021d42727c033225644da726c72924a5392e0d0971c9c9306842b14e47ab124f9a53fc72d24a5042e53f810987760f1454d40c18182) (ReplayFast.packedGroup 6 0x398a8afc01128714546008960a8ba700442e943e580220f9286ac01121a90af600882bc8cf7004433d51278022449a8a5c01125bd4526008968c801f0044007406d802201b28a2c0112ec1450e008959aa2670044aa95131802249ea895c0112ddd44a60089606a23f0044a754e77802239da875c0112851436e008965ea1a70044b2050cd80224a3285cc0112c9d2d6e0088b5a8e4b004439250a18022555246ec01111b9426600895f2a11b0044aa04f1580223c5283ec011269d0b1600882c4a0ef0044a84507580224eaa2d7c0110b5d2cfe0088b3ea0c30044ae7505f8022522a7fcc0112be13ebe00895429f4f0044a1d4929802224a27abc01123413c1600893709dff00448c24ef580224c3a777c01125d13bae0089312864700441914ee980223d5a0e5c01103953b9e00892569daf004484c4ed38022481a768c01123493b3e00891909d9300448694e5d802241d2703c01120ed02f600880bc804b00440124df78022417a6d7c01120c1367637888c49b234fdc4ad82c29947022c16f4c898bb24a9218cc5d929ea328c2da42f38dde1c6424a831906ee59f43c0830305e52e7e00887190dca256c3bc877b10be0bcc3e786db2c8216b419e81c902fe40ac0c097050ed52ca638c91a90f9e1e0c3c085b32592257a571c7ad1912372256cc79312b5246630a87a512312a4e00880b92da2398a539c3f3061a534246fc38511bd283600887ab0cde5bba4bcc6ef0f72004438c86ef0ef21dec9e382f30f9e257c52f876b035e0c0c8be4971856a5bd418187d092db188cb1d49698dd239324abc9572671259e30b8ec892bb1bdc04682de92af2ca444d494d84220cac1b4828f225e0fd249ec0112c8a0cdc72e491d8f1e46ea48dc79112b5243e00892b302c64a9424a86e5075a0edc36f90990a1e243604084c692170a9453980ca814f0044053842726d524269518bda920f241c1d692b2920f1ba424a80a30dbe188c8f44903a54a5c7c3c388fe9203428448f48ff892a028cb7185b491fb0044735969500491b4e2ec87870f0216c4369892491f70d6c1a9811c91eb00448de48f3802217647b3892491e30044a5648ef80220824af886291cdd23b63729676878354cc3bc8783079615943ea94650b621ee449d86ef0781233e2d287ad12de57d49bb46578bb2182a2b8c5e90add132e394937c85f71bcc26542d7883e150a111c1e72df504ee00881152a1502d6a6d86ab282902c6595839715c502a632b8d9c80b3042ca1f405788aa3ed202ac6191f4d00b6016813a80a700ac09d401b9b9a052c77640199dd63bbc77a401191ea004405480530f2200640e687b92cda0464ade82d706d1006647f8019003623d41118339061a015448493cd0d5616543a888bd119e53c2029c0190716015c2d48019141a006c05a88f504460ce421d805900a64f3411d8d911dad015e00c805511f6015c00c805511f6163c00d88f504460ce448486ab0022073418685a511fa18443cd84f925e2536a02bc58f003623d4111833912121aac008830d0f3a536c46987dd0ea213e42ea911080ab0e2c00cc01111ea0154029890b003254fc02b81192b3216940e681ee80af0064485801111ea01540298073278a07342d34019aa7e242c00888f50032255cacc81cd255a4fbc7738417083625349db89688033004400d88f504460ce405a92f7023210ec6d74011803623d41118339016a015402980190022015cb368571121625e417d80b1023e07bc2ce88ff087654322b8c22311ea59b402b838b0f3a006c476833912120164029857103f209fc10c890120da23ec2df88ff0b3a489c45593fb255915c6b368057071623b402c8055003200441b48363023e1e1470385bf11fd02c602b8019002259b411188f505f6047c290801b067202c4054805900aa014c0e9918f0b3a489c3c287af255a4fec87a86b911550bee054805500a60d9403993c5235e43aa02bc57100aa004400c8057023a0bec02985a500e515c6291805700aa004400c811d05f64f1402980730f221ee405491af0a924f0c2d842fb85f6015c1bf88f285f754fc02bc01b11ea088c19c805900ae0154477893906d20d9413f945705f6242c4bc895d12d24f14094897107d63ebc79442fb8036088c47a88ef06d209fc02b805906ca515c058924303f224e42b882fb07d63b4217dc01b11ea088c195830d278a5b0c47889011206185417d817395b205cc76748f9827e04f46f048ef91de246c476890f123a006c47a82230672242418694f111a61f743a786fb123a006c47a82230672242418685bf11fe171447c80b3120e51b437e890d12061eac492c5d90f9d247600d88f504460ce4484805700a61a3434f828b0432240248dc38b11df0064008811f11ea006c02c805700aa242c4ae8129123a161c95688ef07d6246c492836f1e0a42e477f49259236015454990b91e49246e02b805500a624f46dd48ef91ea4ab448581290036088c19c80b50152015402981ef0a7e150476985170d13180425885b08447088c3444697843a1bd4a984571843223d419c88ef0ae21a5c477c6910d3e25b22b8c8f5067208644b3401bacda006c47a805500a623bc89d83f50c0e246c2b8807311f6170c476491b803623bc47a83f50c0e1e4c3dc93fb128d23be477801b173e1e4c9d848ef803623bc9e092ac91df))) (q (ReplayFast.packedGroup 6 0x47045d04aa58b8617045524af98ece50dc3424349816e0f241a448c5920a12ae96c84ab15f21eac34688c50e3e43cc9bf90e30dde47ac1838b11278217f4162836b0d4a2a82588c68d118a1bbc35286af16214f0634683390eda3b9c94c4af995f24b6635293c4a59f0e141c589ee95f34b3c4e8c6a526561a3457c89d0a59f4b3c66f52a3870a4a8a967d3b30d1a4eb4a909299067206844f083dd118e48da871c68d1b3912ae35586a5278612ac5a7c71f23a512ae35286ab09564f0a3d9d159051d12ae25587b30d4a1a349958af995f21e4c108964b183a2bec1b147b389561a944e8932b0d562d3a255c4ab07164b3a255c7b327664eb435289590955337e1c2838b25b112ae34693c50956548494c8339034230e61ee89e1815a08e453b44aba78a31cc61c90e32782337c4f08187070a21342e084ab185527865f4839913c14f1635593c3871628da61cc38518714f061c28c5699bf0e142dd8c4a996f32dc2dd8cde98bb0e1462e53b38d4a352a9d8c59b0b1e283a9d7c1cd06d54eb61c486a5071626a267cc7870bb233e449253ab815e0d129d4c2ff05194e96210941ca73f03cc08f539b810e131a9cac041008a0612669ccd329b229ba9bbc5e926ed193e379864e884b1094a0e53938bbe18329a5c21926954e0e73585b0a7030cac89d5371945a16ec50a4c77a6e232b42de8c76a6e316ecac853618b925b3a9a7c3f10c163b4c30841238dea048a9a5c68d0c960a64310c61f0c424a7258fc0ab06852c4e58f85bb16252c5659085bb16294d06b1f9526a67b07443064a29838e176c30641b9837206cc0db8a28a663560c10f532faa720b72327c68d0c9e1084494532ba5061a34164d66905922084a4b4e478c3e391a513d22909891636513858d141d4c9e0118017044d336e1848a76996732cc66d53258a4215d2990d43f09da4c4a98fc1c302b24db2402c52910094c6695596cb287d4c4e291830ea62337dc3c645378b761704581439b815656aa058c537073602c44d445378a6e2732987c7910a461e32986c0390a914c263b6809d0f6e1dba980c52f0a62127cb4485b49eaf4b7c7ab52f98f0e189494e8544934b16142cd89a4a5e31bbc72d529d82364a72588cb050b822c42977c4c70b6202047355295a52a02f2974c50901794b963779472a5c3044c8af52279246489a96fd7130a8930e63528c38a5b31a944f749e18d4a2782913c431244d4b5e3b6919b05112e9e02495788b134b5c4e38589174d4b5e2bd859313914b568d99298a3d71a0c342862523d54b3e3528a3aa59311fc93552a3989616fc5484cd38b8652fa2ccc1af017916062c08cd30b1228b22c0c5990b0228827b3c5df1ecd4a760898024a51b1694415527f8bae16c4ba19111092e126ca8b40f782ba03da93dc4f5228532ce2dd8cb2a4df315c4b58c5c95732aac2e18ab8a4cf533cb0e4959a57a0d4c1b18209042e592c3c984d112b245442e98623022648da932d74324a525662688958a4b30dfcab752578f2e20ac89d92a70aee0c341dc87b510db4bf446985c90fba21b488852558a564542929c35306c642f40b08b5b2493073c920c33707e948ee4659063119a229c2b495a312d548de1a98363042e42f495e923181e2047a917d5050e99486672c854492032404a2f5217867249b43b686ef2165485638b926ca427068488081d289571bbc28584aa9bcb1bbc6f247f38a421fca906c59d244d1fce99d859d0fe53b362ea8ecca40f142c3085203839a44ec953928324f206bc0d39111291a06042ab8916a40311fc91f51ff893a1b6a607c5a92bea303a8fdc08d030147e611c83dc87470f14831884b21ca17241d151f58eea1fd21d1c3a302a250fa8f7c6ff15c920ae0e6882b2e5547b6395872d017947a699282b2a3cb069ca1f50dd867a4372366c617109e214444a8833114618e4a3084a70d99477e0248df6a3ab169c48f519f8f222b643dc86ef233d473e19b8325017924f63d5893ca39b5bdc3e84835878220d28e3c7ab0f89471645885d9020d470e29091509ecf3d9c3e751bd8a7e044c8af878ca36b152485385270a4a086c106802495c717a45714e65865a02f21f2c78b0f1257fc14b83e49b4304fc09c8db49b3f1f540d083d483a302bc05c81d089530fac73244a391ea1b8a054c5f9027e02a46d084a30952367a8d4c5d9296e12c493551a58bca199639d87d48be31eb42f88664a34338f409f8f44a33f0464b5385a72496474c277947aa32b039489d493d8cde24f28c9d0db2275464620f8024a31b122c21d4969892a25a28c5ce7b24d546260d58574a30b0a2c9018286807b0a2c143803d240545f68b985750b4d45ee0559328a2ef012491d5173abea552a8b7c1192b7145b68e29736952702dc05c81a703422a4c73184bf03013e260d3955a9233147c48c493b8c620d9a33dc9330cf516ae2d5893b0b6120d61e588432a9a3e2419b81d2878317641e042c5a6fe17941624011802220d28b4c01128cd1c060088700a2cf0044b224e6f802239ba735c0111cd53d9e0088f66910700444414e5980223962732c0111cc9397e0088e5e903f004440f48078022201a410c011104120ae008882a90130044404465f8022197a3e2c0110f89458e008946a876f00441db42f980220be2226c0110899093e008824e89a300442684e638022) (q (ReplayFast.packedGroup 6 0x1ddc96f81131f4e100483b45f185121eac32f85f10f8a434c19b83f503924ff474443d3a53a3fe41b442898f561f5ca358c0f0b9e19bc1a983d30f56172c05e921f0bbe44343c987b90df216bc3068ee91dd6036c26293910a523a240b18f4d013a3fe414445cf86a61e4c8fb85cf042e4afa607c5291d1217a4607924aa8d71f5c3c9946b0bbe487c8918ca915261ee2a35c7ab0b5231dc9f0d3eb004211049f04a8388824f6a3ebc7930a421f5c1a98ab1150618947795467a892502a3ebc5210f261f5c08c854927d6107cac947d78a421eac3c98e891b9217a4925855d27fa15d43eb84412a2219cca24c355253a0a5c83b522f8b2a166c0884b578f56197c34083cf079a282c39980bd039251224e0cb570706270282bc385071627ca43bc38510ed2e3619a9057171a30f282bc293070a2f92820c79d0f6a234c3ee88cd114e575430b94a70dfe51b4b8683c5245d2b2e66485c315952ace37f88bb11c65a743a749979432170c4cb456595662dac0d9905687a70f4c74a85649fbb1d3482086c51fb9392672487d2a4df31cc9374985871626142df89fea5c31eaca2f879306c60d943c6821725c1517e3c5852728a3149447851bd8f260d8c1b282172379513e1c28a94a89b0854734c32b051d1d163a28e68a36f07348db962aa8972ea41b241f7846e07daa14c6f7285151263d587cf0cbe0fd4399833721a551161c5931f941e170c4c64b0f841e24ea580c0ab263d14de29b8b0f0b7a2c02a21cbc10b762eb2a1dccc91812310ca068b6a998b19bc18c4b67998a33345b381871809489e08c91190a92088491354398baa0e3aa1bc1af24f150ce89d832b28631be4956542f87160e244d7542da2be4c3aa15c1312972149c2a254298f260844195964b2cb62bec16d54258042127a54bcac714c62a5ca068a86a847139c274937ca84341dc4784ca58bb249aa0fbc2a103ed28862e0898490ef2f8c621459390ee32942c98a20955b1eac479492ba84224ac55654218b86171463a4cad89ce13a47bc4abd86fe29e2557cabd155e16fc6564abd8b76170c55e5293a43e4a4c886541d89d21cf29cbc78b0f0a4e5c72b532f83561f4a7c8c1611e9616d43c58e949e9705842db4ec79f220a225f5c6f1265e26725a2cb4517d52ea63bf8ba88be71eb42f94db99b720a322f9c0bd244217cc2b74c4b9266312a6ccd54d1086476c8c041699d8e05a46cc8f4aa8335c743929244a82b0fbc1f881c31d91312e33d80ab0392417a5c1c3851706312aa08c8050bd2158a0c5c18b0ed9503e1c28cd0a8170e145454ef3a53a4af21d5c35b07551636779858ca7ff0ce4147828d0e720c1c1f750e78046008400b822721cd4ff608581a727f7049c1b253f586fe4fceac6958a97fb5d542e08c3307762ff29f7c38b070a27e25f9cbf316ad4fae9ec821704124f429f3c237274d4f9662a85bb18850e3e402852921860e3a9f0c52b20514f769ed8367022a134417753db8f160d5c81453d986c60da408a9076a7ab02b405580af03920f7486a53d1a0ee04ec1b253cf870a0e2c4f693cd8b7627a2668d5350b8633426a4cae518cd32a61c2838b02de170c4f44c77870a2a325f1cbe3169126d64f989b5030e27623e4c353213e2ae43e490bc97c72f940c38c3c972b2f8c0c38c2c95730d4c84f9271075d29be1b183650602352249dc355127529b65368ab906fe29ba55cc5c506fe2e52536c5c30b820dfc5364a91985617145484aab95562ae465444ab98ee12ac355869b071628f2995cc1d04220cbcb484c77a65631dc34d86a509560e2c51953b3870a0e2c4f853ad8baa1fca9a5d32f05b533e63c08cf8a6571a6c255837f25b30e2c4e752c98f5619bc3c684451751494e06a82dca44f083c6fb51c382323f2c88585450a4e3972365d3db0d96467e2e492c8985f0ce494c925313c2071c59f87210ed92f7e1c289f493a317644e849f5871627d24e8c10b0fa5109630d84248d630e1461785c5152d1abe2cd8595145912ae35889d109561abc5ef911f0716559a88fd34b12723a0e87a8e1588460d5494e4bdf8d561ac459dc37f2ab92b6e4968b3b16fe061c5ef49d18d624b62462c5e10fe51ac6462868d13a201f43588e1515b538b63c891c293a327444624e239d064fac71184651c59385699588c499bf0e2c1c2899e98ef1bb4956499b86fe0e2c4cd4a7186fe29c262bc1a90be92fa683b8b4da53a0d92462c90511892c4629085b10b6e4c3c2f58e1495fb4cec913844105dd2a965a68c57030e2fa2462ccdf118a2a94a9193ac954b231425593b30d1a0dac8cf93ad06724a64a9081c3187123169d9868d118a4eb419c9299038e073c4f080bd0e4214243b648c589561a349d68339253254840d090ab242e01b44f0911f0e3e036c1ee828d06a6148c98444ab8956231435595a689572c4446284ab0d5e1aac5528afd154a1a3425588c50d564fa43798c76a78305642ec856298ef17041c28c2e95fb08641c28afc954b2a9458886ab0d5e23142558c77278208642e093b716114f06346958127d21bcc9e08401105648fc2d24c778d561abc58888c509561a3463b8f7f16292a9658884ab118a1aac552452d8a5a3972552d3b715494f16b1e83dc9eff08647bf53c3870a31429e0cf852ca6010cb1550e382420002588c8c50d5612ac3c7837f0b82) (ReplayFast.packedGroup 6 0x1f2419389e0874f4e64a054335866a09b435a84ab05120f5c50d877303aa148c2d3901d1f021514034813d29723d1219ac335095609b435a8b4f0a760e9c29087af0b0204642a4841324d24fac0fc888f052a45f437d85c920ca3f4c62e45818a421ebc1c28a8b153a519c98785658c4e2d321d3c5210f5e0e9a29dc5210f5e15dc1d3c8eb0be2150a144d37f0f561c7c35a85fd23d505560aa95bc84db09b425582890f3a1abc1d385930f6a23344268bdf0a7648dc94688768a772d9c2dd85c30aca4a344cb43a78d5e09b4144879d09561ebc2c089590a760e9c3da88cd109a2d9c2e18997254e44ec9f59279088214ac2f091888a771ebc29d487786d62aba357c26d0f261604a2f86af10ee4af484f811902263fe44138a89083e21ca43bc6af28be09b4144879d09563d443da88cd1196213443b81130232265c2e289bb07160e8c52449bb97f22a74a2488f090ef517c1b2836906ae4ab443b8ff88d5f517c13682890f3a12ac4ac87f50d5e1ed4466884d0aca16f42df8997023256f493493eb082607e4aff833f1919265e5438ac714c6061c567458184da2f7a2b2cb6f19da33d40c38c0c851309b4144893d0aca0e2c9b845658f560a243e2879328be4b841aa835707a61ee437c95ff02322a72144c26d051215942c088a98b4a2ab22c0d3c30b762e422b2c7ab0aca16041a992bd023621e6089942c90ef57fc37c45818f5612022b2c26d05121e743d58793095616043da88cd109a1dcc2b28353257a427c08d81130412205e8af93108acb15942df8a968ee704648b780fe8acb28b41c18c508a7716a49f08aae87c30d4c95e81131c590e9e2c7859b14290c4e220868a84db0e9c136879309560f84189853b0aca1dcc92b87b9246e1be4a2f92648ee7205c3ce905709561ed44659063119a229ca5383b924ea0a4436545658a761dcc2d28565105648da3b9c7930ee6517c413c7b924ca1be23b9d5b309561e743da88cd1126427c0fc933918b914ee1a984ab0aee0d642c2859b144a287450f86170dfe5a944fe945f06c60d942a192df0412044c8c84313848e12ac4cb88270b4a21dc1899257151a2a0445443138956265c189879d0f6a233443c88931432576420d906d0c6607e43b993590a7521de255899713b620ac565887715b9209e255879d132e1ed446582471376297492b8a8d0746517c54285c517ee2a74a24882706c92a36b4d94a694bb12ac189879d14ba277625587b50746232a4ddc79d132e57a42558add2e2e575420981f9214e56f41b1811b20ee4ab44dcca9d0df1265e2c2859b144a27744dd8a1d143e0d441e282930dfe185c24243e1874e09b450d85a707c20dac91b826d074e286c2d383e106d60d4c255879d0f6a2334449945f06c60d942a181f90412104c94e80e7083e2a82413c11311e10f861238827132e0f841ef84ab137222a42dd960493734104a538b8b0b765a8a4cbc4ab10b221dc46bd5c719e121de3ce87b5119a224c9bd958e90b332ec2dd8ce2904f517c2a192df0a8a04640898777080250821f0c79d09561ed4465906306260e146278c4715d62fb2189d36f119a229c3cb94a70dfe51b463985672b7e0c4caea83110526209a1d3c3e104da1fd44ac83a6902f12ac9b78797259e0b0c91d95d90b86513a2b2c4ab0f3a1ed446688d7112620bc42c92cf0586265c565937b0aca310a1d3c247137221dc1d384ab26de2334426925707be511482088171503170c1c58990902f300c40b9156874f12ac3ce87b5119a224c42688a7074e2a04565913b254e201493c4a81a6f630245b582932402497a1d3cb75182e34041498351102e0e9a43bc4ab13b64dbc466884d143221dcb0b815122ae29761c28bec943312ac9b788cb20c61e5c1c2926e93b73174255879d0f6a2334ad98877909a224c9bd88769373163c2cd89b9276230d44ed8a1905261e741e295c88feb167429087f50a851fa63c9865922a10f863f483e1130b16a43d793e081ef1e4c3c686250ba60d9c8b980f71ff11fa613683e112b212ac9e9879d0f6a232c8318a9f0b522a0454e8ddf0b920e2c4cb83c521d10f864ac826d0fd214843d78985023256f49f583692bfe104c2008625088207e4acb95f50aea1724926955904ea0f847e98c90930b1ebc55f8a5d0f120d541ab8b1107a612444c24a5d8f5e0d8c8de8ab104124be2438c79d29b51fa629087af0aee166c3f488eb0be34b7c08982ef22be1964987433586a62ac431286271de509b62f8826d0f5624f42d392ad0df20cd443893eb092214bc2d885ed10c2459a438c65f0f8a4ff454e95b522ce111419b83f501c6036c11d8433042e3e2a19ad2e128be0b5ca24426d8be20cd413687d78f562ab42ec85a506a60294987951d22bd09b63ce84ab14360dac3da88d30fba1f5c546826d0b7e16ec281905d14b91f5e2d383530f26148c052891f128e044c7d345c78f1657fca2444fba7d6107cade43358be21eac19a84fb0b4a23ca27dc5f10f560cd4240c5230bb2364ca7a44158b0a166c1c289ea866b12ac91785a70fae10543ce87b511a61f7424085bb0a0630f482e8334890304441cc8c4e882b31dc0b384ab0f3a1ed446688d31126229c3ee84fb1706185c9bc937b26ea10545c6833524be120443885c70a06417462247d78fae303e08c92188faf1e4c291891f128e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4812293d4b92ca204c21fdc35321ea1e4c41340919c86046cb25832b07f6149c04894950a7517ce2c7859b13d117c63599580882b166c2fe43e98d663dfa03bc239063e0a1201ac0770422427c01a43358b52425a101c41b083227ec0948c6e806b01dc10880350406390c195833507f60844721832b066a01f4048842d240a44ec2d483e8866b00fc01c8d31050902461958e43042249a408d85271a624474048420380ee080c19a808a86271ebc3c4831320ed022e37b82111c86596c1aa84b3240a022c16fc2e1082a0b7a259c95d04d6105618f82b487f7084476594950a4d0cd603b88230407080c03b83352cb61e1465493eb08824f6c1f185a884070fec19a820287d3596c3c4878b1c8608449f5811507d2149a101c5a504050fee19a80350b4a0d6403b807d085a596c3c4878b1c861ad410884ab0f3a1ed465488d327d604543ee83e90a4e0c345ef93ef07161d44a3684ff14050fa635a8d310ce209ec20884b304750cd603b965b1c860844934811b066a17c41ab87850f16150c3f493da866b01dc721811b042249a4b2d8785006a1ad419a83e90a4e0c3418f83fb0df61054255879d17be4bcc3da43fb8fa23e841ea43e9842234c411c866b07d202ac1ea87d0866b01dc721811b042249a401a86b507f6149c18684150669149eb2d8211050a45640329353015a2de21fdc0771c860844934807d006a1ad41238d3107f20fec29385770c22286a293c4ab0d620e2c1c292cf13e641044fc43e3a47e5444a1c432d8f121e143c58411299e1a2a13bd313093e02e40939320806b01dc1088793006a390c1b1832b28522bec9a983f907e9080e556838b070a4f3408840f78f162744a7a403584ee01dc1088793006a390cb2d8afb01ee257400b920481ef1bdc3c98afb194641da01ac0770422149c03e8277056e1e4c1ae82470ca212ac2168e432cb61e2c3c28afb0a760cb418f80f704061a9c9ed84432a2200d49e985f3243d080e255807700fa09dc10885271c8603dcb2d83550f1210b43178ca9022a428207bc42d06b21694a5c90311e8a0e2c07b81e1883610644fd4035a0623e7c7ef9043006a07841018815229a20641f19139209e28c47e246a78b52487c8918e4b2da24e4a317c98f08820a5411c926684ef01dc4a680770422149c3c9906904ed149e378832f1d8e4564170427780ee084413b91190a4e1e4cb2d878b15f614ec18685430aee0cd22f8c59d28150cd6255879d070a0cd44fa946d13ba2fb213bc077042201f423e8277183a0cbca4a962325ad09de03b807d08fa149c10893650f26390cb2d803d07a615043c2878915f60ffc29d9559283e09dc27488aa8b2702e498c452780ee08443c984ab0f5636742938e432cb6046c3c58afb230a14ec19682770a86164c28985a7159a28c42ac87ce8b2719bc28b8acd14624df42f2917e8b031eac40b452780ee01f43d587930a4e2bec03e87ab0a4e11f46ce821126ca390c01e83d30a820ffca0f87330a760cb413b8517115514ee10887b326a5149e3c980a12b5d03ce399916680ef149c03b86b30432547c30d959f0f2624e487a969f01e6011c3c583550cb2426442a85b08a4f01dc35982192a3e186cacf87930f56149c49c90f501e6011c83b865908462d5c08f45278f5601dc359821927d21bcca8f861b2b3e1e4c25590f5213e0da41aa835715f6011c01e82390a4e047cb2983ff29ae1bec29d83590b4a3f7c7cf879d17be1ed405a88d30fba0e2c3a782b9136d14ee9ee85a9243e177c54983d48a4f4d94211842b00490e9e3c585270a4a3fe41b3426d9cb257fc9f5407784da1ad403b8339253254840d082c5058e0d4c46392370a4630bc35a81d301b6038c984828c858f548419c86b518710b1638f937f079a3b9c3b64289aa424a640d083390d6a27841ee871f266624cc90b40f7ab5a170463e8129140101de07b826d00ee0b1435a853a80ef160413680f70d6a12ac2f88289074e142c9728de52c6a237c37d8721061a01dc83285c91cc632a203bc4ab0a16237c62e879d0f6a2334453884d105e164ca1d89c1082614d445289e500ee11fc1638ae50c5e1ef461043a786b210b41d345f18d6a4e3c2f892e51bca1c848b185e1291a0674b0b45f1895610b42f883a789561e743da88cd109a1a9c1c28be30b820e9a43bc41b08322fd2353c3d7095631745fe94b5287517c61eb93b10b1e166c03489fb083240122c0c26d01ee16041a985f12ac212ac3ce910710ee1ed44668893259e0e143538c2d0b8a2a52353c6172dda1a9a43bc5772d4e166c357c585131217144fe45fd8b0a27aa2f8c7930a424cec491811322a1160607b826d0f26391414484150b0204648b7854923fa565c0a8841309561e743da88cd109a164c1c29157154a5c5c5f6459389561e7462e9717148a0e0c633458185121ad4255879d082a1ed446688a7109a160437792e51cb61bec23f83850b2643e455283c515ca2fb22c9cd4918b91606255879d082a1ed4466884d070a2a4419a83a70b8a1064b8b8a94874f2e545a343359536171461940f7866a03dc1b58ca881ef0cd413686b5095631dc4c28bc30b4603dc3ce83d70f6a4074466806918e6224c1d385bb0b0103de35a871f0f5617f472b86830f0e03da2c0d37b189e0efc46b43a7aeaa0e6495d433584da0cd41b583a68a77) (ReplayFast.packedGroup 6 0x285a5c6c6c1043a4edc57d426f84de2cc412c8b8c84df09bc12b8fa31f8e1b147df4bf384d2098c12b8f8297df2bec5f6c60707e92f8e6f58ded089e37a202bc0571bfd2e5618593c497270b4c9564b91a6c64ce202bcdf9089e37ea015c02b08ce116c7d9402b80ae3eea014c02b005200025c6cdf31bf92e2e14687d907dd2e0e1b4803924092b367118acc96ef08ec84985b296eb04fca038f3896df05041b98e0096d71e2c2d94b67827e2d5c64f4b5f9bb2327a5abc46708aa3cda3f2c7e507dd2d4e3018b4fad1216ca5a6c2431697051c09f96cc9693011c0248368965f3a64597807f027e5b341214b4781822d1c23384731d512d1e757846d1d492cce34c86a119652cc671a8e0b0d8a3902597ce99018201fc0004b2da8064fe258ec9b10b0e2c7258fc609115613c48f84afd93622c7457e81291e752bf658e843916592bee072923495d71be4a6184c495bb26c45988b1d166604a437f8f48959f41447f086c520892b2e22d904c95934294032811b06d1146e37f851a958f4494920808e958b15042f9c41f0be515fe56285970afe288a562ca2f0b0e335255bc513155f517c2a18545083e044c556c82f11e12a96a2f89391432150a54dd14f22a60da23a4c51304751d163a2904f1fee1d248244a9781762a5605790ab26992a4685690fd06c64e341b449fb8f260d4c95e856513f52a263c484108acb1e243128564950f30645bb4a8582662d7cb6280b7015602e40e383f30c1e07741a14a818b86265253ec51f0f524c7c30b841b2226170c1a8898094d730041498b6494c7288c66a81b5156d29761498b689493508c5184a458dfa2b12518c43b29a60fd2512c4c50df1288605d9146943f282c7ce41db86c60d9402281da9433190c70a8362942b344467e86ad0d32285459785fd1a152856356911f165d1fde02387f70042047a501c09101421b02500cac90b86331a4fed0ab29a502869dc8541014127ee29f878c93f34ee410e853b8a760da24fac3f507e249e417e8b1e93e700840b249f194fa170c5da49ed8a46105420085b6922324449b092da83831e6c0e049dbaaee276a4f5c7dd20b927a618487d08d631ac49bc40d181a217042dd8c828ae314a43d6857093cf490c9fd49dda3ea48324edc7ad28212766ae1857293a3274461285bd186d27462dd85c11851270e3c4835706aa193421084290049270659b85bb167126ee5bd85bb16f926de3d580f70f1926d637f8e70838318640e040a1843a02849608fcb085641da4cfc5bf14d5260e0388e5d100d248e37993e32e0d23ee1e294a68be720bc1b244158a46557ca1f4055a0ae0e1420a85f300a910561c288fb082a0e2c4c18ca12c3208640df85c513cd23ee20a80550aee470c6504415870a0e2c4dd80550aee12ac4f789b7082a483499989232676104c4fc937911220e241bf90631096221c4cf89c3136a00d4b5388fb258a27c24dbc38b136e01524ddc38500aa17cc1c289bb194201542bb8415241a248cb0c965b0f0a19649ed4415882a01524c4c423085626224ddc38b00aa0e144dbc59513d9265e2e3836482ab0554934405580aa08524c4d07706c5261630d8ab0925319cc2ba48eb888222fe2d49028913b56f421187b28feb2c3c1a9909f257a42ec11092308f33108c83b4215917e58620cdd0ff2d7a49d20c3d3d7213202620b7d269023245dcade40e780fa085437a844c80ab015482b40d198ea16f4655405581ce0e1402a816f194208640df80d10fea2a2a073cca901a30e14255879d11d61ed4466884d02de1e3c02a854d194200d410c8621130a26249e785f7219e061c49488d30fba227446688a70f3a12ac30c86fd26be1e64073907b0cb619743a78e8117e603442678051293e066ca53418796a631ac0c38bee93131eb44c4921f0bbe1ee4549909f0ac52626453836b1312265c2dd8b4b189a134c5f349978b764f0a4c4cb49187e30ec2698be4930b086437a8985095a1ecc200923e930b1bd431082190b5212b43d9836307fe1e149ed495d8a0641ea494cc63168a529a475c16f0dda1adcb1c8ca082df4b3c255879d0f6a23340b7889326f51a6e7a78953249505beaeb8ca1070a1e7402a84ab07164b3c34d816f11d607a490648eb8b7e27b234dc1e90d35237e3d785210b3a2bf202ac05520ad231e10888af8de20cbc22646b183f2104c3584055870a015242ac5c314411c26376908680ab1e7402a84ab0f6a23343ce84ab194200d444993b3071618644f489eb0a3e1ef44ec909f03f208648c192ce82fb04cc96894b90156067c0be46a78d6e55fa34dce59216d039e30c87092ce501563ce84ab0f6a23344498055194249a4ade862103f2104c07392ce8c43086434d444d85b60b8482c96b080ab1a9c0b78ca10f3a12ac3da88d3113a0e141c593b313e627ac02a8bdf0b8a441c4f3416f871605ba0dfd2b10c422ffa050d365089a06fc3c480a0905f1e2ca2448278c36391a40cc6ef21b9205e3d68f668d3b22bc34e48158efe2bea403c07112511a6e83a922681ef1e1407b40718c3e4e92037c07100dd0ea61d48fda8a9f1494aff44898192153a0e0c69b0911031e06381c08fd314a440340cd819a5e5202ac7a500a91ece84693d88d6325745c996648d4f00d4650462f823224e41369523286517f6359861b0432567c49c853b808e)) (q (ReplayFast.packedGroup 6 0x16941ac80310f261dbc3b383eb1302088499682f0930329bc1aa8227002e54644554763932226842d2835900621e4c95686ed0dde1d543b18a6f085a0fbc3c587851316395c4c049a193220404164803087b311141ec90aa8e4b073c39249918b4a00c41ac89910f26149c8f089a115a609d4956875317fd26863c9803102021694622835913220fbc8f08527255a1bb4377875314de1af42dc842d0f161e143c483611f3a43fc039909b0c8a268c75389a0988b41fc0184c438f16490c2d9499180ae00c24c0d6f32ad525f6b918ff08203310c0188527250636a41fa83f1257a0d9416883a90216284c2d283591cfe26544c8898112fa12ac0804a13942600c2621c03125324a0c1b0890514dd308696585b098331e4c9084c0986c6300e1aa87e497ff52843778b83885a2dde54a8abb163f0dcc9768f3e952b2a547004abb86e6372a0f5c04503d61e34441861f044d2a567db84671f81284e02b83f494030f348a2492b925637fc22b8dfa9257117c2388fba91f32aec1b88f2b0d8a3bea322c64504a2095c70946459c0209a47d24579952a3802178c2f106e60dbc79242f1a4c23eb2005ce131e323fb47fa8e9b04ae002a031ce011f7a116c7e0405f8192094c18d916b00bd015e3b092ac806300c402b857900c6149c2d28b1f0c8a2e0a031c05700c60bc402b480f998e105c64b40578062015c2bc85a51425006e47c801a86931e4c1a48b5b1806203a02bc03112561a5c500402b8056015a12fce3d1f3e586c12f90fd1fed284e58f8a411322170c509492ba76e24aa58fc4ab1429290629391a0946b290c5208a13146a2c1e3ce906c950b31141f649ad935a02a4583451fabca10ca256d0ad21fe0fba018c7930a3e12ac2d28359006212b42938645141f0d8c1b487850f1200e49cf464584e60a045ca44ad953600c628f84ab095a00c401a8645169214ec10c8211085a10cc91b8a9c8c8b0d642d290311c7a55ac23396f3209100c601886450a751fd62178513026f0ffc4554031826e12b4018933f0c95191609b8645006304dc10e82210a3e0d6425585a5095a0f7c3c987f5150a17dc9db80971d6240c471e956b08ce426c824904320f2139425380210a2e047c0718edf1f0236cc01847f58a3e04dc1ac84ab0b4a12b48188e3d2ad6119c824851300e241e209bca0f095a169409b842d04074ab425d8b1e826f12b428f83590b4a12ac09b8e3d206255ac233904920f2008400b93b4826f04dc024842d08664e24af241378a3e0d6425585a5095a38f43c99031026e0d4c0cd956b08ce3f14824907909ca439c9c481dd0b9a03941298ff6826f147c2d284ab06b212b48188a0f1c7a1e4c542956b08ce3d1482490790046008400b811f044e3b7c9c4813704061fd2507c51f06b212ac2d284ad141e2ddc29d83590b4a38f43c990312ad6119c82485132de641e427287ab0ca60d4c54e4b778f262ddc024842d0866008c834822696ef38f4818956b08ce412452496f2941f147c1ac84ab0b4a12b471e8a0f0a7640c4ab58a7d08ce4afc8249079161f008400b811e95e348141b44a7d9c7a40c4ab584672092144c54e9078941f12b42d28793141e0d4c53e8049086647dc1ff819b0f622ddc4554a7d8a3e16942558359095a40c471e8365008a047c010956b143b119c83c9048941f07e4256851f06b21694255852723420d643ce95d50feb283c53e8a1c895b147c2d28697161e1fd401a8219127243d4902878b008e12b437987e5064a0cdc54f934f038e2d7405e4a959f6e11547de47f58a3e1a5c35f85a513f21fd4621836306d248145ff878b06ae005c0238923152a2bc4aaf8608952b2a5460c83f4952b30241f882fd152a308261ec0ad18793116510883d22021462621c51f17fa1a5a61ec0b703a530de3798421095930d617e86012da2493c7bc4c339306144a616c79306a639ba322c6452559300e3dc85af0df11a5e35c80350d81147e28f869706d248142d28359002e011c01c803f18052e567a283731f891ab63c28e5728ae03cc21f873c8d2f147c3c985a506b2149c6168697043208843fa8a9b2bfa1ab40f78073023e008407a809f276e42fc5ca84492ad52e560e7861b259230cc1f790ff14422e54ab24c33a65a0d0c05d82ff2ac91ab652389b1137e278c3568100985b30b4617d1b3266930b660b852706b2169428f81ef00e6011408f8021086646840618211224a300eab5909b20f230b25bbd3410d09227e3128685299e10423d2c4e50875147e3468c0316ee0d8c1b4834b0f0a0d5490285a506b2149c01c8c2f0bfa1f94192851f03de0fac25496f704623d1c09f8e3e8a3f291c5118a17147e1e9428f84390c321bf444f4c2f96ee0da4902803f0072011c00b85270b4a300c1b187890f0a427c35c8c1703de30640e38c2f127a0a148fc83ee985f1ae413c8c290476426c616c4c5154530a600790790d15306685589fd18412dde601827f0432085c14082110d7248dc2d28c190a4e027c0e3893d13ce305c1f780731442047c01080f5086611145bb4c21888a08ea60cc5a50a4e07bc60bca81142d018e1b48039225e3ea40314c0981c2074c05b834298071b049db8aa297ff0d8c3c2878b06d2186c3c9920513f2005c023907912462bec1fa83ef10423e725fec64125592fe63368bf7a45a42743294bf5995e) (q (ReplayFast.packedGroup 6 0x43ec93185cf099a50ac5ca44cd8d76498c1f783f50342181c26696bf025e15e2266c6bb099a17f684d8acc8b9f269458e457996a2104c35d869d0aee2bf4a17879d29b6234c19f886916362c9c8298b04899b0fd40018223128d1076080820d083a0ccc3789283292e068461e90ab03a63ba407182dd0ed64724a6e441d8202086c106821d0006024435d85a7128e2d444558513083e2fa2080c0030202426c22e821b041a2fa40108793080246d41b085811bee150c2b2809114061ee416983ef095a1f0c185889e87cf42ac1fa4101800611745c9821b041a087400180910f26040495686f707de0fd4b5f84311bee0ffc25683e7083a151436083610d0a3e9c410830b1052182220ec5410d82512a1f3c101255a000c048821b043a1bdc21883ff0a26169c36088aa860b13f42818a0482032e4c10d820d043a000c0488793020256ec0898361060a150c360878317ee36ba182c00307ea088e301926a8203086c1068df72aad00c650d857e80071e4c0018a0f185e000a005cf1521921b8c03683f4800700c43c9895b00060404018800b044614ec14781930d71088e01881010432085c104821104460656216843308021ba452980210c521b841828194844700c408080030016085c1088223083a169411d4223a1361124225930b07ce008405d86e3023e088c1f7441d8202086400580032de6173c1fa860706b21ae4ab5400b8006040401885a5001614ec1b1909f06d20a3c1428785240a19c411c866b007e08ec20e896d0dd20fbc28996d101ee0f7220ec6eb29cd002e08080310bfa085c10482110016188c216843308021ba490d802114fe0656156811f2579002e00581010422082410b83590b4a17f401886230006149c3c9823b21360654266828d0cfe10749cf8072899b188c3c986690cda1b8c9cf968307dd107611d82750cfa11cc3a2841c832b188c374921b098a29fc1568ac72579002e08082110412085c01886230bfa0d642d280030a4e173c0599249012e10b428b96d107de47b426684e709c6139437192c700de55ac13a857900162dd45b78dca8017002c3ad8abb08aa00bc7ae903b032a12222e7c00313fa0fd2001c10100620ce41958325000624ec29d8363213e0da40c987850f125834902801707b2173c12286b90515173e19c85a506b255ac11d8279185202ccb6843d9a1365464371400382020ce4293821904e209fc2d28359000606b61a08b9480071694080827f04e20c9419b83390a4e00c400183eb035a02cc0e38993017a47b4342843f07b106b61ac85a503a606b4855819d28a622ac22283ff0b9e2a52001c1010062169419283370672149c9a781ad0b4a09fc138862306b20b4410b82190f2622ac84d8003085a2a542e792bd273e047c3c180f10b6d173e2398a7d163e119471b40038c460864001921b098a19e42e79306835b144c41e81ad224e000a4d1c239017a0fbc24c88031441268684d86690dc526760c990992371266621690992435128e28b84e9224e128a4c9c5172da222d42748684931b4c2c37148e18a2606b452940c580c626344c88dd31c5e368c7098dcb1c76031417388e09323116c1b98f38931b3fc471b8f3f206e3d8482382e71d3223824bdc97b1bfe11ac7da497b88e2118c6fc4101953604023adc3731e65097e82a8c9b19963cc4679410180621e4c4ad875b020224ec1ac85a500625154061825f0a76290481889a3083626a23adc10100621b0429d81928203040401883530f264af4022811f01e20ed4b3893428d532c2c87c8b0c820300c408082698dce4ab2080c10106b216940618e3d14821aa413482571fee42b47e24667860a0ab2113c993131a26545838986844323d436e410182021694360864104420874107803104521afc11387930a4e0d6433391410db9199e33586670c8a4e7c03986a992f6170c4d142278062038498386c1043a1d6cb3c410187ea00c498385a50d822e3432191b9213608ea018c0310202089c35492990e4744bc1b446a99536089e080893b0062089c11ec339051e1ad43f242278202427c0188905132200c4080893b133208f43548d9b06b216944d086a90062040449d89911332267411e83590b4a14ec1f78821044d1aa60188101127626444cc899d047a1aa43769530847b0d642d290fd048208f4a8f8723016e30f43b68de50c0a10b4ab5909b2c8d26764ce96f52cd12666080899106b216944cc49a18ede1bbc21685cd08e51aa6080899100620cf449d82b306b2169402e8c1911561aa421683ff16a21bbca8c8af88d5322ac84d84730b9a1bbc26287672646023a239d031205a11cc7144227aad613942258e57044d0176b0d86a90956305467f8b7314720a4c02e8e08933324ec4c0852704ca07bc5ca84ab13612646080909f020226441ac8c4512760acc509803106d2449402b8e8d07de5be432289989323040450985a1038e180c6218362930343f4b7c83f284a726049e58def04a63e3a4c0cfa520963e1a49aca2109e248923b1c047086514264ce949707520d8a080c03102024b548a94227a0f21394225893521cd040608089911342169401882272a420ce491b828d060e14243b6975f115514260d080e303a6142486983dc844f264408089a10b4a00c43b189810dda29bc1aa8227002e0f6445549818ec6149c08089911342) (ReplayFast.packedGroup 6 0x3d341ecc6e307de4b1c2db4349867e4bf451d43058452169c2a092ad24920da472192bd12725b24104827f22921ae449e83ef1442002a0c8c19109a90b36238845b1d550b261828a2d09fe27fa137c091006a000c114826f06c6064c3c586b90a860d8c1aa836902362fa43c2878b213e169c95686eb05920a14b0689a108221b3c34542c9a49209e44d181c707e909be048800328be150c00180910412085c5f4802104fe00d42d3924907ea46bc47e4203a1362632048c0350f26256c001820306d20d8c3c2878b0a4e00d41649455018602442a0826f04ca173c5ca409184060d8c3c580030a86080c048909f006a0b241b183550f121e143c585a701662fbc1378acd21360b34985844b2bde1b8a166c9bd0d0627d40e381cf23d90b261b480030d8228640c94203806a1e4c4ad820284d30b24941423da1364c2c9544203806a000c11e804901220b34101423d847a000c01a894525360c049938873016656ec08d944111ea0f644a38bef159908f601a82690d81080e05995f881234a6c01ac0030122080c1b1836906aa046c9568be9006a107c70a86f9047a080c1b4800301220d8c01a8e150a824ab408d835517d2107c37c83ff0f121e143c5852704de088c1328ba90b9e1a745ca42238ea65cb201ac0350406000c1b4811b06c60d545f483fb24920d241428325044615e45148497017915e6101857887f7000c01a820306c61e2c2a18369213e0fec1fa923d0c0650fa1fdc349000600d410183630f16150c9568369023602441aa909f05661e14293879307f617f48fe890506521b643b08097272e0994566869d2136112c4d689351f923c041b788f88bfb080c1b185fd01ee00d22fec091006a080c84f89f500060d8c3c585430c060da491e943e87f7484430380e513ea0d0c1e683f08693000c01a820306c61e2c2a192ad06d2046c1aa87890f0a427c048822304de0d2414783f507de1f940e38603060e19ac7bc4349867209e4325867c84df1e4c548898b07dd088e001803504060d8c3c585430c0e180402c83f08407000c01a8793040609bc10b82092a420ce4a2f8be904460b1c14686b523c20d242a2860906c244b43e587b08693080c137803500061e4c11191fd2532071c10c85410c064af498c42c7a532071c19c952104121e4c3ec8307127a0b1c1a98b3f0691088e137820306721e4c10495210006517c01a95bb06c24a642a186070692149c111909b0055088e13782030006517c01a92990446150a1a4c2750fb202743b6426f8122080c001826f00920b349cc95f884df000c4a38203006a024400195bb06c2044c2938793095a09bc29f8349120a07ac99383fb0d7a19b4015c02b06e6040664f8b5702010fee56695190ed90d261a48905264d0d26137834921362b343b090ee869309bc8778761159a111417dc4f124d509be9088bec8407000c1378049059a0244001803504de012417d8203155e50c2101c04905f657e4360820285f715041b29077158a4ab421186f884df000c4a38091000656ec08d875b069209bc10c820905f62e2c33e92ac85f7000c1378209006a56ec08d8be904320d243ad853f06c2024497082fb051a0c9444f909b15d64ab217dc27104720fd41f781c707f60f72137c34900061d6cadd853f0aee024435d8361095a17f4107826f0f862b32137c09112761e4c04885fd0c361e343d5879505f6149c566909b0ce6218c2558a1504de2c2c05489b092770abc15980ad016e02ec5ad486390c626b456e8ee316621ed4a17846711a61f747ee486384de0e241c38a428bfb4ab437c85fd09890d2600180352b76024408d860707ea0fc407282fd068608641048be9255a0d244dc4821948e1a8451c47c3a596426c935475b800602445fe95bb0a7e0d84089811b0f261b0435c820917d215945fc87b90822124437c46bb85a2456a01ac003006a0d8c84f836906aa046c5f486bb08024c4a35dc03506c61e2caab80028753376c1d48b5e87f32bac8ad43a9827a0406a0b8dc4818b144c51884b109ca104201ac003006a169c9cc83a9042e082494c90ab21662fa408083ff1156000c1d48217006a4a64a9081010b4e00c49cc90ab2166024404b83390d6a09d4104821703422fa4010812f123e082410b8be907fe018c20084050042517c3c983611cbe1ec441a87cb2d8e031455d899107f10ea601a8905006a000c9cc8091264e52140804035800600d42d380310752086455b83410d72251c71e8b5110c51ab64dc87b88cfb17f45754509937243ba01ac3a9000600d42d38aaf154d0fe609f8f3e8753000c2d380310122040402482cd01861b048ce852717290b36107824188462fa2080c873000502460018793012204041b1909f06d21424293878506aa0fe4120867d0f724e244a586bb04ca1a742e783a9172a150419082d5059a1ab4b7b83f10c0e2b3484d89ad1dc63f24598846706de3f0a356c3eb186a18349668acc8cfb0d8c1aa836902362fa42d386bf128e2d4420f851311550fe6001810106d2046c1b183550a12427c0489389129619f450188150d5a0fd41fc82d88d5b1e243c28321066243f4356951a87530fd41f783f907520b6233ec78b0a861b0432c8ba88af3000c266c369213e4c4a20ecc3d07d90406001845d00061074080821d03f202443c986bb0d3a1ee49c482d307de)))) (q (q (ReplayFast.packedGroup 6 0x389a34ed56b2806501459646838d0600d601a845508ce4022341cfff1c2e116c7fd467f813a373233ec9af136226cca6a89aa8ca7188c31f461b841e186c31f464b8a2610b40c5463f916e4954012462f9b5a36c22fec6bd0a262b3209acdd5026a37322f9c18b0be611ac2318e388be738ac238902e8a4f02e488b44a3894613f42818b0889472c8427f8b0288e7256ca59437586ea26c42ca89a686eb166c2cb8b22801746cc39140038006002c61783688007002c0018115225e453c14cd24100c9094e84f83dc80bb06bc549400b8016000c3c985a7039a44ec2d281192b7a06145a487b9158a4b0a024cf3f25da372a005c0030016017402484210f65012600583750092000c02e83d908660ffc129829887b304642f94375800601741298369021e201c0058b490006442c129805d08660ffc14cc8ab09764ab202ec00b000609648e1825300ba20ac5a487f484df03e41474259885a11f408c910b23be1512129c00b0006094c12c864308424f6212cc253000620ac0058b4900ba1b0435c8527155e4fac201840104de084412c8299080a100c01080230f26294c4cc8f4d06a60c7212cc05d0d82000c005852727d6100c20081ef04b201ca137c6c1155e20ac13781ef255a1ba414cc69717e909be1b4825982ea16da129c05d0006002c129863f2559094e3608c0f0859088e7098ff108b63fb2005c00b0446000c4b1835900ba20ac3d980211866062a111c00b276e002c00187b3044608ec84d840904a61acc61042538016000c9dc87b3044608ec204896321b22f0c00b80210046149c02e87930d7e2fe4338866d087e0d4c54a825322ce07240f78b1f059238da129c23b213643644fa81c30bea16c2111c0031056017428993b70017000c415800312c60d64005818b00ba000c4b18359001655ac062c4e51461002e001800b12c60d6495686e900ba1a3436086b90d2e149c9f580c50476426c338866d087e131454a808522ce088c1b4807303f2290c5238a3914960dd41b7945c844705ec0f78bf4818b1ae431286c11462031427284e90f061e2c5e983628017000c02e800b039a5cac86c84e72cb2145a005c00312c60d6402e851303160174289879300061ee436086b927d6088c13f821107ea0fbc37c81c904761894011909b087e002a111c05d0d721b0400193eb0c4a008c84f823b213619a4338828506565834137418b88e6062c23284671c79062e71b846d2091017602e8253000616942d381192c5624140218ac508620ffc48295230f26062c9fb95f88317241408c962b008610c420281cd2a4611f44c0879312b64a2c95f878511ee43bcadb93292586088c306952d0d0e062a129c05d00062414129811922160f642a24253920a0174883842c80bb0174129909b000616942d381192232223c0e689e5236a58ac9ca8fcd0889094e02e879312b6000c2d285a7120a18bc08c91190a920734b1591b50f061e1c29293952b6e4e64956919d0c1a024c96182232a36062ca96405d8c96017400182532b7a0d6495686ef04d21e4c4ad882b06d62414251825925320ce4a9093ff03860b1461c425988e612b499385cd152a096414c44a38dde09a44ad836b242213943aa84a30bfa485c1fa464b84a6000cade83592ad5017600182532b7a0d6495686ef04d21e4c4ad882b06d624141b183552ad6192c2398ec506b21734132805d21fa1db2325d211051e17f637796f323c61d54056939680bb41c4bae805c89475bcc27291e30ca61eac9ea42538946426c001882b255a1d841f7879312b6094c83f836b120a17f435a8449259610242d845fd8d7a4c9c33689350889128e3c991e10475094e3c980030e860f7c88c8359120a4ab48f087610ea61bbc12983630d6a300a129c23b0d7a19443388253152a17347cc8e2920663fac9d182f5019242ba1ecc52500920be69cc8430853340c4ab58a1d1c7909c6869965684df1b8c37c42298532046c17c42038c0e2b3204ecf4108ce3cd201ace19089e386a001c003006a2b2454d83371f1902467c0813d1e8900d63c9803512b6024401a8003045209bc1018b49013a4d941b1909f06d20a3c1aa865920ee58342a08325066e107c25188aa813b024411480030406082426a8271051a2d2413780350f26517c5f4862907fe2e2c4f0886b0af20d4c04e83d88b9f46840a781411b9915e689083ee89ab2d242008be884e3024419b832504e208241018b490452000c3c98be900420ffc20f84d50af20d4c41a87b1229515e60488003040608245a48be90042517cba344a3ada2128a26ad45713260d942a088aa84070244114826f006a000c101836306d20a3c145878b06aa046c192833717d2091426a909b0932124c28b8acc840708a4048820904062e2c048822904060a341048217006a09bc00189e128be2fa424e84d58c461e4c20885d10cfe5d7c1a996e50dc5080e01a8203000602441048217093a2fa2101c091066e0c9413882d10412085c114826f006a000c3c984d528be2fa431484110af2080cb068353106a4bfa2bcc6290822264c21f80bd0a8628a42d344d58dd21322137c2111cd108a6001826f169208a49b28363213e0da41aa83fba1324c4a182c66b050908a60018035012209bc182945f0a8a09bc5a480910422000c01a821904122fa4200945f0d7209fc114879306c2) (q (ReplayFast.packedGroup 6 0x16a490280172b12111c293856e805308a404e80030f2614841728209042e2fa41ff840b00520d4c5a085428053016404e822900060b94104821717d2102c1ff80f3005209fc4a9851308d2157c58842e581e608a44a984cc84532a7c0798059013a00a4289822905ca0d9417dcacd0e4622aa172c09d00b20c94079802904520994104821717d2008400185130f0a1e241a982e485eb380c1b78e1e84cb0d8c1458355048908a60018337064a09fc35c909f06d20d8c5528a1902361e143c490772c3a125c2ae80bd0bd64c92079c09d00b203cc0018441031e0c9419b8443017a25640c8c5a90bd6377a0c7c56515620d5c1aa83d281e7027402c80290a2603cc0c882230432000c3d7818e844710b4566419180061ebc13f818f86c604363c58357117d03ce04e805900061594558835706aa0f4c00b80f3215a09fc89440f3813a000c2b28ab106ae0d541e980170f5e4f6c3c98059064a0cdc014851306d21504b0e8acd04f201bc07992850659027604e8a9e81db16a49e9864a813b000c086809d257a0d943c2878901da254c58840ed813a04341b4802906ca0d5c11180ec813b00a408686bf0006046c089809d2262063c1b08e150451063e35f85210a261e4c1b18e5d084643045a08acc813b00a408686bf00b22a442898003018606443c2835506c24a74132818f07fe128c2348fc31c7215841b9809c832300a402c811b0226043435f851300061e4c1b1819105ea08349ce922d07fe157c23442f58d764c9c223419180520434076c0590f26483c076410d80b22a44014800303220da41b28357021a2ea411183650a26030c06085470ac219fc6d082c905db0dcc7e1419180b2000c014811b02260f840c883611c590646001836306aa06443608251253906461b1835500060644220929c83230d8c3c4811300061ebc548852120521a2c2a080a105fe064c35d8b890e79016654f800300b206441b4820905d90b961728acc85db0d941ab87890f0a4af41b492ab05cb4524588419180b200a40c8835506c20a1417287d9083a0912172c02900b206441b0828502360a3c83b87850006110411c866b07de474499281af23a6094a166c4551f350646089811b00060d8c87a8e2d0193082403fc6b9171501661f380290a26000c1ef805906d20d941aa8191056e08747ec821b0d822fa4128945924c6128c7f98fc31c723b7417380c92db201fa128c441175106461b2835706d206441119327088e03b2111cfcb1cb906461b2810d17520304955410d86d21b0432192aa80b304341b0835506a61e14089802900061e4c94e8059031e254c989418f8d7e044c29090290a8208a42fe40598f121e14290844120522ea42a086c103260fbc50f8058821b044c08d80290a26000c3c98363021a08747ec820d0d8238b494e945924c6128c1ba90490a82587c2fe410d86c6044c08d80030a4200a43c98e2d03d61e04086844716820ffc8609326821b1afc28980ed1cba108c56640edabf217f2014c029153d03ae8df85a90ae501be3d7915f0d15017e77a96a88053017c014833d000619ec19483390f2601bc05c90ab07e249e412992bd008a445c1f080eb09d60bea075c0eb0bce1b6427b40eb89da15cc39189050d7a2b32060cb490cb101be0148329067a02f403783f1033a3bd4a1f406f80520ca419e80bd035e479202fc0290f2617ca025cacf031e017c02583731ce9017e17a82ed1fc500a606085a90a660fbc1fa81a1215642cc61e8ee90e86000c2a683df0f260d74091822316921c8c482907f12b64ab41b492bd06ca51ecafd930527fa1964123828927fe5c6c39c875300de00a402f8b2f027e1f7c3f087ff0ffa03b41b98ec101d6043202fc029165e1f7c3f3885d0fb62d3402f8f091e064b4c77e405f8322116c172805f1e2d064679b8f4326363cf2037c06f04a20dcc7028dff1ba206446fa42519b4e36fc9718d951b6e20946de422380060fbc11193fd07ea068461e8e8907b9088e1fa83ef0342048c00180c10b5242ac8598c3d0f264af484f804507c2256c39c87610055030600183ef07ea068461e80c107ba15c4091d1bf2ca204b2060c3ef07ea068485590b3187a3ba41dc80030f260d4c6cc92bd213e445c0608e07043210d4376812313be1a34321876b0df60b34111837508d609444bd42238c8a088c35442cd8342234443f931d0ae5088e2fc83731529030684f83ef07ea068495e9117008a36641a9839d03a602fc85590b3187a3ba41dc874300060f7c3c98661048e25649ff964b04ea0824268895b127648dc3a090bd0226150c7ab9081018224ac111847108be4eea111d41304460c6c41c886f06e64c5c6e28dcf1186371a111ce1108ae383a060c06304460b9c18d883b10721f8c89e8807059a2b54060813f1e210b361668eac900f368c56a8e0888d7201c41a846b08e23fa241ace1108c63832403c97d1c25198684f83530cc21bc453795f9128d198684f92bd008a000c3c9876f0ed61af433087af07c24e7a09bc13708651d6e3ad87f58b5211a2296d2110a5a4442305c6110c16039490884e70a2d192e360864a8f872b641b547618ab221d23adc521216d1c8e2a0965c8d7702ec05783428be74844289452d8bc2177476441359b6a04d46f044758f2653f4ad0852c88df22ac8ee84698be6062c23a846908de) (ReplayFast.packedGroup 6 0x33745b6934919c502766829157182501fe605915519c501161ab8007000601149f54067800e000cade816f16920f642188401064a0cdc46e404b800e000c934836906c64f64087878b0f0a012c194833d117e10f403394150386069c18a92ac80b332d420b8c8a8097001c1b18369021e4f649348003008b1e143c593d30b5222fc3d280c108821ae40c540078f26011448293f7000e01fc3c9804523fa02741f7804b000657e490680588097001c03f83f5038e073c02283ef0f26000c11482110412085c025836509a20b1c53b91e102163c542ee87f3246e1b9415e94a08217001c18d80028097000c003807f00960fba03fc007008a000c19c833300fe071c76485dd0fe6241453792432c2d03a64f3961680ff0114482807e81932d9c1d4407f808a0ccc003833900060cb41f8805994de012e0859616808b001c001809d008a4e24108821d095a1b04061804b07ea498c0e38123275a10b42e68fb906e63cd2025c09d17260116003800300960fbc02292bd02190116003804b013a000c1b0804500b201fc10782f50482483203fd3ad14dd016602283f5038e048c00182190412134403f87af03e1012e02c804b257a001c001826500b20d941ab92bd000e000c1f896892c2d012e001800706ca4924192809d06ae3fe406483eb0216086413f90ad131e0d0495e8247260e4cec16881f90a9a03a4769812b255a02cc2d784b1249e06ac6d48135044e28d40b48acf009613642708e871ebd03a69c9860d0bc249e2064c7850f160fc40e380bd024610f48c74059813a001c0018361008a032435d805905fa0fac1a180e5065a29bc9db82e52cba03a2196c59d269d016606486bb000e000c1f880e1038e2d6c02c40e98d7e483456691b1023d03260038003013a03a41f580c9008a0bd608f80f12c2d04aeb68851709d2443493c40e984fe0c9400392490432091c02282d1215a000c1f891bf038e02f42ee87f3023e008407480f108663b8409582030ae504ae2a688b508860d0417a867f027e04ac88a8b46863704341f7426585fa0fac1a189f501ca4e4a114c3630f0a1e2c1b483f5181246fc0f8c191231d027604e80070006427c086d3fd2c2d032600187930b3a2abc2ce860a813b0da484f800700060fc402cd23d2c2d00a688483f4800f00a4883810d013a00a400381f112a6031402c8369257a0d9406084c500820f9a02cc0c90d7e016402287f507fe428c223821d152d016600183630f161e1402c40c99812086406441f1800e043404e8003088611041148369257a0d941ab80c11ff2397436081f10fe908a6001810d0886001c04e802903220994022836105ca428c518822885cb1e4c30d4229832208a2132c0030886427c13281f19492534c54241918f2603bc0228361041218fc3318677051903be14786710509001e086809d00521e94003836906ca0b441ab80c1098a101c7fc8e5d0451001e014809d021a1e94003895301de06441688045098a0ffc8518447043a1aea0c8c953213e0d8c3c5830e81df254c192832b29da03bc10c82172146131441e88b481df254c1b181f10182289a003c10d013a00a400187930f5e110c21d819104ca0b44022836101de08748fb800681df0d843d780ef14dd09961b180c1124608a636087f4832304340018443064a0cdc05e800312b20434220809d032104360869107005103be1b087931c0e07ac3c680ef0b52209a086c09d000609940868013008a08a41b2410d821a00a495e83e706c9043604e810d05ca0994a2c86bf0052000c18d8983043a381c07785a927a60bbc3d688ab13fa10740f7832c863709941b0809d021a0b9435f80c30635107635d843a87f32c5c2dd8b2284cb0274001826506c50f9e54e907686eb40fc5658e4085cb027408682e521ea0d0435c831b86c60d94022811f0b524f4c010903d1c7a10cca0042e5800609961ab82298f0a1e2c45f41f1981230dc19286b904c90436001809d021a0d941b180450c6207c2086c0030f5e04320f8c7af09a216a4177418f835e0f7204ec0290006441c04e818f03e21afc4a982e504520d940608ddc8453000c0f88953220e1e4c08d8113130608a4223939d041a2a5a114c41f264e10f41149247010e0772172c00306d20d8c0df811b018220bc21e8a310453130c26286f70dd20fe20f8c4410aca20bc558418f813a00a488380030a421e4c5578ac50abe506c08980f3031e220c1b0922c831f0d8c0df83550d722e2c192826481e711040c7409d8052265c04e802901e6441c35f8113130600a4883809d01e608a4a2c80c306c2044c35f80030a421e4c17289fd107a04b418d8ac5210a40a40f781f10f5a498c1ba832c863727f435f85210a8615dc18d87ad00360cb4168843b0d76138c923432da4c60fb41dc867c863714840f5878d11064c9437b840f2122021c26442e591562b1456642298d7e000c290836906c64d9408d87850f120d549ed8025158a2b34208848b146103ce883800301e608a43608ba90aca2ac2114d29f06c22612079c363037e1b045d4409d8052441c0018aaf158a506c089809d01e608641048ff90d722e2c192833705a208a441e9091025a449c99287812c3908a624884c481e72abc56280030a420d8c0df878906aa20bc35c841117164634566409d8052000c4ac8a9d031d00a60148a9e80b3))) (q (ReplayFast.packedGroup 6 0x2b4003405da53601740cd821704ca04d41b2811f01ea03c4959413586a641dc18e813484cb017454f42578d421a4c1c18c5e84a72d143498c7284a30f5c34180c900d1090613a82f084530084314811f06ca4af43c2820f080e4f6a0d8d3d30b524af4747822900d206c2114cda904e60bc210ed2cf1471017648d805c841f1b9446c86da840b426446c820480bb066c104821717d237dc001805d03ba4af401086291bee12747a588fd073617d427884f50176104452983db068a1c8c0ea80311eca2a2a0eec02101d501760cd8209042e2fa431480211bee08640fc879303ba0d4c95e83e10f1a20443ca83410d7207c4107800d22b2037c053805d0a86104c03382c9154e2a842cd833e8437316427f8c2a841f066c1048219042e07741a992bd07c237dc5f486b91022008414694ed11c2029c02e854307fe0bea106c0b701560d120f8d5f523a20ec20eecbe903ba0d943c28629093a2c420f5cbe9004257d490e943e83c70e2c1c18a9883bb05a45f4419b83360da484f8801153d06c628985a927a60b2480b41a5868a5ca20cdc36306d2427c1aa81692539062e794813d1ee1061e35c826f230905be50b85c1140d05a624e9312826f1eb439795dc826b1e2404e90768257551c863828c821b2a7401240ed8e063392075c49d2e8d034e1f783f1064a071c05e40c58b86285a061d24922760cac953913b039a1ee493c81a7035e0604948936c81831e7c42b409d8926486a03fc6d1076901ee31486e280bb085c104879311de156c47e4057aad216ca025c48b08210036852806500720da2003c2d905c21bac0d2400580720a62001c0050006423c00583f4800b000c1b4912f07ea000c91583688007001c001800525ee4a9c89d87930f7214b402e800d00964e2404e833112960b4c86d86c1213e10f40958222801b001c002913b254e0bf400193eb24920034010852b017a43d409685dd087a5022025c793227614b495382fd105607341a180e501ae44449c9962b236e15542ad825306c207aa006c007000a44ec95382fd00064bdc9f59249004214ac05e812d0bba10f488885750b5e449c3c0842d2c3900160038003000a41fc006889d043a078c9dc8e0706c64f641ff8785117d003600282b7000e059c001809d0046008400b800d06a6558495e909f2c96015c9e985a901da030c0cd8e3d1f8a02340c382571d6220f403d91170b9d00360038005013a0034025807f07e902769ec820d04364f4203fc0070386048c0e4800500061e4c0118021002e01fc9ae81871cee077452980bb056901fe29580c30d821e4c28980ed02320d943c282512d0e498c251806785da3d02025c005001a001c3c9906901da4054934400d800e000c9f582112cb60cac4a680210a5649a43c2804a800b0034482800d000e1ecc00b8021000622743c9800506a643d492a807e800b001c00687b3002e008401180031c0e2274002804500ce01fc10c87e480ff16a435f8c33130611ba033c003000e003444e87b31c0e01142d481c3024607249db80670d7e0c9487a80bd0f0a5aa427893da800b0fd4003800d0f660084002898300cf00846198017000e22742d4846e800b00343c9800521520da2002c007001a1ecc011960d0c3e005c01080031c0e22742d48005008a1afc192833704fe43d461b878527b6544446e404580421ebc47540058dce2674b3c960f06c20b9423a8004801b001c001800d008a312c1f783f503921f0c510806d00ce1da49df876c80cf011400387c30d1a001c006804507ea070c09183ef0772000c625879307ba0c1c03383650f161e141ab807f27a616a445f80c123c22dda03fc3650f0a0d2c3c5836903f2070c09181b1189656f40b7925d27322b640609597051215dc2ba81510b9201fc64892fd19fe2dcc67d9609182901fe0aa88911132418c446809d0bfe13f4872807f193a185c3ce9482813b43940698cf680ff439464c4067800e0fd40e181230f2604649e985a9220e47845c14045800e01141b281150232003400180670b5201fc1fa94d321261394075407f826e11a2033c007008a0d9408a810f0006015e3c986c10d7249549f5404586ae1e143c580070006011402b88bf018203143ad40578d8201141ab87850f16001c00193eb117e110435c404b850a22fc33886b8808b0d541a987890f0a0d2c006800700060464ade926902de497426a841307b20304acb81f90aee144c0a895f5264a1724925924d008a0a3402595590fb20d0439b83ed06ea06c4118879d29e20cfc46688d5109a223403f809d0a0617fa025d06f0af20c243714045800e56f4060835302de49a43c4878517a61ae4022872d0af101163468007000649742bb95bd07b2104c34b96eb07da06c4022804b1112222c44987dd02aa340c6478d07136a33fa025c5bd0bfe415464d404599e633bc67b858b19c1003600380030096019c0228339001a0d9408a851f00ae1e4c908875a801b001c022804b06c20ce499390770082003405c87890f0a1e2c1808067000604b402b95130b5258dc45f405780ae0112006cec9001a5052022c04b00ce001c001804506ca0454086851f083a1b043ad410d800e0d9408a810f00061e4c9f5827f24aa42b49e985a906823f145ca91d106de4072022c04b06c2019c022841d22ee001c001875b00ce0114360410b9816) (q (ReplayFast.packedGroup 6 0x3874236901c80af000c1eb80a100ba04340f7806902722c3c318804b0bee025c286819f0026009c01f821711e21e1402b8ecd06b1015e12390011ede3c9470e81bd08aa3d54805805702c9067e2869205023e023c0fc80f1044e3d54b0b8358812f000c1eb80a100ba04e4587863100961e4cb6889e7012e004c10b88f10f161e145b584e70a2e182c0568285051e091433882ef06b23d94668409782725b444f3800307ae028402e810d161e1e4c902811f2e06139c3dc86f9012e11141ac82410d3904e6001805d161e0284234823b02720744091947d000644942fd87930d72422c331866d04a2085c9cf41398142184402540a180ba0284001879327121ee437581da8143012c0508603034a0d943c58357169d04061eb8683020201a409f81390c5d048e0cf812284cb1a0c1b88100834b012c050923d00ba585c2d240a1834a0d941ab83690412085c012805d0096169405083650f0a1e2c2ea923f080e15d20f5c6150c66394c20d8877077630920d2c05d0006069410c83630a761e2432681930de6076a0d2c05d0fee000c02e85a507ae06942ae80b300aa2fc41328c16834b000c02e81a503b7015455141a580ba06942d2804b0f26256c00186312c2e1754078816511fa441410696d1042e09420b5c6ab0d4a28da04bc63107ae1e4c902809703f20d8432983410d72006c1728f711d463d640b58226834b169402580a1abea585a02ec05d2cb6390c3c58355253a076c02e965b06ae1e2c0258b5300061174721859d29720284b2d8355253a0f5c94d805517e209945218a391496291c30b86ff2e7e2a74503405d80ba38cc02e811305da150c0f58e8303490bee17d83019e4a04fc70e42fb8282053c6e042f5a02e387422d900a85db1e2ca2842d992b60154144c187132907ae20f8aac80bb01741b483652b76082410b878b06ae07aa121cdab04862d2c6e0405d8096044c29f8b5300b909461eb828f050a1ae483786710d0601a42b38b671b2d0176025859d00ba000c3c9895b00aa0f5ca5c8bf104ca26548fe81878b8a281a02ec04b0b3a52e42a0800300ba08640df85f1030e1804b6889e7287d061e12892cd0c19017608981871ff21424089818700ba3fe2133c78d080e19e42e88bf90dc64c1c146418782361e4c1b190770d5a046c83b805d8a7e0772025c04b030e596c1a9805d01162a7a0c3c04b2cb61e2c1a983551c864a740c381db84ce0b5c0d2ce7b2625066e3c28a82830f012c721965b06aa4a7408d82110f160d4c3c280f5033602842a0965b06a60d54108800303aa169c0c393890882144c2ae82508097012c02e800300aa027a086c6310006076ca5c91170f0a0d849ed80ab00af02dc10680ef0349012e001805d00aa0754025810d06a64af43e481f1015a2b2402b81ef036d015e00192bd06a61f2484f8217015a023c564832703e2082402a81d50f26015c2a08811051a47842d388a50ec203240dbc9950b7e28ba086c10d123e046c0898003021a017414482091ff237dc0db4289821a017408d800300aa0d8c3c5907705ae2a9a086c00300ba01541448209042e2fa4086854f154d0a6606f800c821b0a24104821717d2008414c810d012d0a6614483610412085c5f482190096017400181d50f260a64a2391e124220bb42d3802107ae015492a82e504ca26fc4f18a4b1472290c51f829305b10bb60108131025a495405b8db88533000c025805d00aa0a62172c06904a6006a14cc54105310a26001804b00ba01541b48541051200348ac80df05310b663cf90b085a7078c169844f1ea63a7a169cf6b027a3c7a168c18b058e11642328ffa858f3c8c09e8f6c85130d8c1b4854106aa046c001879305120b1ca76808f051e0a140569346858f015414cc8a5154d0a268f09211051d012e02e80030096427c95e87c90412086410b929d015a02ec6fb808f0a320a2416b8bd685131504144849117ad0a262628bd680af52944fd404b80ba000c0258209042e37dc5f48057036f0b5c1444057836e003405589e70096082410b8be900ba37dc00180570a9e0a2602a8aa680af02ac3c983610512015c2ad943e836f012c104821717d206dc48f80210412085c6fb83fb0a8506de0258209042e2fa40108df7036e4aac0f5d0992e8d06de001804b0432082410b81eb00ba0a64a5281b68533012c1b08209042e2fa43c9828995524c4a0dbc1d5036e0d0435c801a8097000c1eb805d00aa07543c9836906c64d9408d878b0f0a0d541e991e90096099c0db8299001a0374056963f058e4564001828900623a347b28b5485330a640f742678f1638542a141b780d2015452189bf132a291c5258a2f13ee208437f81b704cd0a66a5c911705de02dc05584410349012e1b1805d06aa4d941e9878906d2046c00180550096003414c92b1154d0a66b1f8355053202b4163c2450d72461214cc5a705130c4c13d829480970da42a0836300ba0d549b283d30f12000c02592b10a26169c2ae81d50ec2094213fc0ad0489012e001836906c609fc2a0835502360754025818706c61e243c580030f2603bc208825110f6144a025c0030f1609fc2a087890512144c3d2804b08750a262a081d504a2101c989427f8aba52e2137c4492b125aa2132c265029604f46e042659dca04fc6eb419b842222bc35a966081eb1e4c006915901ba) (ReplayFast.packedGroup 6 0xefc95d40f9851e03e4145411fa0023f4440780eb01de29aa086c6e92436199c36d40ef882e106c64740eb8832106c63c40e983261b9c84c8fee81bb07741e9405780ae0872064d5d3188102a64608130814f290c4f18a47137e4ae452540a1836a06cc62940978d1e291a02dc38318d1015e34f8bde80970e0c629403f809600fc005800d01be184401f800d0156000c030805700b6012a03bc44f2009017e22c84531ffd016e02d80e90b49016e1a992bd2462259202bc577007e003406f8003171e456403080ad01ba002c02d804b0f2616748f9805706a6427c95e83af2cb607e41048219050209cc94e81130a7e150415780a70c52256c477849d11fa1e543d884110b9210dc339807700ce017c4a4406782d6208202fc0670f6a233446988cb112621a443e847900be087203bc09700ee062a04bc0a1012e17e405486a1151e316c0d98ac0815304a466c40a18d4a1aac646910f19ad01de03b80970bf204f41fe4097870630c203bc5770f6a233446988cb112621a443e847b08f2017c1cc821a80bf18d420c855318fe0efc6134057807e00348ac80ad01ba1e4c02b965b04221e2c3c2800680af00fc006804b0b3a47cc06f80af00062e3c05680dd00161e4c02b836306ca082410c8281253a044c29f854100ee256c306876d08e601542e486fb0ce62fc41688a4313c626fc4fb8a4b06a20a4c1de4057807e003405589e7009616748f980df00062e3c8ac800b0f261e2c1ab805f23fa256c02a8bf113da5d1ca8880570511017e01f800d0f161e4c3c2806120ee0d5c04b83e51f96017a04bc03f001a02b43c58003171e1e4c3c296e500c241dc1ab8355009616748f9854106c201dc4ce85f100aa58fc1228bf104624d4203bca9d00bf1ee407586f880af0b4c163403f807e0d4c95e909f042e596c02580030f26015c02f811f01e242f44b283b11d2a0684307895b12065b4202fc057007e427c10483532cb6012c001879300be256c3e485fb064e4d1403b405f807e4af4089909f0f2608241a9804b00ae085c6fb854322964a741ff84d505ae07c410c81f90006017c04b81d10bf6469c45582750d72237c0d183db05121abc17840978f2a104c308923f2316175cb6a8517171e0a24357833f1eca27ba02fc03f213e085c1048df700ae4af494e82d704320d4c001804b0a860ffc0f881ef03a2469c0f785fb115609d435c88df03460f6c02f82f10b0e0e0c624405f8b360bc202bc03f06a64af484f821704320824b2d80030f26015c08f85a501e242f44b2865312b602dc106810c80af000c3c9805f00ae47f416c405d8b8a265202bc03f0096427c10b820906a6596c0018097007e4af42a0909f04124a74025821704320d4cb2d80030f26015c5c7808f00ba180474a91cb07b625943dc83030b5a3a2c512405d807e0d4cb2d800300ae2e3c02587930c1a1ee402e80a080af00fc84f821900be000c95e8541009616740898217041237dc94e857706a607c40fc965b0f260ec41d780570c0216b43dc80a9259648b42e88bf90f2a04ac374821d00ce1a9419f80c92032119c70f40679042281c52384ff00cd032635283710cfd02a6566841122be1ae202bc03f213e086495e854102260d4c0f882170412596c3c9805704ca1ee447e926b09621be202fc03f257a1504025835303e2427c10b82092cb6000c3c9805f12b61f2404b832700ee478435a860d259a032203bc28d13c2204202fc00300ee2e3c9058077007e4af42a0804b0b3a427c104929d06a607c4001879300be180474a80c907b64b2c91682fd0cda278202fc003171e4af42a083530f26015c02f80c9076a1ee40d380a187b602ec9f8926a80ef00fc1a9909f042e0824b2d804b000601dc04bd2bd022617ec30188fd0f9101de01f8353075e0ec495e85410096167484f8217041237dc94e81f10432596c001879300be18042d680c90f724b2c916866d0ba2006c095828d0dd253b4054807719361a8464740778d562f7a02fd2bd0a82044c84f8209253a085c1a9965b0f26015c06487b924d6125c47e84b128d2145a02ec793016e5b448dd87c880af4af484f8209253a101c935403f80060f5c025879300ba028402b965b0422390c4fc878b0f0a0d5c902853b161e00fc04b813900be06541ac96a90bc240a4278958900ee39940774195a002087483481e080bf1e143c581ef060207442fd835900be001a09ccbf124b6015204bd5f52c2e52e202bc05706ca0da410b907704320824050805d00061e4c04b842d032a47f402a813900e6305a04bc00300ae0da410c8365042e41dc3c28209014201741eb804b0f26025c8fe819b00e601a476683592002078410e419b86d231c41b2835707ae57d40918131045201545f88e7903c6265204bc00304320f5c09c807300d2066c1ac8241012d066e3c28ecc82730d5c001812d026202dc106819b021b1ae46dc40578142017400183d7161e015c10c83630a761a9c3c587850be2064c086826f00aa1cdc1778bf104620d6480f405780ba2c3c3b1800300ba2c3c05083d70f2604e402b81d10246075c07187b9033e0d6483c869d0ebe145c8dd805517e20c0460b419f8f26067a0c8d0131fa21b1480f40578272017458780a10096064402b419fad52425c2b988f1116e48a20c8d2070f26182c8f0869d2446064483c4097a002))))) (q (q (q (ReplayFast.packedGroup 6 0x24c0388045000603ea085c6150cb625cc31a40fb98e604ac20d8253206a03b603b85bb190a532407688d681a3331c52e8c06812700fc02c806114a601140ec407b996e042c2dd8c01197632d495c8b6480ef068c65f8cbc80df0844259405f825631cc5a293c91122418c44385bb036a0efc4888c4e808b01641f4803f00060184529805507ae2fc402281db07fe1104b3295bd1786167c18e95e30322400420d8cc6808b000c01f806100b2294c02a8bf107ae1e4c02f83d90802100c956906909760c7438780451786167c0c890170a0633ba02fc625002e008c24881e280b301dc02f840b07fe024cacf803f2b7a000c0ed84090046018403d806f03620f5c159805901a22ccc65b40d18a261a843498c930e2a339c27e8ffe80b340148108fc900b2106c65e81a280df000c129806e80f701dc02f840b012600fc0ed802300c21b6c03d86eb055a583482c80ad14ed01de02f840b07fe00fcade81db00c201da049c03f00c2017c0ed83ff2b7a024c06881d880df31cc5a281eb1122418c443806f18f5034695486b88127102c1ff807780060f5c220843f0a262f0c2cf807700aa2fc412f901680ef005c01080230db601ec37582ad016e17d447e406f9222034202fc06f00060f5c01f807700aa0184049805f0c422fc411880fa80bf00fc03b805f0f26089a049c793283e43d4b2d959280bf01bc0cf80770046018401f80032b7a083cb2d836305660864049851307ae017c639812b04a6106c77180d081271894049868080df01dc030803f00de0762113c42d0232390cac9420f8f162a220ecc00300aa0f5c5f886b90462188407dc5a927a6407a037c62501f61acc216806f04ea49a20d8d65b04221e1407a80f8833f00fc200840f00ee0184001805517e20f5c28980fb0462403c80d844f200d01de0308629093a1b6c375807b20de008c156803f015a5834954806f0d7229da037c017004203ec03785a704b1017e03b805f1ff611948044077a01a01dc80c40fbab7a03ec340959f012503ee28995bd0d66024c345827b0b5208ea049c7850f5e0d8c2cf80fa80c300fc03081db01264fac1ff8227220e10240d84093807e4fac01f806103b6008c1ff840b2b7a067c10780232dea3074001805517e2008cb7a840907fe005c27983d7120a03ac7fe8fcf03b21104a6e874123c6024c17f8fff1d3e3f9425282bb16c1083e49388c7041d067e01f80610812076c0cf81b18e6e11040ec419f80c20ffc0cf81ad8432064a0cfc241007e01841ff95bd00461fbc2048017000613cc3c985a927a646140cf8881001606b40d883610ce5090603086690d71076e20393ea80c3018488381da8453402c80b84592039089eb32821ba7d60816314809d863a02720edc1db00c21e4c8dd8737040a00fc03083d903b64fac201804503b1081601f93eb0046005c31281e39cd610420f0c13d1edd076e01f93eb092201820ecc5b10b6e13d462b41b598220eec62a417d815a02bc39f40fb8a2609640de406180c2596c108835501f63074b1188ae81f70184b2d87850f1608440be803f01ea5a9c3a4894b08590186001803f02fa0f5c03080fb036906561eb81951fce3a8415d8fd083af18a410741b5ad4e2414216869d0532066a07dd6a70eb21adc9e9842d047606f40068369015602bc087812d0369018603080fa834b0bfc1a2419587ae159c8099017203a3a842528ad081f700fc0be96a70a26066c455842d001a0864a2a963e80c300fc0be96a701f61e4c9e98513032a0a04006836906c602b4030963f021e1e2c3c2878906aa4fac15680e9133210420cac00307ae1e4c11d82f5085a42fc5a4863d085e55ec2018bf1043201541b1878501d105f601f93eb02fa084493485a882fb05f40ca80170042008c01f80030b52169c08c95bd1cb20d940918405040a55f43c2857529ba06a499481d9030905f60ca801701f61bec31289270e4205f2091c123025a45ec0c2417d800600fc02a8bf10d6a0f5c2d494a50b4e241408c92691cb21a1c8b982730aea17240be8243148626fc4f18a3914960a4cad84195832a06920d9c1b306124ea20d9c73f275636e20d2c03f000616a42d386210232396435c836522e61e142ba84f521121cfc0568cda832b000c00b802107ae03ec01f87930b52169c2898621023256f49348e2d0a9a104c8b987b90df21b0c0d2945704e606cc0ca824300cd06ce0348c7317e22d343528da11b9906960fc86510aee0f5c85a81a504860b249049010834b31cc7e98bf082fb245c859818481f705f401f93eb004603ec60e965b0f0a100410895bd081a16a407a874882fb00fc9f584012b7a000c3c9817d06c62aa40d285a10f6206f40d987170a2506963c9803f27d605f45548363080256f43d785a9034a4a3c0dec23b0502066a0d9c055190d05f601f93eb002e1e140d993db02fa1004ade84ef00060f5c5e181b5836a144c28a875901be1a720dac23b033609ec17841b3807e4fac20095bd0b461e1401f93eb080256f42068021117d069624e873683473334a578cc880131a14004828c833f11bcb69828c8337067c9c5819b205e115c813419f85d639f481684592049066e23184512071065670f901908b640320c5c2832542395a0b5c305051d03be35c8341204503ae07580ef197104e69288f0c821304242e1812baeaa) (q (ReplayFast.packedGroup 6 0x48fc2ea91170abe05d424b90031e3a3fec7b491630332013426e813d22363f92034c00307ae00fc3c9800912b601541b192690f161e149fb91fd120a47a45f8806900df10b42d28359023d01a601f804506c601863c2807a80af02440a0814d1dd900260048353213e082401f965b0fe20024005803e801300fc00493ea806b36ac75b4009802e008c00480350e6e00fc001805507ae01142fb8bf1046203bc310821906c600343c280570566029c7ea80d10b2201ec2d2901e80af08641b187850f163e4c1b4816701ce1bd407a82df04f238840bc817b1f623d6c7b9818902964fb201ac03f006a0d940048057021e1ec41b182170f2623ba02bc045007e00d41b18209042e0d9408785d511f900d601f800927d6005c02b8211026a0d8410c86b9006a3a2c095930720de0a3202bc03f06ae00243c493eb002e0d5402b81930dce100436d87f909ea23f202bc03f00124fac00b8355001a002435c400d81f2461413f800c806b002400180608013011401f8003012600241a99561213e4af4b2d90f52972071401a80550f9202b41ac85a5214a0b0c0f78a38806b00fc004800b80ee4faa004c03f27d600fc01a83650232024cb2d836321ea02a400183d70f26002420483590b4a17441784009800600fc004805517e200d41b1965b00ae0d9408c809321ea02a41eb83590b4a08a4080944705f500263128057007e00d41b28119021e024cb2d836321ea02a410b820900061e4c004840904ce0d642d2800a8013189402b803f006a0d9408c810f0126596c1b190f5042e082400482730d0a1cb415685a51332511c0cd40098c4a015c01f803506ca04640878363042e082487a965b000601a4004906f13321a72004c28d00124c1c4cc81bc80d300fc01a83650232024c2d24057807e00d41b281190126596c1b190f50152000c1eb827501f500d601f93eb06ae024c09880ed000601a41b48219006a223c1ac85a5020201cc005c27d0016015a01ac06906d2086472180ed0f160114049803f0006507ca2b8309006a20a4a6785b0806b0da4a2b8273283e0c241ab81310e56072c6d48067006901a600b8357012604c407683550f12011401f800302320d8403483ff087e567c1ac85a5230a04043f782390396015c0c581ee80d300fc08c80ed06aa024c001941f28ae0c2403480552dea58fca0e94cf17e2083c03783e900fa0d642d2834526520652037c0ed283e515c1848069007e5074b1f835506c2003408c80032c7e0a3c0d2806f044501a6076941f28ae0c241b0803f0232005c1ab809306aa1e243c2878b0006011439581cb02a9015e1eb8f65032201a402b89f683230f5c0c881e11e4906461c58bf080af015c80e4155a8aa04c41ac85a5020207bc07a800d01be41bc4cc819a82030f5c0348067203903b601f93eb06ae000c1eb8093007e04c407683ff0ce256f407d40ed86ae024c09886b30d1a1e243c2800307ae011401f80ed1c860da4140827517a600d4a18826d01f70d642d282f0806b1bec1b481f906ae04c400b878b07ae1cac3968135039606146d4891700d2040401a840104b216c42bb85c901f626fc52389f714960c4438940fb8f3a0d22076c357012604c400186b30d1a1e243c283d7007e04641ac85a501da1a2c13d80fb00aa2fc48058e1d05f6116c22a8a43043a291c3fd8a4a81f7294c216849d041d03b6049803f023216941ac83570262000c1eb866b05e1024e01f80450f5e01ee91f85d527d6101c1c74045807e01141a993eb2cb60dac03bc15f0a5e12742db406182fa00340d94045807e01149f5405f98622d84a068c9680b30914143404580b20114030805f00ee596c60e8815265501de001803f008a2414030805900be01545f8801700460f5c159807708020ffc201840500f6024caf180ed033e06c43498fc9298103b68108fd50d2606c406840938232151456283652b2e0d2c0a8812b02aa03ec076869301250556810900f08c23882095c0372c5d01ee01082950d0a507c3408363294a09cc2bf813105f60644521407780460acc001805507ae56f43848bf12bc6055403b8295033e106c0d88693200901de5e1859f200204ac7e8405f8dca18a402f86db2cb64cac203941e80b30114030800307ae00fc3c9868d0d6a1adc02c807100be015403b86ef0346104c1ec840107fe100caf191e1098e0214a13807b033e06c49e4889120c616ec2d885c91be106c62dd8ce88347011403b86ef0f264784ab6419f998e33043828cce82ab401c7ea812b8836034203bc03f008a01c4001806100be015402c86b70d6a1a341eb879300ee0ffc216811924d247841b2959705020d2c0a8807b01da03ee6838cfb0e0a33fa076c0ed02aa5a3c44840ed9836308a049cc950b7a33a203dd00f2036116c710407780aa56f4643405f802e00840118a530dca075c110849900bd01c635a88c680bf0ab4b0680ad183d01660018bf100aa1b9431491fe808b008c0308003007e0164529804500de0c74049807100ee104c1ec840300be03b41eb90211faa067c03d405f968a31cc349805e80ef018402c803f0126011407d800307ae01c40118a5300de56f418e807b2b7a008c529806f063a000c1eb812b00ee106c8028fcf033f1a4c3508a871a1104ae00183d72b7a4084803841b0d26095c50840fb807e56f4030805914a6) (ReplayFast.packedGroup 6 0x6e408d800d06c5011694b800a807f1ae42d380311f0100d62fd873b1b3d00ae47985d90cae1e0c083819d0b65002e01a83532cb6427c01582090fe200ac0058035801200d40158003007e0844b2d80630f161e141aa80f5043a0a1495682d5063e47341ea93032c4900fe01f805f190e01c40228219007e00ac08c95bd24ba07ac0374071807e00ac02f85a72d4e321a022c03f00be00ac9348c86807f1e4c01587b9006a017c001807104321be40498119007e44342ef89330e4e1d54731403fabfa07e4216835901d616947eb80d1007e088c448884b0b820112049c1bf06c901c6001802b037e0d8a01ac009006a00ac00189da80df048c0ca40358f26256c01a4063acb601c4113403580c601bc01a805f0125018e03780350056017c0018219035a08f45e185a700b60da41b196530a2655ec20181d929721e1468780f500c641541b98f3e80df00240d2802a806b00ac001811900120d940df802b1cb2046407f402b801205a401a909f042e08241a9879317d200ac3d69391249500ae02f8aa7006a0d4cb2d909f04324af410b81f1041220445f48e6b00061e4c0aa91c50f7233e42ec81b1116201bc2a086f9092e07441e89295167e425401541d195721c9c3ea4035806a0022085c439021500d602f8aa3006a017c9998aa6832733fc6818cfb007e24fa0b4c05f154500fe01f8cfe829733fc60a940d16e5024e2168bc30b3e144c04940f78dc21b6c3989304806b05a401a814b0006074432b85a5000617643c98523287e064c0ed87b8806b017c553814b000603dc0e883670cae086401a85a483730d9c853878506aa087435c803c8297052c07b816980be2a9a006c3550d7200320a5c14b02d22b6402f86b9043505a610c81ad2cba0d9a0a5d65b00be000c3c9852303ba052c0dc811302363fe447a822912be41640b4422983222a9a0dcc14b0a4607741b392ab042e10c20a5c05f00060864b78823d035a0d9c2a0814b03aa016c018851320aa40dc7bd80a194c6028421c81b883d7148468a41758bb205d40f58e48844f0cbc3788c1d11da0ba45bc41bf8f161e140df42238c724bd430a8d0a8443170450b421b8b4a086a10ec2450fb227a210dc341085a0d64075903083b717640e894f50c1a049c3aa81da83a317640e89301063216c4a129688806b4aac2ec8034841f4afc1d58ff8841b013434781f798c20e0c51f41eb8f0653d201ac03524d5078e2d493d31b650786949921f0bbe02e48eb41bfa78253d202dc05b148d03a62f7955080bf000c02f929b00a9017e02f800300aa06b407484210f66000c02f8055035a03a42148219037e2bc2074c05f0432427c07441db834e1f520ecc61d0dce1e4c3d983630802100c3c28fee81d3017c10c800300aa06b44c4805f0432000c02a81ad001255ec85f80e906ce011c4ce9099055a1cc495440e98006015402f8219035a55ec85f861d0f261e2c3c28b4901d1075e19d8e5483970af436e409d91ea027401241c5804a12741db41698dca1c6408d811311ea1b6c110909f000605a4594849b253a17bc1549163017a31b43b5405f80be000c56c8054837b184c08641b5a0f643dc9af41b38c2a19720d1c4f92189017e0d18009213e0824001805500be085c0aa41b18a8201bc20841a38012017c0018055034606962ec90c327d6008c00b88fc8347000c004805500be1e4c0d18191831606420d1c05f0006002402a818b281d052e07b865711e60d9c3c1923d29e9017e00180550296017c0d1821b070a27420d1c00300be31da0cfce250256416a0ccc5e90f5a15c4997856280bf000c02a814b0012148c0cc86e9092a39343ce819b04da017c48f85c72e8e104c2bb8367003e0d040fc810d0f6a184c46688930c6e4a8a0cdc52302320c3a0ccc00300aa00240cc93eb2d4e127492585a681bb148c00487ab0c464c3c1aa835701b90666001940a832b169c3d6937683231764369852303ba16cc4db86b90322064e093923d2da252da0c8d2ab263211f421880b7041a09145d3418b8bb21b4c64488ff14b506262dd8c0a82f730342dd8c0482f32f9c2dd8be482ab1764a8e88fc8297002c0a540119e42057c008878c829b1ba4877414b870a000c3c991bb151504d624a93870fd104ae14881510ec9047ea6e8f2e821f254c935958925f64b2a050c9f701422a62080d5050e9d03ee2e486fb20cd03e631381f681df0e7c05e40ed8dd2021424a84c681cf57d40bf407b8a8201ea054c6890f71029e5218a470dfe292a049c25f01d640b2048c0351a2501ce852908f00e501ee587876280e714443b7406fa59a5bcc99e844a80d310ac3cc4061abea1b54a1f405f874e1522026cc5b070628e201fcc1505262dca01ad6b70b2651ea004c03f001200d43c9895b27ee56a201ac793001247f401a404580be2fea01ac03f0f2600244ad80690432084402280a92bfa085c001804d07ae01545f8806f023256f41b2957d22da0d2c0a8803513c6290c52589bf2c1228fa026c0690432084401f8009008a02a43c9895b2bfa085c104800307ae015435a8bf100de0464ade8be9111e0d94abe916d283e0d2c0a880350df6278c5218a3912ce26fa022c793001247f4001804500d2086401f87930012256c02a8bf125ee0844afe821704120f5c0b3842d01d63f3c0308365100a2f3c1f190a12c2e))) (q (ReplayFast.packedGroup 6 0xddc0d4871d057a1c049cd418f92f2142c4ad92730efe1dec059871d041a4a040c7948c837b148c24a86c92e8e104c00f81bd0c65083e2858a290dde20643b58e55091a3b22065c4950196242c3c3817c841b0a9493b8f6325ba3c52105c4950d7a4bc2104c3a316fd02ce0e380b283e349cca4b92830e36073c036416d82da4ce20f5c38b138906e635a8268835b0e240dc81ad03d60e1457941eb837206b42e28a5083c30dfc1c28b8683bb57b41ca8ae883971b9405b83030395076e3d68bb6832b065494c41d98b2a2f220e8c6e503a10756a8a91e683a31ad490a41c190aa3a744c341bf8b1e329a0dcc1ad0363000c07c41ad86fe00241c581a5938a17144bf419d86fe16220cdc3cf07e102d605a92988333149416b4195858a43ca0c9c33317d5064610086cc82fb243c483890282eb27cca8b4169a4661f420aac9130f9d0466152970b28c903be1498b7c815349fc07740918a4602a4048811882971e4492d41398e0639c2091c123027216c427b877d21a104e624d821e82473b2478a83ee823b42649c1411b839a4db208cc0a9255500e64a5803900b604561bf838b021e04461bf8942821f16f44e240c38b2a272a01cc0c90072241402a927d254e44ec17e81cd0f1e044406183cf0bb2043ca5b9249127a09c489381139d2232b2088c11100a9030e0e680c313e904461b581cd02be06042ab92c32275043e0e694b715f644ea083c5bf178103fe1c4837f15c100e601c805b01f30e244cd40b5838e1c92059c1cf057902a613082768073037401c86f529ce204c03e832b027101665d885bb178900e601c805b14d900e606e80390d6e1bb4a8f8a6506720ba41058058814b16545e240398072032402d80a9014a016c01c80c9157e02a62bb8523123e2d744a392df2a7a27b49898163023902961bf8595173100ee2ca8bc0807300e402d8a708073016c01c803b17420e5c502403b80b600e42e28abc8073029407f80390d6653c43ce88cd11a6232c3ee90630a46065c0a888a7109a17c4215842326b61acc064805b014a02a408780b528da25ac365830d07720a44875803b016502d65d2837d141102a62f8842b08464d6c20986b30192029405a84ff0df62b5c3a88437061a1a1411b90c7004a00ec0b185c50152299c47d8a60807303fc052805b01924eb43d885230222041c20992ab04c209dc20a943502c6047401c80a529e2234c3ee80dd09fe03e43a84111a75a043c088837f1739044637e81c106fe2e5a087d50f1259041ea7888d310d21e742e280b509fe291423b8ac308722ad207fc0dd127a032406e80110a460f042ec94f502ca49ac005801f00260084a3d951709de02bca5b87d500ca0fac3f240f9861a1f9207ad31529dd03ce86983ec81d712541bb87f902fa13a472a40dd80b63282064c6e724f902ce5b19157168502a65a185c514b102963469455095502860048a510b86028202dc00300b502861c48af4812727642b5408b89d2139c3ea4071842a2bfa037c7310e5e02f2034cb1719721a8c66540638006017e0048aff00b70e240048cde809b1b94761404b8dee436c96e808722e225c2022c3cd0e6900fe1c496008017049ca1e800a806b16fc57b4031879e0592008c0b701720f3c8d2400b816e02e41e786648013002400885e912de0024008879300620d4c29494fd0bd2002c3d595f502c600fc0228035066901163d5910d0bbe24a2008c00b00121eac01883530f26011402585d3022a2104b01815f002239bc1e8820901f20dac4978cc48097017c00580090f560114025809f00161f5c018404b80620d4c00580a510f1011695e8030807f00c495f82170412002c6168625041d00d608d8e2c806300240188003006a06642d480090bd2002c3d780f300c24c9201ad21f2c2e069c89140318012000c02f800b007e00c406485bb00960442018c03f0ee600c401f80350422596c721936506aa066c02683d2806b00fc8ea87930a46002c3d5804523d200c401f81130236066c01a9077009b2a74315404581ba002a01fc00b001222a400580090f56000c24040358016457c3d587930b021e3410493e68063002c10c90f500d217c2015c5bb189900362d784c68017002c3c991fd001a0d4cb2d800d0056011402f80350016000c165804c805700341a9965b005600d4006835300622c3c31890bb02c623c2015c00300be00ac6408383036d00ae004800b00560824018929d09223292015c7930012003400587b9008a0d4c00192bf0d724714291810f23521504054802a80634af4006c00d001100ae8978acc801b000c0059107001a00d40f080310b521a6a006c0090062002c01a808b00be003401880030056032401f85bb18a60e0c517403f8bb205d4632402b80be002c0069107006a000c018803f06ca0da41a581f9037e00ac02d870d0b7633a448c8cd480b7316c0a58e85032500ae6038cc10056310201fc2190de6270c1b340358166002a018c00b09f60036004800d220e002a006c00d0f2641a4005402b96d232e46658cc706221a3c4ab400d95c6017c006809f001a002c0158209153a4a748ea402b8006017c006804500b608341b4819b2d72075435c85a7006200fc050903c801b000c00685a500550036022800b00061e4c0068209153a06442ec8523253a49acba18549095e00d4a5b400d808a) (q (ReplayFast.packedGroup 6 0xb404280f50f2e49643da88d30fba2cec07383ed061a068c3a840e7801600b404280f50772496407d40858dd20fc486580ea805b00b4029d29901fd00b601680f5167649643cb936f1196418c111896b0dfe0ee44b0402d80160f7c0b383f107ea0f3492c802d030a05fc04290d30686091c0a992d10b3e45640f18e97083638a47998f7500a63b52016c62d24b2002c1f883cf07ea0f7c0b380f901ce16a412391cf01e24564ac281ef003e3a5c08f841b1c523ccc7ba802d1f3103fe07f85bb15bd078684992a483b7093ca4941d9898252720dec523036b17b4b24417d8dee432c835808d030206d40be83f2836b0ddc3e692a483630f2c42085cb2a6649ec3e8403ba6ba00ec135419d8bda1ccc9be40f187960f3c1e68185030203c4ab9811281cf474407341138bda123408984c481d70f3c075808501ba434a075c0eb030905f691987d30fa206a417f8ecf0ead05ae0e481c30dee023419594e726ba0a7c05e848f2cca026485c8a53298905a68ae935c82af1bbc8654123810a06143b1936a823f51fc97541098f0e1ba424a92a5256605dc84984c6820f0ddc0519169250d03ae0c080f12ae64daa023c6e92196011c1e480eb015e417a075c3c90dd23c5415e9732808f256c3bf83ef07620cf40ab86e921960af4b9990d4801b002c31681070dd246ec3bc80eb0bc6179408480ad010a1434876962b001a011c24984328213434c037816881df03bc083c5d9039a44449c28a0d0a0a09c2077c6e920e63222075d111270a141489540b5835e0f74181830b25cd02ce0e6948d0a161bbc19c94a122c23b5c042870680ff24040af8077266e045c7d7807e8097148c054403b83ce25c200ec3cf079a434c8a2878114bd002e352800b00c6041c0d6800b00aa00740c593ee8017000c00e837f001600ec07a87c5016a076a01dc00b06fe007401d804b016615dc6e48bb681670e2c1bf93330b0a2722025c1d9035a15dc0cc85850ada2ef201dc00b06fe007401d956f0aee205c2c4403b8b1e2ed2005c01d035a002c07a88430f8a553407087850ef2476c7858eff23fa03aa005c37f0f3a06b401d879120d2002c3da88cd1126229c29181bd125a5c5c20992ab061e11fc92f82150b7e03ba005c03b035a012c059837f021224b43ce800a821306b40c5804a816700ec3c891fd0359012e00e80f480770dfc669812306fe047c49681090f3a06b405987b52e2e234c20987dd00761bdc1a381b50cbe4b641e7866f0096434a01dc10906fe047c4968123007606b2059c37f0f3a540c5d8403b8c2e1e743da9717119a02cc01d88a70bb21ef49c28a0d0a6a2cdc2698bac82470dfc0d6810919a6029605280f8823f0dfc6698109031606b2084c37f003a27c2075c5ed0b550376374806f2e6502d61e080f4814b1bbc28580b52941002e0f4800a81431ba4a90929907720f241e390f90df62064a508507224e3c1436f406d8dd20cac3dc8fab24920fd43bd8035944201b478292e6803b03740d881ad003a00d40a6852327320024069837f125a02842bb8947014a104c9b493610b15028601a8009035a00740a6837f125a4e6429180d307be0e740508a790b7e2f12069d2492e863c540694035806a06c2050d36f11a61f7446688a70f2e575437f946d0ad21d3412e9504806b00d41bf811e806b02840d687bb003a00d4004879706fe24b40758d0d15661bfc4538ae524020672075ca8d016729e42e18bb0814306b43dd801d006a002405984951f221ba43dc820d24921dec07591ed06ed00d600486ef2532548419c87b903420f1c3be877f0e0205f4a50876f0d6a120ca6e84f509e6048a00ec1ad003a015424a80350d921ddc93584130aee17249b79065119a1bec449883f06ed00d600e80a1003a01543dd81ad29c216ec1e1877503c215ec08480fa803b000c07c81ad003a0dfc1c58034823f002466940358012208cb9a89c6803b002400e81ad0c5a00d41bf816b125a02cc29181ed061e11fc08f8577128e540405284b5096e5d120b5c1ad092a086a059c37f19a500d6004801d035a0dfc059892d006a277429181ed061e11fc08f85771772251c2099368823f4dbc46688cb114e47bc1044035823e15dc01a8588823f24b43dd936f119a00ec42688fb15b502ce004837f035a1254059877500760f142c480fa807729a42e18b7a806b2a742b6401d803a01540d68211003a01540d6862d00760024528811f07120e1401a411f892a249c105403b803a01540d68a9d0c5a00ec083c3c306fe0e144cf403b892a1bbc28589e521de202a00ec1ad220e03e400e81ad0dde1eec316803b1f564a0c0dc8a212b2a085c909403b835a0ce400e91070dde047c1bf892d19a6148c0f6830f08fe00ec35a926d0ede1beca238b9103f205aa01dc1070aee00ec4a384131281041ea38810714e9047e19c81ad0dde1eec2858de5041e1ad408f8e55091a5654a90422386fe24b200ec1ad220e18b424a89270422007410580ff07120dfc2df8a4e803b06b43dd8339003a1254883821b86fe02cc66940fba1f203ec97e40b38eee06f42bb9524803b063c285820f145202cc38e801c8433538c07d9486842f142ca7b92e481df03bc59c421594d20a4c52b400b8a46176495594f5270a2834005420d8dee1ee43bf877b0419084637b849523761df43bd85b10b6e) (ReplayFast.packedGroup 6 0xd3c10091e7090a213c4288845112a20cc1af92f5058214e43a38cca8077001c10082b7013e321c12b86e90e22567499c829312ae2244186884b03a9001e02d81770dee027c0c2803b092a021404c806f0422001c27490690efa1dec95292891eee02d48a14007811a4dac0ae84950dee0ddc15186df0f0e1e243bd8781053e4acc0fb914b000d01be0be90690392070c3bd806f06ed00ee02d8177030a027c09d90690efa1dfc3bc81b501d206c486d803a827706140bb894b02762164006811e827705dc0c2825f001a1e8cace81e10e220f140c1868d027605448ab885311d21f044b586fb2cd21c3a0f0c09f02be04ea0c1c09f00b605dc0c18185001a455c0a8813a8307185c4278851112a228c35893388277027c02d8177011a06148fd902b0306070c0818261049e02ec19091ad26ba0a6c135849105220a740fc813b0e22044c0f09710849f093c773809884bf027c02d81771296578c25587970b1a1ed446688cb109a418c12f818902be47ec04f817702be06140e482610b9243941dc83b312120a74127418983123002130c05b296205da12fc6f7078a4bf42e4915702a252a20f3cbbf0b762eaa0bbc05b030a05dc006929721bd027604e81e7062d096629b837b00064fca02dcc8700b64fd20c2c18513a20e14643418584b216eca70825f030a551212fd5e704b3096437b92ad07850616004838107f101a603483f90b76061212ec84d033d0966b0a817700c60e444e0415d82ba14c49594257810a0daa11ac2571375087611a821c84af0de40bc4089811210a4264412b8f460f143e088e3109a5c440959156813f2a7c04f92971555027e005809e84a75afc95542518b6e4e9c73541f781323b442d840e181c207da080c96b11ce1f7449b945d0202146a0e2c16303890386070800317a903861be8a3e8167062c2ec86f70efa1de42d989250fa6069c18580b30b5e021ca4894b701c20b720f6c4e923b207b4184823c8497139c2cc42458a8255ca024c1ef16a21124b79802102620122087c10f17a1090e922921f1c960c240e987ad248a07240e1941900de4732120c7c117c108f6783894883e307c492492e883ff003c27a860c83f7203411e81fb03fe2cf211ecb2b03f62dca0fec00b03fe07f211dc7030f46418c442836d06de06ca11bc95515cd08c626384c3011210ca114c1e704560024a20411987960462113c29305820e94adf420f841e2bfa111c6a1083239c49aa863a8437057c10ac7b90efe0ed2107c0092bed082e99d84bd0a92152cad286071b5108264df829313c50816a2d86750ed507be2258449015e5eda0b5c16b089107b6274873e83d75c3c4df41e989ea465a0f1c79b29fd0786870835e83bb0fac929934a835302c40d48b2a83971c0426341a997a20e4c51c41a38c3a0dda0ccc701114906462e18bb2830b1a8c679417796e216ec5b4402b805630ea09ac6e9026905b60b68bf31bce378a0b6c25d0496098c6fa416b84c2223a068c0d1199e332c2b48cc682d3531ca4441378bae1234b23411f99ee16ec667410d8dd202bc24785051ca9028610286e9092a0054044810d26d6131c3c3815703c20282085c2010d26042a08ac6ff0f821a8477b4113ae762f1a088c20102d9043e5ee868f17a90106020809a82133e547cb845b17c5041e4568e5481ff4a941bb80a325660e6c0d4916881f70ddc95992a50e361c740ac839b0179030e2cd80c281eb043c4e540f196322c92077d5c5179103ae8f692e681cf0a4c0c8949a807b00f4145930d2309037662885bb187d02ceba180bc814310cc3b195ca80ef01dc10240858dd241cc95b4053846e51fa006c0030d4a0032025c08d0dd2539c0b592ea806b1ba491990ef010a1f142548034801b002c006804b22760cac07c404b822a003407c832b001618b4046935d04d6079c0fc821300a603d402580a10aee066483e40a18f2e1ed4aea88cd0446224c31d841326d5012e316800b001a03e402980f50f2e0cac13581f924b2012caea816b0445014e195826b26ba079c37b884321de3eac1fa816b2bb5012e0468181065605a4a31400d801603e405092a72276492417e804b001a0dfc02940a58f5a04dc8b340a1822200341bf85bd03d5014e1c597311d2d00b63c1927e801b002c0069399005a4a9c415814d077215dc59d8223294e03bc07a402d801a053401680f51676088c546859b0b2a1922016c00b01f2014c0e1802d008e0fba016c00b001a03e4430802c80a7002c00680f910c20fc4016c1bd21a50036005802d039a4a9c41583b90aee0034059948d014a4d5c0ee400d801600b4415857722760c3495383b9001a2cec07a886d26dd00b6005802d0386072407c925900a61bbc0ab9521067248cc1dc8a0101ea43e497e85c901ba028437d81cb1ef1037607a87970446540c1c58e9680a7002c01681c90386014c0848106806b070c0e480dd0dd2432c01a83ee81bb1ba4865923301ba459a029cb3b24b2088c0298a8d01e9014e005802d04460dac92c80f90392070c02383ef079a434cada81770f3a07a408940478952473c3c181b4805b002c316802d00a60214073804707e200a410287631f11039e0058053010a00b420980f5167649649b788cd112618cc309936f11a61f7407d837707721bec5394053805a104c11192590f3a5c5a016c0530016)))) (q (q (ReplayFast.packedGroup 6 0x14e1c5800100be018c01e9249005e1e3ca2691c1008f399c066809500f601e40238053267623140a0814f222e365203dc37d1745014e023933b0b3a231488b8da3027e39ca023c10521c500f61c380f9046d000602f80030716011c017805f06fa0e1c5dd8ae702521ea40008b3d01fa3eac19581b900fa492449e978907722f745e88be1007a052c496861712d61bfc47188a70d8e11fc2c38bdd24d646bc50586050e8900f65d98105024215f475a8ebd1d7e1d2c3038eba80030e2c1be802f019a064415b838b06fa2eec094838715ce011c01780cd01a210945e8803d1bca2f740298001056e1a844f080dd1e36027415d8f13029a49c2029d135051a014c147403d805e017c1be838b1776161c023842517a204a41c38ae7066e0ce45ee803d29da44d4047820b0026109c09886a10cfd00f61be838b00be0e1c573833917ba011c2128bd1177604a4000803d28561a847a2403d86fa0e2c02f838715ce0ce45ee833717a22eec094802f019a1a8406e807b1d7e051c6e6827d2542148c01e407b805e01ec46d867f0c0e006a06ed5f52f1252e40b9400187160df45dd81290d4239d48f994b91b4a051c00040d187160df40179367019901ce19c8de4808f017c1be838b070e011c0018ae6808f0df41c58009177604a4070802f019a017c2c3843901a205ac0398047028e037412695631e7647cc71840dd801209a419c93ff1cce37948ac91f3174601e47364073805e00240708bbb087203440b594b91e763ce449895630a822f7435393ff0dda01ca023c0e100122eec21c80471db64ffcab18bdc81a31694082812100923b62066c37d07160e1c53d800914a9011e0f791f31d7100be02f8047254e44ec0e682fd005e44440d780bd01ae060438380cd0f962492066c1af0375031e07c88b313a900be01792a722760bf40e6804701ca434c78a80bd240627d40d391fb0a2d00be953913b05fa07341ef804702ce17dc12388612702548c8e792211f1206bc0d391110302046ca239179097e432c32387b91a2e019c6c48d591a5a00bc06340a39ef2027e3c180a8808f02e402f92a7008e139c27480bb013e00b47bc409f808e139c271946e808f017c953913b2222011c2f19436808f011c02f406ba52e46ec1658d4b12ee2f4202fc05f2bed011e05790d92222000c2bb84f10bba16943c890ef013e011c9c0806b159a456446d962a80d707342a0853d2c5605fc0ec9328808f073489d90d9008e01ac16a8acd0a8258aa04fd13b0672364448281a8813b3be415f8f1a812f27142de8925139502260118017045501de5e5810e80df0be4a62405babea5b14ad285b280b31764492830b0fa5011e1fa83f105fa0d0a01dc8c9019a20da015c02b2e4a28e2015c691012d001e003838106f200aa003c00700760154aa2402b8076001c02a811300120fe2003c05b0dd200ec956804700b201bc04f805b02ba00ac00382b70dd2095c24a861d01ee193c0d186fb255a0de465889bb04ba22ea02cc09f0076016c374802b000e0adc12b82f3255a0162037c09f0076016c374802b000e0adc12b82f3255a01bc02cc05906f20372037c09f00b61ba40158007056e095c9568969092a01dc03783791376079ca21819f0d1e08c442884f913d501be01d805b0dd24ab4023c06f06fe5512015c05b000e0adc04f825700b61ba401d8007056e027c015849502ba011c05a93e510b2067c0d1808910a21bec04e87dd0c9e32c4482870a808f016c015891d031100ae02d803b000e12540158927008e02d49f280a3033e213c44a83790d2a03bc00480f0816b125437483c502561bec83386df0b920a44872913f2e21011e01d8179008e0024074402b807602d400480d1005608d2074c379137500ae01d802b27ca0de4077402b80b604ac37d87031ca200ac1bc944281a3016c01d817b01ba1c2c0cf913f043102d601d8047016a03741c08b14808f00ec0bc8381008d02d601d80b527ca0e0407840b580b604ac37d87031ca200ac1c08b12814733ac2dd8cc2805700ec01540a1a7be135a037cb85007701bc050800927e60dfc01d40a184b201be94b806e80d30a4c034406f807600341bf806303cd00ee01d8003022500ee01d9297190d00ee01d95e280d31bfc1d0848510a61dc4474896a807700ec3dc809f000e0adc64382570e220284ace8069013201bc1dc80a3078a047a051c7790cbd028604f8007056e00ec643825700ee057405a80a111ea009405182a90fd21ee43be8779101203fa05ac1c9024501a604f803b000e0adc64382570e220d3c100835d02ae41cc034868d013256741bb8b9f01fe1c743ac813481330d3c10093390526255c448830d109628ac1f74069813e321c83987b9000e0adc12b871100d20ee404c959d045a185c1498d5f090a2d64112409982ae12545cf8eb301fe4a2405a4069813e321c839923302ae01a404c80fb1d66201405ac7010269026604f8c870f72001c15b82570e22567414980990ed249b4b0882251abd026604f8007056e321c12b87112b3a1becb33822680d3217c3e880e920c1011e57785bb15d900ee01d80070402027c15b8c8704ae1ba437787112b3a01a403783b901320b04418882d108a2254443835f25ea14e41f783f101a2070c0234099800e321c377809f056e095c38886e92b3a5a64037c6170526) (q (ReplayFast.packedGroup 6 0x2c0406640618012006c5f0801d1cce2e040248bdd00a6038401791030c46288402f92791dde03ac03d85bd0b8a2f1c89d80cc800b18b4002405780122e0400e8e6700362f843d183c517ba1f04471884d2e22239c3ee802f0e9e0ae4111812b00f5014e1e2870312ea1a3c1b6823b11c622e4426874f05725c42024c01b005e00245c08049016a2f82024c05f005e074407086e50012006c5f08b81078a1e8c03d8e531122418c42597110522090437d90cb0db900be004801b17c22e041e28351003a017c49695d10c2e121437d86ff0e0a2f7407083390d6a00fc3b486ef01290076004801b17c21e8c123805f0656252c5e8801d00024e0434680fd1f5603341dc802f00922f740298057125a51742e281f91d9601ea02bcfab01fa4e0403686eb03b9014e1dc83df073a013449686eb041a0772026c6ff0201012600d801d005e017c9c08fab2492252c37881b90326085c835818f2e865652017c05f1f560ee407e81a10012252c5e88be105220c0c1ee82a5125a00243d189370dfe1c145ee81b901c10076004802e800b1a34002401b8012017c00e801b127a00be0748bc68037017c00e8fab079a0cac4218009005e0124375801b009a03c4877807b0b8201f2026c009291d006e024802f00be00747d583cd01fa068400d81f10d710126017801d0036017c7d583cd01fa068419588430d721bc42268207056a0b7406a923314010076017801b00be007442191c7009900760048049003600bc00e805f2ba2014c0e680cd0b8601f49998bbb2f1204a402280e10d7205ac21c83391e1e08b41f74045839e071c022866f0179014e024801b005e017c94c893d0d7101260178009178e014c00e801b00be1ae419c88432ba2012406685c300fa033402f83391086002473392992a424e64855822d00f616e4859807909fa3a4a024c009003a017c00d8bc700a600bc35c8339108657442cb80e118964a64a908bbb2f12169c11681290872012478740538012017c3d585bf0b76033403e85bd10c201ec0de9166803b002402f801d01c224f45e385bf019a16f407c401d805e006c02f8651003a0fd402f804d86721ae200ec00900be014c5ee8339009a1b94071801d07dd014e00d8651005e1d0c35c4037812a2f1a017c01b129600dc004868d0d6e2f7435980e10192399c02f892d005e2e0442191db275e0f048c0402f852600ba01bc05f1296006c35980e100121adc7338bdd0d1a55345c080c9125a5744017c3510f4e186437e84d31736121200dc009007e006c04e8004803700fc000805f001209a419c8e67108623b45ec801b27fe4a6406d867b17765e240948583005e1bbc1f78037045a46cc32a402f91da0ba415885a71e21006e19c8194800b00241c5837d17ba2f44350800907160df403b80e1007e002c049807b005e0014077803f06fa0e2c5ee800b0a42140c00d91bf00c2151200dc52100a6006c84a912f052d014e3d794d32126110c2ba401b9e8204fc71c400580120e2c017837d17ba017c01f80570a42140c062801b000a006c2a4919b00a63df2062c37d071600245ee803f005e140c2cb806100164124b7e883d222d015e004838b06fa00fc0058bbb0b06169c02b94b92df9024e2de803e80ef00fc1be838b0012017c005865101262f84062807701a2037419580fd1f560f3c1e68db92d420254078c32b0012208c135935d0096081c15a40e98b7a001c411807a81bb00241c5805f007e002c06e80f107e20f3407b886101d103e601a807a81ef0e2c1be948e81e3066c02f40dd80120df41c5805f001603740e1948e81bb00241c5805f0ca200fc00580dd079a0fac6dc80db01d302f42de8007037a01ea06ec0090716017c1be803f0016037407480ef97765e2409485830b4e3d12074c7ad048612a410e80db1b710376004823d026604b43d6801f002612a45d740d1aa9a0f2c3e291db0f0a1eb40998f0b20b208f2062c009071600fc04ed297012b16f403d40938ca200fc1be838b00122f74381809306da239447388a10fba025417b807b013a2f444ae891d1259027638187a712ea06cc0fc822f0e9d02561be838b00121a645ee409380120df41c583c517020dbc1b883b90f762f7401f800b0b2e558c28180932bea0ecc82c8fc500c216a2049cf4903da3d0201fc00b007e0df41c58387178e0024591403f945e00fc1bf8009139500360068d4a80a704f40a28eba805f001c005c02f00a60004005899480a7017c00185c5001600045038053011f208c06240538002002c0478a3900be171450380c700e6291c4ea802f00a6024c4df83c10316278c52186a10221024e4df8a3900be292c29180d313c602d403381111485023e000800b0b8a4a5c503405380020314005c05f00060dfc017800b1a961e3c8e08001005e0692000c00100c60e2c02f803d249200bc066805311b64cec2e1807c80a70004031838b00be00f4924802f00a6023c02380fd1f560cac0e3828d051e07943ec823904261ebc05e85dd08861fcc049842d0405023e029800100c60e2c02f803d2492023c07e8fab06560d1c83581c7051a0a3c0f287d9047202f42d785dd08861fcc8c78acd234604b2047c37d011e01cc5e88bdd0d42054c8e781c707e206ac00d408fa4920fd41f7828d051e071c183873903ca02f42d78b3508862b3203ec37d1765) (ReplayFast.packedGroup 6 0x1400c84950046247411480892902005a00cc0150dde001400c801d0b5a00963dc877f217900760028905002a1bbc956808921de005e3778017298a130a00cc6ef255a087c00e40178dde531402084c8802b58c437780150046005c00a80250032143c05b8161005e092c2da4019804a1c0400a802300321bbc9568027078e3cb2012c0150046006437780050436131c72a80d70ede1dac012871f040a001437780150436131c72a80d7004a1dac01987cd004d00ce2d893a725dd009637784c70986010c00a80050046086c72a80d70ed61dbc012866b04a2058c328825b01aa02fc209913500324ab43a187b90066293401b9399024900de01b8d5702e2351201bc0372e7a116c6904037806e35cc22d8d1c806f09240ef82e70466207441d804f1a3e116c6bb40339ace346c22d8d62804f1ee43bf83ae80471bbc24a8765062e1b7c0e281610e3a0af4380890c8033005400286ef0032086c011802705d222c438086ef03ae1dba013c019000a1bbc00a821b00464bc4013833b064e3954380850702c200bc2da91ab019d009e37780150032008c3b4876f004e00bcb498700805f0584a3a8f4a804f143c76b830b0b6a058438040258dde131ca798e5480471ad400c80050dde009c263802329e639543dc877d17b5008e3778019004e131c2618043004a10cc8d18023023a176400340258dde006401384c31162131c0218005255a1e4477893370a4606f420f91350b6e458c0b1876b004a1f1c8788284804f142c024401da0e616c200cc0150dde005e956821f0b5a085200ac017092a1bbc00e94a9091a4ab400287b90efe42ec1d88e95054e1c0400a954f0f9a1dac8b18f2c802b4e6437792ad002e1254002801d0f721dfc85d82a729523a54497848d003212443bf8e9507623bbc00a881912c900563bf90bb002a0a9c38091990d6a10cc452838d20be3cb200ec5ad0f721e4c10f40198dde001400b8495003a0a9c0f9801f218e1234a54802f004e441cb0b85db1bca3b248b183db025e01540fd8018805f1bbc2f787010ece1f341d84027800a005c24a86ef092252a400e848d004e1dbc8b281f503e6005474a8eff0bea035c5588f851149009e0028017092a1bbca54801d054e07cc74a8700803b0abcaa39498802f1bbc3dc80050dde12843be87930f221dfc3bc8f4b0b6e2f6c2d88163002e131c264850b0a0e143c380975712a23bfc8b482e30b961da4b09854d003a1d0c12386b52106009c6b08d7f1afa35b46bd81df01424e82013c0271aea34cc6b98d5d09ae1fac0194027804e00bc7278d34805f077c017881b10724e8489b8d38805f21bc3f684d7006634da013cd6b1aca358c26f9186803b1dec3c986bd29f2156400e8d3b029235a200ec1fb03fa02c200bc77d0b6e0eb40b185b117b63d2c3bc877f0f221e4c00291352eb2007428585070a1e026c380892112a23bfc8b48017004e172cb0981d30a9a1bbc3b483f32e4251f40178d5b1aa635446a68d5510ca353a017c743048e51f401780371af2348422a8d7a806f00dc6c18d271b1e36346b9818d028601d426d8488806f00ec01b84551a3500ee6928d8b1b0e36046b8814309be01d40c68488806f00dc22a8d2e806f014443284df1aea35bc03a803a805f34fc6a38d411a76350c4328d3c803b1df45ed87910f2616dc0b19759000a44d41d686ef0e86128472a84c3015a035c06a80810ed61dbc12d801d0d86249c155802507ee1af4123802f006e00f47308d4508b6350a01ecd2b1a42348c6948d2700ea133c028803a806f1f7c3f3885b0fb6121c6be88c91b0900be68c8d5708b6355200ec7912e9a0aba002c6ef003a00147c887b9278e00bc17082db010e0a748b487010ed500be00286ef0f724e647c8801d005e0a7416781ca805f4f1c3bf86ef05ba0ebc0438ed70ed6142c0034005803a1bbc2d6848d005e1ee43bf93c71d2a0ec41da8eef010e143c002402f803a124424685ad0dde007c009835b22663a541da8eef06460a7404382e10332004c482806e803b00742d8877d23f900760659389043d001637782dd05c2229415091488003017c00080048037017c002c00300790006004800517a24a5c004807b00a600bc02f8009003a01ec0028bd100362f8400092490d1a1adc3598bdd01c213fc06083b9254e0fbc1418046805f002403d800517a2006c5f087a3177600dc000868d0d6e1acc5ee80e109fe1c0c09c80c1117a0dbc450823e800b00bc0028037801200da002c009005e01ec002801d00be492400080090832171406681cd227620ac08d82832bea056c6d482451b8501269cc8006805f00240178005003a095ca47402f80be0014004801d00362f84924802f17ba01240e692a7227601ac16583c91e2a1edc3bd848f03fe1b6a024c0010d1a017c924839d0f46002412383df00920fbc1f8828304f20c940e380bd0b5e043449690d70c2e013455995f506e20dbc4498f031b76119c3194049873a0f7c1dc8f15009a0434496402fa4920ce4a9086ef2a46142c0838f14800b0014004802f00f60124029c5bd178d012602f92a70b8a0332017c02f0012006c5f080b5170100160178009003a2e04733801b17c2440c0248bdd00a60384311800500ae1bec03080b70356068403686e925ce0ab400a80651a2e1ee2036c0610012007402f807b0b8a))) (q (ReplayFast.packedGroup 6 0xd3ca4d806910a20ee441983f328ee473c4d8400f8012281c51c8419002e28e401589f7039a002450380111486000c005852324fe0e7c007815102be00540738021137d003e0068a4b005627dc00b90ef0a46003c08b8a39039a002400280111486000c0c0841513da16dc2d996172586101c2a18601144645848ac87a10772007c08a81eb08ba291a00bc00902dd003e51c8009140e003c11080111486185c0048a07001a117452380a72e7d003e01589f7039a05fc0a88011148628e40048a070006002c4df80e7277a0052004c005005627dc2fb80111486000c0058009001e26fc94b8a39059600a2007c26b0dee41ac0418321015100264ca808f0022290c94b8a39001e000c00585f7137e07ac004400f932a17dc0088a430006002c0818105256a28e40078015005a208c4df400f8022290c0818003020a4ad451c86172676288c3c8802b13ee41a49cc81eb00ce18d444890630782292c05387a11722467c3df4005805627dc0018005001e040c00b86f700320234b154019a1de041200bc00f000a006401589f70022000c00e801727020244082401d940e01740078103005627dc0e693bc801f07e4001800b004600740074023805627dc00280031046285c54081cd004e4aba007c0191472004452181f9005e4bd2002c0111486006451c861703f200ac4fb8003001626fc112800f148e001400a8209069e008c4a789150aa2211c3468833114601cca30925f094e281a011c005002a26fc00c8a390bee0044521802b13ee000c0058023005a2652002c00f148e000c00589bf003200445218a39005627dc0028023132a04149cc8186800b000c005800f148e00641a68089002200144df8a391486245420989e5005f1064503400f8006002c4df80190022290c51c81f90bee1d0c0178009929e211c44b800f001100be0018019044a26fc51c802b13ee17dc0088a430016040c0118995020a1e4499d8a23005a00543dc86f90f52019c5e6851d01a500b600781108047040c2fb962b004600a600a800f0131008e16582c32e3215dc86c40198f1e17dc3dc8641007d00460088a390dce00640168a068033004448e8a38802300644ca81870022292c4b4802f0c5a00644ca86b90b7e00fa00cc0030016006400a834f005627dc0088a4b0c5a00bc523802303d600d4503802901c20dec0b489b10b82040c4308a17123e029400685a68053006401589f70022292c00186230e52132c3d587d10052434c0f484ed100500a64308016804700ac4fb86eb21de285c31680030b82281c02580c68033000c01589f7005e291c0088a4b0c5a04640f58023117a0f2c42191c7006a4a9c1868019140e14045174023912a52248e380e0802300444ca8023140e170c0a68a168023008c50387bb0dd243bc01589f70dd200bc00390732196125493f839f1eee004405e402380ba00b437584a10f7600ac4fb8023039a170450b8b0100fe00a2017c02f145e00c4019c5bd140d00c6024802f8006005c01589f7005e142c00d8a390dca000c00581d1294203840c787a70df626fc0858775144500be50386e5005b43bc110402b80060de400540038006083a013c82302420234975400186fa0e2c000402589721bfc3b894cc804716f45174021a1b60fd200fc10917c6119c166401d913621244a74019805628f43508a3280134ce400c80090402002a00ac9e300270dfc031800a800b001499840118a1a03b2007c68d007d003602f85d90782004c00681cd038e433402281cf103e591c05e87d30faa1c9c398878329ea48f4b448021093e003c30485f70b4a4ad435c803e801f004c2ec800d039a0f040e39647219a1f540e78255103e016c303937306b20bc2006c013001a17641e08657296e0054007910d02aa1f541e790d302ca049c9c2801f003a4b1cb3c82530b49003e00a94b700260f042ec800f01564e1400884cb003a0c62008c5d9002a0f0400780ab2c8e02b400994b70a221cec3678ae300064e1406f805b21de04846d481c0801f003c00980f2801f0054a5b80130bb21d74072800f141a00440c58516802b52dc2ec801522c21f4c3ea82ff01ca027a00ad4b70026465486940138bb20f0405d80af0172004ca5b84e3011613a405196468027067405c80af017600342ec83c1039a04dcb2384e309de076c30487d500c61e0c3bc8b530f720fac00f80130fb2425401181ad0fca0052011c013003e08ac79386411b7100362ec83c11296008c0068025005e16c4013819d09362d740318091119d009e2ec83c10046003401285b1005e009c92d87790fa601644928809219a1b5c19894b701b245d2006c0230bb20f048888159001a0f348c9802d195900be1e080b320d1009e2ec83c1004600942d8849f00420594b4480ab1452283413840258f0614c401887d280471764a7a85b502aa1df4297906b09de496c24f400da2c2022c86d400b801a273494b80230016274c00d80f48017002c4ea4023939a00364ea862d001a017a005c039138a1aac00588d30fba39c437d802280171aac0f18871139206fc061800b2419008e4e286ab019224b437e89b5139e275c3d58096803b05d491c400b8c86002a00dc01b0016000c35b80168037002c35b80708033017c00180178036031a00ac16d046d001600280150dde005c0af80850049005e00a86ef255a) (q (ReplayFast.packedGroup 2 0x27dc003879120d226fc0028011148628e40068867002a019c04c400d800a06da004d399000f001c002c009140e01740088a430012281c002802b13ee0734007801b148e00344a58a4b16020884291927f002e16dc2d9819708fe172434684ff0049005e001800b137e0044521802b13ee05440af80150412) (ReplayFast.packedGroup 0 0x1002600145178033252e0024001800b0056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39025 : (runProg 6 (evenMask 217) (s39025,get4 s39025 0) p39025).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h36 h46 h64 h69 h76 h91 h94 h100 h109 h124 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s39025 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3425,Z7772,(R u1 Z5 1)⟩,⟨Z882,(R Z4853 u76 76),Z882,Z882⟩,⟨(R u65 Z1692 65),Z5545,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2485,Z6814,Z2485,Z2485⟩⟩,⟨⟨Z286,Z3753,Z286,Z286⟩,⟨Z1012,Z4969,Z1012,Z1012⟩,⟨(R Z1893 u45 45),Z5732,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2660,Z6929,Z2660,Z2660⟩⟩,⟨⟨Z436,(R Z4026 u76 76),Z436,Z436⟩,⟨(R u71 Z1167 71),Z5138,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2044,Z5859,Z2044,Z2044⟩,⟨Z2828,Z7221,Z2828,Z2828⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4737 u76 76),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u28 (R u27 Z1399 27) 28),(R Z5338 u124 124),(R u28 (R u27 Z1399 27) 28),(R u28 (R u27 Z1399 27) 28)⟩,⟨Z2248,Z6570,Z2248,Z2248⟩,⟨(R u121 Z2955 121),Z7484,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3505,Z7796,(R u65 Z32 65)⟩,⟨Z910,(R Z4873 u76 76),Z910,Z910⟩,⟨Z1744,Z5583,Z1744,Z1744⟩,⟨(R u121 Z2542 121),Z6855,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z314 7),Z3787,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1054,Z5006,Z1054,Z1054⟩,⟨Z1924,Z5755,Z1924,Z1924⟩,⟨(R u36 Z2678 36),Z7005,(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨(R Z489 u76 76),Z4177,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1210,Z5175,Z1210,Z1210⟩,⟨(R u121 Z2112 121),Z5986,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2857,Z7259,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z739 71),(R Z4757 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5370,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6726,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u57 Z3030 57),Z7569,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3563,Z7835,(R u65 Z67 65)⟩,⟨(R Z967 u91 91),(R Z4898 u76 76),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1805,(R Z5615 u124 124),Z1805,Z1805⟩,⟨Z2599,Z6883,Z2599,Z2599⟩⟩,⟨⟨(R u7 Z335 7),Z3830,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5045 u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1969,(R Z5781 u124 124),Z1969,Z1969⟩,⟨(R (R Z2718 u100 100) u124 124),Z7055,(R (R Z2718 u100 100) u124 124),(R (R Z2718 u100 100) u124 124)⟩⟩,⟨⟨(R u28 Z556 28),Z4403,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1230,Z5222,Z1230,Z1230⟩,⟨Z2177,Z6138,Z2177,Z2177⟩,⟨Z2877,Z7285,Z2877,Z2877⟩⟩,⟨⟨Z784,(R Z4783 u76 76),Z784,Z784⟩,⟨Z1563,Z5398,Z1563,Z1563⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6755,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7623,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z179,Z3645,Z179,Z179⟩,⟨Z983,Z4933,Z983,Z983⟩,⟨(R u36 Z1828 36),(R Z5645 u124 124),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2640,Z6900,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z368 71),Z3881,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1128 u94 94),Z5081,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1997 7),(R Z5841 u124 124),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2770 u125 125),Z7179,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u109 Z641 109),(R Z4666 u124 124),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1322,(R Z5266 u124 124),Z1322,Z1322⟩,⟨Z2224,Z6358,Z2224,Z2224⟩,⟨Z2917,Z7388,Z2917,Z2917⟩⟩,⟨⟨(R u1 Z817 1),(R Z4820 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u28 Z1611 28),(R Z5417 u124 124),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2434,Z6791,Z2434,Z2434⟩,⟨Z3352,Z7685,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3449,Z7777,(R u1 Z15 1)⟩,⟨Z892,(R Z4858 u76 76),Z892,Z892⟩,⟨(R u65 Z1700 65),Z5550,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6825,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩⟩,⟨⟨Z291,Z3759,Z291,Z291⟩,⟨Z1019,Z4978,Z1019,Z1019⟩,⟨(R Z1897 u45 45),Z5737,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2664,Z6942,Z2664,Z2664⟩⟩,⟨⟨Z456,(R Z4038 u76 76),Z456,Z456⟩,⟨(R u71 Z1174 71),Z5145,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2064,Z5863,Z2064,Z2064⟩,⟨Z2838,Z7226,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z707 7),(R Z4742 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u28 (R u27 Z1403 27) 28),Z5345,(R u28 (R u27 Z1403 27) 28),(R u28 (R u27 Z1403 27) 28)⟩,⟨Z2252,Z6622,Z2252,Z2252⟩,⟨(R u121 Z2962 121),Z7499,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3524,Z7804,(R u1 Z36 1)⟩,⟨Z914,(R Z4884 u76 76),Z914,Z914⟩,⟨Z1757,Z5601,Z1757,Z1757⟩,⟨(R u121 Z2550 121),Z6859,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z319 71),Z3805,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1062,Z5014,Z1062,Z1062⟩,⟨Z1937,Z5768,Z1937,Z1937⟩,⟨(R u36 Z2682 36),Z7014,(R u36 Z2682 36),(R u36 Z2682 36)⟩⟩,⟨⟨(R u27 Z503 27),Z4214,(R u27 Z503 27),(R u27 Z503 27)⟩,⟨Z1217,Z5180,Z1217,Z1217⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6006,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z2862,Z7263,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z746 71),(R Z4762 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1484,Z5375,Z1484,Z1484⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),Z6733,(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨(R u57 (R u27 Z3034 27) 57),Z7598,(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3570,Z7844,(R u65 Z71 65)⟩,⟨Z971,(R Z4902 u76 76),Z971,Z971⟩,⟨(R Z1815 u100 100),(R Z5623 u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2608,Z6887,Z2608,Z2608⟩⟩,⟨⟨(R u7 Z340 7),Z3854,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1103,(R Z5052 u124 124),Z1103,Z1103⟩,⟨(R Z1975 u110 110),Z5785,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7073,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u28 Z562 28),(R Z4462 u124 124),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1234,Z5237,Z1234,Z1234⟩,⟨(R Z2187 u110 110),Z6174,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z2888,Z7292,Z2888,Z2888⟩⟩,⟨⟨Z798,(R Z4790 u76 76),Z798,Z798⟩,⟨Z1582,Z5402,Z1582,Z1582⟩,⟨Z2401,Z6759,Z2401,Z2401⟩,⟨Z3255,Z7636,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3656,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u28 Z987 28),Z4938,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u36 Z1832 36),(R Z5650 u124 124),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2645,Z6906,Z2645,Z2645⟩⟩,⟨⟨Z387,Z3886,Z387,Z387⟩,⟨(R u7 Z1137 7),Z5087,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2013 71),(R Z5845 u124 124),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z2806 126),Z7197,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z653,(R Z4686 u124 124),Z653,Z653⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5275 u124 124),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2233,Z6386,Z2233,Z2233⟩,⟨(R Z2926 u128 128),Z7453,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4828 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5515,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u109 Z2439 109),Z6798,(R u109 Z2439 109),(R u109 Z2439 109)⟩,⟨Z3359,Z7707,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3472,Z7782,(R u65 Z19 65)⟩,⟨Z901,(R Z4863 u76 76),Z901,Z901⟩,⟨Z1706,Z5571,Z1706,Z1706⟩,⟨(R (R Z2506 u110 110) u128 128),Z6834,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨(R Z295 u69 69),Z3775,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1023,Z4985,Z1023,Z1023⟩,⟨(R u109 Z1902 109),Z5742,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2668,Z6976,Z2668,Z2668⟩⟩,⟨⟨Z473,Z4070,Z473,Z473⟩,⟨Z1197,Z5151,Z1197,Z1197⟩,⟨Z2076,(R Z5869 u124 124),Z2076,Z2076⟩,⟨Z2849,Z7234,Z2849,Z2849⟩⟩,⟨⟨(R u7 Z716 7),(R Z4747 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u28 Z1407 28),(R Z5350 u124 124),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u36 Z2257 36),Z6674,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7520,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3530,Z7813,(R u1 Z40 1)⟩,⟨(R u27 Z935 27),(R Z4888 u76 76),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R Z1761 u100 100),(R Z5606 u124 124),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2576,Z6867,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z327 71),Z3822,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1073 u69 69),(R Z5019 u124 124),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1953,Z5773,Z1953,Z1953⟩,⟨Z2693,Z7032,Z2693,Z2693⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),Z4274,(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨Z1222,(R Z5190 u124 124),Z1222,Z1222⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6030,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z2866,Z7267,Z2866,Z2866⟩⟩,⟨⟨Z758,(R (R Z4766 u76 76) u124 124),Z758,Z758⟩,⟨(R (R Z1496 u94 94) u125 125),Z5379,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),Z6743,(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,⟨(R (R Z3069 u91 91) u124 124),Z7604,(R (R Z3069 u91 91) u124 124),(R (R Z3069 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3594,Z7852,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z975 28),Z4908,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u36 Z1820 36),Z5635,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2613,Z6892,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z344 7),Z3861,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1114,Z5062,Z1114,Z1114⟩,⟨(R u7 Z1984 7),Z5796,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2755,Z7145,Z2755,Z2755⟩⟩,⟨⟨Z599,Z4566,Z599,Z599⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5243,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2207,Z6306,Z2207,Z2207⟩,⟨(R (R Z2904 u54 54) u64 64),Z7305,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R Z805 u76 76),(R Z4795 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1594,(R Z5406 u124 124),Z1594,Z1594⟩,⟨Z2426,Z6766,Z2426,Z2426⟩,⟨(R (R Z3259 u125 125) u128 128),Z7656,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3666,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z997,Z4945,Z997,Z997⟩,⟨(R u36 Z1836 36),Z5710,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2649,Z6912,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z418 65),(R Z3982 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1145 7),Z5111,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2021 71),Z5849,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z2813 126),Z7203,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u46 Z665 46),(R Z4702 u124 124),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u28 (R u27 Z1347 27) 28),(R Z5296 u124 124),(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨Z2239,Z6418,Z2239,Z2239⟩,⟨(R u57 Z2939 57),Z7459,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z853 65),(R Z4833 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5519 u124 124),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2444,Z6804,Z2444,Z2444⟩,⟨Z3382,Z7723,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3498,Z7789,(R u65 Z25 65)⟩,⟨Z905,(R Z4867 u76 76),Z905,Z905⟩,⟨(R u36 Z1724 36),Z5578,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u57 Z2518 57),Z6849,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z305 7),Z3782,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1049,(R Z4989 u124 124),Z1049,Z1049⟩,⟨Z1909,Z5749,Z1909,Z1909⟩,⟨(R u36 Z2672 36),Z6987,(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨Z485,(R Z4114 u124 124),Z485,Z485⟩,⟨Z1206,Z5156,Z1206,Z1206⟩,⟨(R Z2081 u100 100),Z5970,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2853,Z7244,Z2853,Z2853⟩⟩,⟨⟨(R u7 Z723 7),(R Z4751 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u28 Z1413 28),Z5366,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2261,Z6719,Z2261,Z2261⟩,⟨(R u57 Z3020 57),Z7542,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3546,Z7825,(R u65 Z63 65)⟩,⟨Z950,(R (R Z4892 u76 76) u124 124),Z950,Z950⟩,⟨(R u36 Z1773 36),Z5611,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6876,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z331 71),Z3826,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1077,Z5036,Z1077,Z1077⟩,⟨Z1960,(R Z5777 u124 124),Z1960,Z1960⟩,⟨(R (R Z2713 u100 100) u124 124),Z7046,(R (R Z2713 u100 100) u124 124),(R (R Z2713 u100 100) u124 124)⟩⟩,⟨⟨(R u28 Z549 28),Z4295,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1226,Z5201,Z1226,Z1226⟩,⟨(R u46 Z2154 46),Z6098,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z2873,Z7274,Z2873,Z2873⟩⟩,⟨⟨Z777,(R Z4774 u76 76),Z777,Z777⟩,⟨Z1553,Z5387,Z1553,Z1553⟩,⟨(R (R u109 Z2347 109) u125 125),Z6749,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z7610,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3619,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z979 28),Z4923,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u36 Z1824 36),Z5640,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2632,Z6896,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z364 71),Z3866,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1123 u94 94),(R Z5071 u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1992 7),(R Z5814 u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2764,Z7154,Z2764,Z2764⟩⟩,⟨⟨(R u109 Z629 109),Z4586,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u121 Z1279 121),Z5258,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2220,Z6342,Z2220,Z2220⟩,⟨Z2910,Z7368,Z2910,Z2910⟩⟩,⟨⟨(R Z809 u76 76),(R Z4813 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1602 u91 91),(R Z5413 u124 124),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u109 Z2430 109),Z6785,(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3321,Z7665,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z267,Z3708,Z267,Z267⟩,⟨Z1003,Z4949,Z1003,Z1003⟩,⟨(R u36 Z1842 36),(R Z5715 u124 124),(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨Z2656,Z6923,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z427 65),(R Z4006 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1158 71),Z5121,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2030,Z5854,Z2030,Z2030⟩,⟨Z2821,Z7213,Z2821,Z2821⟩⟩,⟨⟨Z683,(R Z4722 u124 124),Z683,Z683⟩,⟨(R u28 (R u27 Z1395 27) 28),Z5307,(R u28 (R u27 Z1395 27) 28),(R u28 (R u27 Z1395 27) 28)⟩,⟨(R u36 Z2244 36),Z6502,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u121 Z2949 121),Z7477,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z864,(R Z4837 u76 76),Z864,Z864⟩,⟨(R u1 Z1663 1),Z5539,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2461,Z6810,Z2461,Z2461⟩,⟨Z3388,Z7729,Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3427,Z7773,(R u1 Z6 1)⟩,⟨Z885,(R Z4855 u76 76),Z885,Z885⟩,⟨(R u65 Z1694 65),Z5547,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2487,Z6816,Z2487,Z2487⟩⟩,⟨⟨Z287,Z3754,Z287,Z287⟩,⟨Z1015,Z4972,Z1015,Z1015⟩,⟨Z1894,Z5734,Z1894,Z1894⟩,⟨Z2661,Z6933,Z2661,Z2661⟩⟩,⟨⟨Z440,(R Z4030 u76 76),Z440,Z440⟩,⟨(R u71 Z1169 71),Z5141,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u36 Z2047 36),(R Z5860 u124 124),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2830,Z7222,Z2830,Z2830⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4738 u76 76),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u28 (R u27 Z1400 27) 28),Z5341,(R u28 (R u27 Z1400 27) 28),(R u28 (R u27 Z1400 27) 28)⟩,⟨Z2249,Z6574,Z2249,Z2249⟩,⟨(R u121 Z2956 121),Z7490,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3506,Z7798,(R u65 Z33 65)⟩,⟨Z911,(R (R Z4874 u76 76) u124 124),Z911,Z911⟩,⟨Z1746,(R Z5586 u124 124),Z1746,Z1746⟩,⟨(R u121 Z2544 121),Z6856,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z315 7),Z3789,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1056,Z5008,Z1056,Z1056⟩,⟨Z1925,Z5757,Z1925,Z1925⟩,⟨Z2679,Z7007,Z2679,Z2679⟩⟩,⟨⟨(R Z490 u76 76),Z4179,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1212,(R Z5176 u124 124),Z1212,Z1212⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5994,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z2858,Z7260,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z740 71),(R Z4758 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5371 u124 124),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2291 u76 76) u124 124),Z6727,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u57 (R u27 Z3031 27) 57),Z7576,(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3564,Z7838,(R u65 Z68 65)⟩,⟨(R Z968 u91 91),(R (R Z4899 u76 76) u124 124),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1808,Z5616,Z1808,Z1808⟩,⟨Z2602,Z6884,Z2602,Z2602⟩⟩,⟨⟨(R u7 Z336 7),Z3833,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5047,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1971 u110 110),Z5782,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2719,Z7059,Z2719,Z2719⟩⟩,⟨⟨Z557,Z4430,Z557,Z557⟩,⟨Z1231,Z5224,Z1231,Z1231⟩,⟨(R Z2183 u110 110),Z6142,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z2878,Z7286,Z2878,Z2878⟩⟩,⟨⟨Z787,(R Z4786 u76 76),Z787,Z787⟩,⟨(R u27 Z1565 27),Z5399,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6756,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7625,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3647,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u28 Z984 28),Z4934,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u36 Z1829 36),Z5646,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2642,Z6901,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z369 71),Z3882,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1129,Z5082,Z1129,Z1129⟩,⟨(R u71 Z2007 71),Z5842,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2771 u125 125),Z7185,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u109 Z644 109),Z4674,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5267,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2226,Z6374,Z2226,Z2226⟩,⟨Z2920,Z7439,Z2920,Z2920⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4824 u76 76) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u28 Z1612 28),Z5510,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2435,Z6793,Z2435,Z2435⟩,⟨Z3353,Z7687,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3469,Z7778,(R u1 Z16 1)⟩,⟨Z894,(R Z4859 u76 76),Z894,Z894⟩,⟨(R u65 Z1701 65),Z5566,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6827,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨Z292,Z3761,Z292,Z292⟩,⟨(R Z1020 u92 92),Z4980,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1898,Z5739,Z1898,Z1898⟩,⟨Z2665,Z6944,Z2665,Z2665⟩⟩,⟨⟨Z459,(R (R Z4042 u76 76) u124 124),Z459,Z459⟩,⟨(R u71 Z1175 71),(R Z5146 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2070,(R Z5864 u124 124),Z2070,Z2070⟩,⟨Z2839,Z7227,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z710 7),(R Z4744 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u28 (R u27 Z1404 27) 28),Z5346,(R u28 (R u27 Z1404 27) 28),(R u28 (R u27 Z1404 27) 28)⟩,⟨(R u36 Z2253 36),Z6626,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u121 Z2963 121),Z7508,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3525,Z7806,(R u1 Z37 1)⟩,⟨Z915,(R Z4885 u76 76),Z915,Z915⟩,⟨Z1758,Z5602,Z1758,Z1758⟩,⟨(R u121 Z2551 121),Z6861,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z320 71),Z3806,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1067,Z5015,Z1067,Z1067⟩,⟨(R u46 Z1942 46),Z5770,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u36 Z2683 36),Z7018,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨Z515,Z4235,Z515,Z515⟩,⟨Z1219,(R Z5181 u124 124),Z1219,Z1219⟩,⟨(R u121 Z2123 121),Z6010,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2863,Z7264,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z748 71),(R Z4763 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1485,Z5376,Z1485,Z1485⟩,⟨(R u109 Z2334 109),Z6739,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨(R u121 Z3055 121),Z7599,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3589,Z7845,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z972 28),(R (R Z4903 u76 76) u124 124),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z1816 u100 100),Z5632,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2610,Z6888,Z2610,Z2610⟩⟩,⟨⟨(R u7 Z341 7),Z3858,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1105,Z5053,Z1105,Z1105⟩,⟨(R Z1976 u110 110),(R Z5786 u124 124),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7076,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u28 Z563 28),Z4535,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1235,Z5240,Z1235,Z1235⟩,⟨(R Z2188 u110 110),Z6198,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z2897,Z7294,Z2897,Z2897⟩⟩,⟨⟨Z799,(R Z4792 u76 76),Z799,Z799⟩,⟨Z1583,Z5403,Z1583,Z1583⟩,⟨Z2407,Z6760,Z2407,Z2407⟩,⟨Z3256,Z7639,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3658,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u28 Z988 28),Z4939,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u36 Z1833 36),Z5651,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2646,Z6909,Z2646,Z2646⟩⟩,⟨⟨(R u1 Z389 1),Z3955,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1139 7),Z5102,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2016 71),Z5846,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2807 126),Z7198,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z654,Z4695,Z654,Z654⟩,⟨(R u28 (R u27 Z1342 27) 28),Z5276,(R u28 (R u27 Z1342 27) 28),(R u28 (R u27 Z1342 27) 28)⟩,⟨Z2236,Z6398,Z2236,Z2236⟩,⟨(R Z2928 u128 128),Z7454,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u65 Z847 65),(R Z4829 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1640,Z5516,Z1640,Z1640⟩,⟨(R u109 Z2440 109),Z6799,(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3372,Z7708,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3473,Z7783,(R u65 Z21 65)⟩,⟨Z902,(R Z4864 u76 76),Z902,Z902⟩,⟨Z1712,Z5574,Z1712,Z1712⟩,⟨Z2507,Z6835,Z2507,Z2507⟩⟩,⟨⟨(R Z296 u69 69),Z3776,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1032,Z4986,Z1032,Z1032⟩,⟨Z1903,Z5744,Z1903,Z1903⟩,⟨(R u36 Z2669 36),Z6977,(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨Z476,Z4082,Z476,Z476⟩,⟨Z1198,Z5152,Z1198,Z1198⟩,⟨(R Z2077 u100 100),(R Z5871 u124 124),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2850,Z7236,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z719 7),(R Z4748 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u28 Z1408 28),Z5351,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2258,Z6713,Z2258,Z2258⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7538,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3531,Z7814,(R u1 Z41 1)⟩,⟨Z940,(R Z4889 u76 76),Z940,Z940⟩,⟨(R Z1762 u100 100),Z5607,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6869,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z328 71),Z3823,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1074 u69 69),Z5020,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1954,Z5774,Z1954,Z1954⟩,⟨Z2696,Z7038,Z2696,Z2696⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z4278,(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨Z1223,(R Z5192 u124 124),Z1223,Z1223⟩,⟨Z2136,Z6050,Z2136,Z2136⟩,⟨Z2868,Z7268,Z2868,Z2868⟩⟩,⟨⟨Z770,(R Z4767 u76 76),Z770,Z770⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5380 u124 124),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),Z6744,(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,⟨(R u28 Z3091 28),Z7605,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3596,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z976,Z4915,Z976,Z976⟩,⟨(R u36 Z1821 36),(R Z5636 u124 124),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2619,Z6893,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z361 71),Z3862,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1115,Z5066,Z1115,Z1115⟩,⟨(R u7 Z1986 7),Z5799,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2757,Z7147,Z2757,Z2757⟩⟩,⟨⟨(R Z621 u45 45),Z4571,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u121 Z1268 121),Z5244,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2210,Z6318,Z2210,Z2210⟩,⟨Z2905,Z7362,Z2905,Z2905⟩⟩,⟨⟨(R Z806 u76 76),(R Z4796 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1595,Z5409,Z1595,Z1595⟩,⟨(R Z2427 u45 45),Z6775,(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7658,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3668,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z999,Z4946,Z999,Z999⟩,⟨(R u36 Z1837 36),Z5711,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2651,Z6913,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z421 65),(R Z3986 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1146 7),Z5116,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2022 71),(R Z5850 u124 124),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z2815 126),Z7204,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u46 Z667 46),(R Z4703 u124 124),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u28 (R u27 Z1349 27) 28),(R Z5301 u124 124),(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨Z2240,Z6422,Z2240,Z2240⟩,⟨(R u57 Z2945 57),Z7460,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4834 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5520,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2446,Z6806,Z2446,Z2446⟩,⟨Z3384,Z7725,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3500,Z7790,(R u65 Z26 65)⟩,⟨Z907,(R Z4869 u76 76),Z907,Z907⟩,⟨(R u36 Z1726 36),(R Z5579 u124 124),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u121 Z2535 121),Z6851,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3783,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1050,Z4990,Z1050,Z1050⟩,⟨(R u109 Z1911 109),(R Z5750 u124 124),(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R u36 Z2674 36),Z6988,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨Z486,Z4126,Z486,Z486⟩,⟨Z1207,Z5159,Z1207,Z1207⟩,⟨(R Z2082 u100 100),Z5974,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2854,Z7246,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z725 7),(R Z4752 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u28 Z1414 28),Z5367,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u36 Z2262 36),Z6720,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R u57 Z3021 57),Z7547,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3547,Z7827,(R u65 Z64 65)⟩,⟨Z956,(R Z4893 u76 76),Z956,Z956⟩,⟨Z1791,Z5612,Z1791,Z1791⟩,⟨(R (R Z2586 u54 54) u58 58),Z6878,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z332 71),Z3827,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1079,Z5037,Z1079,Z1079⟩,⟨Z1962,Z5778,Z1962,Z1962⟩,⟨(R Z2715 u100 100),Z7048,(R Z2715 u100 100),(R Z2715 u100 100)⟩⟩,⟨⟨Z551,Z4298,Z551,Z551⟩,⟨Z1227,Z5205,Z1227,Z1227⟩,⟨(R Z2160 u58 58),Z6114,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z2874,Z7276,Z2874,Z2874⟩⟩,⟨⟨Z779,(R Z4775 u76 76),Z779,Z779⟩,⟨(R u27 Z1554 27),(R Z5388 u124 124),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6751,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3211,Z7613,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z141,Z3620,Z141,Z141⟩,⟨Z980,Z4924,Z980,Z980⟩,⟨(R u36 Z1825 36),(R Z5641 u124 124),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2634,Z6897,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z365 71),Z3868,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1124 u94 94),Z5075,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1993 7),Z5838,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2766 u125 125),Z7156,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z631,Z4603,Z631,Z631⟩,⟨(R u121 Z1280 121),Z5262,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2221,Z6346,Z2221,Z2221⟩,⟨Z2911,Z7369,Z2911,Z2911⟩⟩,⟨⟨(R Z810 u76 76),(R Z4816 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1604 u91 91),Z5414,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u109 Z2431 109),Z6786,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3326,Z7672,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z268,Z3710,Z268,Z268⟩,⟨Z1006,(R Z4950 u124 124),Z1006,Z1006⟩,⟨(R u36 Z1843 36),Z5716,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨Z2657,Z6925,Z2657,Z2657⟩⟩,⟨⟨(R u65 Z428 65),(R Z4010 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1161 71),Z5122,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u36 Z2036 36),(R Z5855 u124 124),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2825,Z7215,Z2825,Z2825⟩⟩,⟨⟨Z689,(R Z4733 u76 76),Z689,Z689⟩,⟨(R u28 (R u27 Z1396 27) 28),Z5330,(R u28 (R u27 Z1396 27) 28),(R u28 (R u27 Z1396 27) 28)⟩,⟨Z2245,Z6506,Z2245,Z2245⟩,⟨(R u121 Z2951 121),Z7479,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z875,(R Z4849 u76 76),Z875,Z875⟩,⟨(R u1 Z1666 1),(R Z5540 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2463,Z6811,Z2463,Z2463⟩,⟨Z3390,Z7769,Z3390,Z3390⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3445,Z7774,(R u1 Z12 1)⟩,⟨Z887,(R Z4856 u76 76),Z887,Z887⟩,⟨(R u65 Z1695 65),Z5548,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2489,Z6817,Z2489,Z2489⟩⟩,⟨⟨Z288,Z3756,Z288,Z288⟩,⟨(R Z1017 u92 92),Z4975,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R Z1895 u45 45),Z5735,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨Z2662,Z6937,Z2662,Z2662⟩⟩,⟨⟨Z452,(R Z4031 u76 76),Z452,Z452⟩,⟨(R u71 Z1171 71),Z5142,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2058,Z5861,Z2058,Z2058⟩,⟨Z2836,Z7223,Z2836,Z2836⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4740 u76 76),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u28 (R u27 Z1401 27) 28),Z5342,(R u28 (R u27 Z1401 27) 28),(R u28 (R u27 Z1401 27) 28)⟩,⟨(R u36 Z2250 36),Z6578,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u121 Z2957 121),Z7492,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3517,Z7799,(R (R u65 Z34 65) u69 69)⟩,⟨Z912,(R Z4875 u76 76),Z912,Z912⟩,⟨Z1755,Z5598,Z1755,Z1755⟩,⟨(R u121 Z2547 121),Z6857,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z316 7),Z3801,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1058,Z5009,Z1058,Z1058⟩,⟨Z1928,Z5758,Z1928,Z1928⟩,⟨(R u36 Z2680 36),Z7011,(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨Z491,(R Z4182 u124 124),Z491,Z491⟩,⟨Z1213,Z5177,Z1213,Z1213⟩,⟨(R u121 Z2117 121),Z5998,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2859,Z7261,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z742 71),(R Z4759 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5372,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),Z6729,(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨(R u57 Z3032 57),Z7584,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3566,Z7840,(R u65 Z69 65)⟩,⟨(R Z969 u91 91),(R Z4900 u76 76),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1813 u100 100),Z5618,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2605,Z6885,Z2605,Z2605⟩⟩,⟨⟨(R u7 Z337 7),Z3835,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5050,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1972 u110 110),Z5783,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2735,Z7064,Z2735,Z2735⟩⟩,⟨⟨(R u28 Z558 28),Z4441,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1232,Z5234,Z1232,Z1232⟩,⟨(R Z2185 u110 110),Z6150,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z2884,Z7288,Z2884,Z2884⟩⟩,⟨⟨Z788,(R Z4788 u76 76),Z788,Z788⟩,⟨(R u27 Z1566 27),Z5400,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6757,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7628,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3649,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u28 Z985 28),(R Z4935 u124 124),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u36 Z1830 36),(R Z5648 u124 124),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2643,Z6903,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z370 71),Z3883,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1132 7),Z5085,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2010 71),Z5843,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z2800 126),Z7193,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R Z646 u69 69),Z4675,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5271,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2230,Z6378,Z2230,Z2230⟩,⟨Z2923,Z7440,Z2923,Z2923⟩⟩,⟨⟨(R u65 Z840 65),(R Z4825 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1614,Z5511,Z1614,Z1614⟩,⟨Z2437,Z6794,Z2437,Z2437⟩,⟨Z3355,Z7697,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3470,Z7780,(R u1 Z17 1)⟩,⟨Z895,(R Z4861 u76 76),Z895,Z895⟩,⟨(R u65 Z1703 65),Z5569,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6831,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨Z293,Z3762,Z293,Z293⟩,⟨(R Z1021 u92 92),Z4981,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u109 Z1899 109),Z5740,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2666,Z6955,Z2666,Z2666⟩⟩,⟨⟨Z464,(R Z4046 u76 76),Z464,Z464⟩,⟨Z1182,Z5147,Z1182,Z1182⟩,⟨Z2071,(R Z5866 u124 124),Z2071,Z2071⟩,⟨Z2847,Z7230,Z2847,Z2847⟩⟩,⟨⟨(R u7 Z713 7),(R Z4745 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u28 Z1405 28),Z5348,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2254,Z6630,Z2254,Z2254⟩,⟨(R (R u121 Z2964 121) u125 125),Z7510,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3527,Z7808,(R u1 Z38 1)⟩,⟨Z916,(R Z4886 u76 76),Z916,Z916⟩,⟨(R Z1759 u100 100),Z5604,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2560,Z6864,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z321 71),Z3809,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1070 u69 69),Z5017,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R Z1947 u54 54),Z5771,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u36 Z2685 36),Z7027,(R u36 Z2685 36),(R u36 Z2685 36)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4246 u124 124),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1220,(R Z5185 u124 124),Z1220,Z1220⟩,⟨(R u121 Z2125 121),Z6022,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2864,Z7265,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z749 71),(R Z4764 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1487,Z5377,Z1487,Z1487⟩,⟨(R u109 Z2336 109),Z6740,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨(R u121 Z3056 121),Z7601,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3591,Z7848,(R u7 (R u1 Z99 1) 7)⟩,⟨Z973,Z4904,Z973,Z973⟩,⟨Z1817,Z5633,Z1817,Z1817⟩,⟨Z2611,Z6889,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z342 7),Z3859,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1106,(R Z5054 u124 124),Z1106,Z1106⟩,⟨Z1977,Z5787,Z1977,Z1977⟩,⟨(R (R Z2744 u54 54) u61 61),Z7078,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u28 Z565 28),(R Z4546 u124 124),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5241,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2189,Z6294,Z2189,Z2189⟩,⟨(R (R Z2899 u54 54) u64 64),Z7298,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z800,(R Z4793 u76 76),Z800,Z800⟩,⟨Z1588,Z5404,Z1588,Z1588⟩,⟨(R Z2423 u45 45),Z6762,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3257,Z7641,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3661,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z989,Z4941,Z989,Z989⟩,⟨(R u36 Z1834 36),(R Z5652 u124 124),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2647,Z6910,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z398 1),(R Z3974 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1141 7),Z5105,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),Z5847,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2809 126),Z7200,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z657,Z4698,Z657,Z657⟩,⟨(R u28 (R u27 Z1344 27) 28),Z5292,(R u28 (R u27 Z1344 27) 28),(R u28 (R u27 Z1344 27) 28)⟩,⟨Z2237,Z6406,Z2237,Z2237⟩,⟨(R Z2929 u128 128),Z7456,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4831 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1653 u92 92) u94 94),Z5517,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R u109 Z2441 109),Z6801,(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3373,Z7714,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3488,Z7785,(R u65 Z22 65)⟩,⟨Z903,(R Z4865 u76 76),Z903,Z903⟩,⟨(R u36 Z1715 36),(R Z5575 u124 124),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R u57 Z2509 57),Z6837,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R Z297 u69 69),Z3778,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1044,Z4987,Z1044,Z1044⟩,⟨(R u109 Z1905 109),(R Z5745 u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2670,Z6978,Z2670,Z2670⟩⟩,⟨⟨Z483,Z4094,Z483,Z483⟩,⟨Z1203,Z5154,Z1203,Z1203⟩,⟨(R Z2078 u100 100),(R Z5872 u124 124),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2851,Z7240,Z2851,Z2851⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4749 u76 76) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u28 Z1409 28),Z5363,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u36 Z2259 36),Z6714,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3018,Z7539,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3534,Z7817,(R u1 Z45 1)⟩,⟨Z944,(R Z4890 u76 76),Z944,Z944⟩,⟨(R Z1764 u100 100),Z5608,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6872,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z329 71),Z3824,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1075 u69 69),Z5025,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1956,Z5775,Z1956,Z1956⟩,⟨Z2699,Z7042,Z2699,Z2699⟩⟩,⟨⟨Z547,Z4286,Z547,Z547⟩,⟨Z1224,Z5197,Z1224,Z1224⟩,⟨(R u46 Z2141 46),Z6074,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z2869,Z7270,Z2869,Z2869⟩⟩,⟨⟨Z771,(R Z4771 u76 76),Z771,Z771⟩,⟨(R (R Z1498 u94 94) u125 125),Z5381,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z6746,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7607,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3613,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z977,(R Z4919 u124 124),Z977,Z977⟩,⟨(R u36 Z1822 36),Z5637,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2620,Z6894,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z362 71),Z3863,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1118,Z5067,Z1118,Z1118⟩,⟨(R u7 Z1987 7),(R Z5800 u124 124),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2758,Z7148,Z2758,Z2758⟩⟩,⟨⟨(R Z625 u45 45),Z4574,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u121 Z1270 121),(R Z5245 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2216,Z6322,Z2216,Z2216⟩,⟨Z2907,Z7366,Z2907,Z2907⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4797 u76 76) u124 124),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1600 u91 91),(R Z5410 u124 124),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u109 Z2428 109),Z6777,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7659,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3670,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1000,Z4947,Z1000,Z1000⟩,⟨(R u36 Z1838 36),Z5713,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2652,Z6915,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z422 65),(R Z3998 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1148 7),Z5117,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2023 71),Z5851,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z2816 126),Z7206,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z679,Z4707,Z679,Z679⟩,⟨(R u28 (R u27 Z1350 27) 28),Z5302,(R u28 (R u27 Z1350 27) 28),(R u28 (R u27 Z1350 27) 28)⟩,⟨Z2241,Z6426,Z2241,Z2241⟩,⟨(R u57 Z2946 57),Z7464,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z856 65),(R Z4835 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5532,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2452,Z6807,Z2452,Z2452⟩,⟨Z3385,Z7727,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3501,Z7792,(R u65 Z27 65)⟩,⟨Z908,(R Z4870 u76 76),Z908,Z908⟩,⟨Z1729,Z5580,Z1729,Z1729⟩,⟨(R u121 Z2538 121),Z6852,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z309 7),Z3784,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1051,Z5002,Z1051,Z1051⟩,⟨(R u109 Z1914 109),(R Z5752 u124 124),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R u36 Z2676 36),Z6990,(R u36 Z2676 36),(R u36 Z2676 36)⟩⟩,⟨⟨(R Z487 u76 76),Z4150,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1208,(R Z5163 u124 124),Z1208,Z1208⟩,⟨Z2083,Z5978,Z2083,Z2083⟩,⟨Z2855,Z7257,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z733 71),(R Z4754 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1447,Z5368,Z1447,Z1447⟩,⟨Z2269,Z6723,Z2269,Z2269⟩,⟨(R u57 (R u27 Z3022 27) 57),Z7559,(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3548,Z7828,(R u65 Z65 65)⟩,⟨(R Z964 u91 91),(R Z4895 u76 76),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1802,Z5613,Z1802,Z1802⟩,⟨Z2589,Z6879,Z2589,Z2589⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3828,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1082,Z5039,Z1082,Z1082⟩,⟨Z1963,Z5779,Z1963,Z1963⟩,⟨(R (R Z2716 u100 100) u124 124),Z7049,(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩⟩,⟨⟨(R u28 Z552 28),(R Z4306 u124 124),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1228,(R Z5206 u124 124),Z1228,Z1228⟩,⟨Z2164,Z6118,Z2164,Z2164⟩,⟨Z2875,Z7278,Z2875,Z2875⟩⟩,⟨⟨Z780,(R Z4777 u76 76),Z780,Z780⟩,⟨Z1557,Z5389,Z1557,Z1557⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6752,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3231,Z7614,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3642,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u28 Z981 28),Z4927,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u36 Z1826 36),Z5642,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2635,Z6898,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z366 71),Z3875,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1126 u94 94),Z5077,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1995 7),Z5839,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2767 u125 125),Z7165,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u109 Z632 109),(R Z4614 u124 124),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1288,Z5263,Z1288,Z1288⟩,⟨Z2222,Z6350,Z2222,Z2222⟩,⟨Z2914,Z7379,Z2914,Z2914⟩⟩,⟨⟨Z811,(R Z4817 u76 76),Z811,Z811⟩,⟨(R Z1605 u91 91),(R Z5415 u124 124),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2432,Z6788,Z2432,Z2432⟩,⟨Z3335,Z7680,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z269,Z3716,Z269,Z269⟩,⟨Z1008,Z4951,Z1008,Z1008⟩,⟨(R u36 Z1844 36),Z5719,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨Z2658,Z6926,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z430 65),(R Z4014 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1163 71),Z5124,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u36 Z2041 36),Z5857,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2826,Z7216,Z2826,Z2826⟩⟩,⟨⟨(R Z699 u94 94),(R Z4734 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u28 (R u27 Z1397 27) 28),Z5333,(R u28 (R u27 Z1397 27) 28),(R u28 (R u27 Z1397 27) 28)⟩,⟨Z2246,Z6510,Z2246,Z2246⟩,⟨(R u121 Z2952 121),Z7481,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z877,(R Z4850 u76 76),Z877,Z877⟩,⟨(R u1 Z1672 1),Z5541,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2472,Z6812,Z2472,Z2472⟩,⟨Z3413,Z7770,Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3446,Z7775,(R u1 Z13 1)⟩,⟨Z891,(R (R Z4857 u76 76) u124 124),Z891,Z891⟩,⟨(R u65 Z1698 65),(R Z5549 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2498,Z6818,Z2498,Z2498⟩⟩,⟨⟨Z289,Z3757,Z289,Z289⟩,⟨(R Z1018 u92 92),Z4976,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R Z1896 u45 45),(R Z5736 u124 124),(R Z1896 u45 45),(R Z1896 u45 45)⟩,⟨Z2663,Z6940,Z2663,Z2663⟩⟩,⟨⟨Z453,(R Z4034 u76 76),Z453,Z453⟩,⟨(R u71 Z1172 71),Z5144,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2059,(R Z5862 u124 124),Z2059,Z2059⟩,⟨Z2837,Z7225,Z2837,Z2837⟩⟩,⟨⟨Z705,(R Z4741 u76 76),Z705,Z705⟩,⟨(R u28 (R u27 Z1402 27) 28),Z5343,(R u28 (R u27 Z1402 27) 28),(R u28 (R u27 Z1402 27) 28)⟩,⟨(R u36 Z2251 36),Z6606,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u121 Z2961 121),Z7497,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨Z35,Z3519,Z7801,Z35⟩,⟨Z913,(R Z4883 u76 76),Z913,Z913⟩,⟨Z1756,Z5599,Z1756,Z1756⟩,⟨(R u121 Z2548 121),Z6858,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z317 7),Z3803,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1060,(R Z5010 u124 124),Z1060,Z1060⟩,⟨Z1931,(R Z5759 u124 124),Z1931,Z1931⟩,⟨Z2681,Z7012,Z2681,Z2681⟩⟩,⟨⟨(R Z492 u76 76),Z4201,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1215,Z5178,Z1215,Z1215⟩,⟨(R u121 Z2119 121),Z6002,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2860,Z7262,Z2860,Z2860⟩⟩,⟨⟨(R u71 Z745 71),(R Z4761 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5373,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),Z6731,(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨(R u57 (R u27 Z3033 27) 57),Z7586,(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3568,Z7843,(R u65 Z70 65)⟩,⟨Z970,(R (R Z4901 u76 76) u124 124),Z970,Z970⟩,⟨(R Z1814 u100 100),Z5621,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2607,Z6886,Z2607,Z2607⟩⟩,⟨⟨(R u7 Z339 7),Z3837,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5051,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1974 u110 110),(R Z5784 u124 124),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7069,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u28 Z560 28),Z4451,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1233,Z5236,Z1233,Z1233⟩,⟨Z2186,Z6166,Z2186,Z2186⟩,⟨Z2885,Z7289,Z2885,Z2885⟩⟩,⟨⟨Z794,(R Z4789 u76 76),Z794,Z794⟩,⟨Z1581,(R Z5401 u124 124),Z1581,Z1581⟩,⟨(R u46 (R Z2370 u45 45) 46),Z6758,(R u46 (R Z2370 u45 45) 46),(R u46 (R Z2370 u45 45) 46)⟩,⟨Z3254,Z7632,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3651,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z986,Z4936,Z986,Z986⟩,⟨(R u36 Z1831 36),Z5649,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2644,Z6905,Z2644,Z2644⟩⟩,⟨⟨Z386,Z3884,Z386,Z386⟩,⟨(R u7 Z1135 7),(R Z5086 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2012 71),Z5844,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z2803 126),Z7194,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z652,Z4682,Z652,Z652⟩,⟨(R Z1339 u94 94),Z5274,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2232,Z6382,Z2232,Z2232⟩,⟨(R Z2925 u128 128),Z7443,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4827 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u28 Z1623 28),Z5514,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u109 Z2438 109),Z6795,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3357,Z7701,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3471,Z7781,(R u1 Z18 1)⟩,⟨Z899,(R Z4862 u76 76),Z899,Z899⟩,⟨(R u65 Z1704 65),(R Z5570 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2505 u128 128),Z6832,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R Z294 u69 69),Z3763,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1022 u92 92),Z4984,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1900,(R Z5741 u124 124),Z1900,Z1900⟩,⟨Z2667,Z6957,Z2667,Z2667⟩⟩,⟨⟨Z472,Z4058,Z472,Z472⟩,⟨Z1195,Z5150,Z1195,Z1195⟩,⟨Z2072,(R Z5868 u124 124),Z2072,Z2072⟩,⟨Z2848,Z7231,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z714 7),(R Z4746 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u28 Z1406 28),Z5349,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R u36 Z2256 36),Z6650,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7518,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3528,Z7810,(R u1 Z39 1)⟩,⟨Z917,(R (R Z4887 u76 76) u124 124),Z917,Z917⟩,⟨(R Z1760 u100 100),Z5605,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2570,Z6865,Z2570,Z2570⟩⟩,⟨⟨(R u71 Z322 71),Z3818,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1072 u69 69),Z5018,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1951,(R Z5772 u124 124),Z1951,Z1951⟩,⟨(R u36 Z2686 36),Z7029,(R u36 Z2686 36),(R u36 Z2686 36)⟩⟩,⟨⟨(R Z541 u76 76),Z4262,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1221,(R Z5188 u124 124),Z1221,Z1221⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6026,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z2865,Z7266,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z751 71),(R Z4765 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5378,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u109 Z2339 109),Z6741,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨(R u121 Z3058 121),Z7603,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3593,Z7851,(R u7 (R u1 Z100 1) 7)⟩,⟨Z974,Z4905,Z974,Z974⟩,⟨(R u36 Z1819 36),Z5634,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2612,Z6890,Z2612,Z2612⟩⟩,⟨⟨(R u7 Z343 7),Z3860,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1108,Z5055,Z1108,Z1108⟩,⟨(R u7 Z1981 7),(R Z5788 u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2748,Z7080,Z2748,Z2748⟩⟩,⟨⟨(R u28 Z566 28),Z4562,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u57 Z1242 57),Z5242,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,Z6298,Z2198,Z2198⟩,⟨(R (R Z2900 u54 54) u64 64),Z7303,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z804,(R Z4794 u76 76),Z804,Z804⟩,⟨Z1589,Z5405,Z1589,Z1589⟩,⟨(R Z2425 u45 45),Z6763,(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7652,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3663,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z990 28),Z4942,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u36 Z1835 36),Z5708,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2648,Z6911,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z415 65),(R Z3978 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1143 7),Z5108,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),(R Z5848 u124 124),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2812 126),Z7202,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z663,Z4699,Z663,Z663⟩,⟨(R u28 (R u27 Z1346 27) 28),Z5295,(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨Z2238,Z6414,Z2238,Z2238⟩,⟨(R Z2930 u128 128),Z7457,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4832 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5518,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u109 Z2443 109),Z6802,(R u109 Z2443 109),(R u109 Z2443 109)⟩,⟨Z3375,Z7717,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3489,Z7787,(R u65 Z23 65)⟩,⟨Z904,(R (R Z4866 u76 76) u124 124),Z904,Z904⟩,⟨(R u36 Z1723 36),Z5576,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u57 Z2512 57),Z6848,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R Z298 u69 69),Z3780,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1046,Z4988,Z1046,Z1046⟩,⟨(R u109 Z1908 109),(R Z5748 u124 124),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2671,Z6980,Z2671,Z2671⟩⟩,⟨⟨Z484,Z4103,Z484,Z484⟩,⟨Z1205,(R Z5155 u124 124),Z1205,Z1205⟩,⟨(R Z2079 u100 100),Z5962,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2852,Z7241,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z722 7),(R Z4750 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u28 Z1410 28),Z5364,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u36 Z2260 36),Z6717,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R u57 Z3019 57),Z7541,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3545,Z7823,(R u65 Z62 65)⟩,⟨Z947,(R Z4891 u76 76),Z947,Z947⟩,⟨Z1765,Z5610,Z1765,Z1765⟩,⟨(R Z2584 u58 58),Z6874,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u71 Z330 71),Z3825,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1076,(R Z5027 u124 124),Z1076,Z1076⟩,⟨Z1957,Z5776,Z1957,Z1957⟩,⟨Z2705,Z7044,Z2705,Z2705⟩⟩,⟨⟨Z548,Z4290,Z548,Z548⟩,⟨Z1225,Z5198,Z1225,Z1225⟩,⟨(R u46 Z2149 46),Z6078,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z2872,Z7273,Z2872,Z2872⟩⟩,⟨⟨Z774,(R Z4773 u76 76),Z774,Z774⟩,⟨(R Z1499 u125 125),Z5383,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),Z6748,(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨(R u126 Z3204 126),Z7608,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3617,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z978 28),Z4921,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u36 Z1823 36),Z5639,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2623,Z6895,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z363 71),Z3864,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1121,Z5069,Z1121,Z1121⟩,⟨(R u7 Z1990 7),Z5804,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2761,Z7153,Z2761,Z2761⟩⟩,⟨⟨Z628,(R Z4582 u124 124),Z628,Z628⟩,⟨(R u121 Z1271 121),Z5246,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2217,Z6330,Z2217,Z2217⟩,⟨Z2908,Z7367,Z2908,Z2908⟩⟩,⟨⟨Z808,(R Z4798 u76 76),Z808,Z808⟩,⟨(R Z1601 u91 91),Z5412,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u109 Z2429 109),Z6784,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨(R Z3263 u125 125),Z7663,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨Z247,Z3672,Z247,Z247⟩,⟨Z1002,Z4948,Z1002,Z1002⟩,⟨(R u36 Z1839 36),Z5714,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2655,Z6919,Z2655,Z2655⟩⟩,⟨⟨(R u65 Z424 65),(R Z3999 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1149 7),Z5120,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2024,(R Z5852 u124 124),Z2024,Z2024⟩,⟨(R u126 Z2818 126),Z7207,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z680,(R Z4714 u124 124),Z680,Z680⟩,⟨(R u27 Z1358 27),Z5304,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2242,Z6466,Z2242,Z2242⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7466,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z859,(R (R Z4836 u76 76) u124 124),Z859,Z859⟩,⟨Z1659,Z5538,Z1659,Z1659⟩,⟨Z2454,Z6809,Z2454,Z2454⟩,⟨Z3386,Z7728,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3503,Z7793,(R u65 Z31 65)⟩,⟨Z909,(R Z4872 u76 76),Z909,Z909⟩,⟨Z1743,(R Z5582 u124 124),Z1743,Z1743⟩,⟨(R u121 Z2541 121),Z6854,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z312 7),Z3786,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1053,Z5005,Z1053,Z1053⟩,⟨(R Z1920 u69 69),Z5754,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2677,Z7001,Z2677,Z2677⟩⟩,⟨⟨(R Z488 u76 76),Z4171,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1209,Z5173,Z1209,Z1209⟩,⟨(R u57 Z2086 57),Z5982,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2856,Z7258,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z736 71),(R Z4755 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1461,Z5369,Z1461,Z1461⟩,⟨(R (R Z2289 u100 100) u124 124),Z6725,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R u57 Z3029 57),Z7562,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3550,Z7832,(R u65 Z66 65)⟩,⟨Z966,(R (R Z4896 u76 76) u124 124),Z966,Z966⟩,⟨Z1803,Z5614,Z1803,Z1803⟩,⟨Z2598,Z6880,Z2598,Z2598⟩⟩,⟨⟨Z334,Z3829,Z334,Z334⟩,⟨Z1088,(R Z5040 u124 124),Z1088,Z1088⟩,⟨Z1966,Z5780,Z1966,Z1966⟩,⟨(R (R Z2717 u100 100) u124 124),Z7051,(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩⟩,⟨⟨(R u28 Z554 28),Z4310,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1229,Z5207,Z1229,Z1229⟩,⟨Z2166,Z6126,Z2166,Z2166⟩,⟨Z2876,Z7283,Z2876,Z2876⟩⟩,⟨⟨Z783,(R (R Z4782 u76 76) u124 124),Z783,Z783⟩,⟨(R u27 Z1560 27),Z5397,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6753,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7621,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z162,Z3644,Z162,Z162⟩,⟨Z982,Z4931,Z982,Z982⟩,⟨(R u36 Z1827 36),Z5644,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2638,Z6899,Z2638,Z2638⟩⟩,⟨⟨(R u71 Z367 71),Z3880,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1127 u94 94),Z5078,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1996 7),Z5840,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2769 u125 125),Z7168,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u109 Z635 109),Z4655,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5265,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2223,Z6354,Z2223,Z2223⟩,⟨Z2916,Z7387,Z2916,Z2916⟩⟩,⟨⟨(R u1 Z814 1),(R Z4819 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1606,Z5416,Z1606,Z1606⟩,⟨Z2433,Z6789,Z2433,Z2433⟩,⟨Z3351,Z7683,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z270,Z3746,Z270,Z270⟩,⟨Z1009,Z4966,Z1009,Z1009⟩,⟨Z1871,Z5724,Z1871,Z1871⟩,⟨Z2659,Z6928,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z431 65),(R Z4022 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1165 71),(R Z5125 u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u36 Z2042 36),(R Z5858 u124 124),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2827,Z7220,Z2827,Z2827⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4735 u76 76),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u28 (R u27 Z1398 27) 28),Z5337,(R u28 (R u27 Z1398 27) 28),(R u28 (R u27 Z1398 27) 28)⟩,⟨(R u36 Z2247 36),Z6530,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u121 Z2953 121),Z7482,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z879,(R Z4852 u76 76),Z879,Z879⟩,⟨(R u65 Z1689 65),Z5544,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2479 u64 64),Z6813,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3422,Z7771,Z3422,Z3422⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39025 ok39025)
