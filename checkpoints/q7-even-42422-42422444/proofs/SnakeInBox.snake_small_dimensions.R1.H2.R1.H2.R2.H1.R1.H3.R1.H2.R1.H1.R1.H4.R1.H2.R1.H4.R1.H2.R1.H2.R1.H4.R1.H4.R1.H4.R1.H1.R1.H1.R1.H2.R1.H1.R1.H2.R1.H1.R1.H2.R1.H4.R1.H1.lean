import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s34538 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260743) (lf 7010555475006696325162) (lf 57349)) (node (lf 12013854883) (lf 981894675969933336) (lf 12013854883) (lf 12013854883)) (node (lf 128107132035209) (lf 8043735273822407524396) (lf 128107132035209) (lf 128107132035209)) (node (lf 107598678076773038304034852) (lf 7305658325498614562824) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 221195) (lf 3449251) (lf 8781650092559614853200) (lf 221195)) (node (lf 1433647) (lf 918820090991263772) (lf 1433647) (lf 1433647)) (node (lf 14027448523) (lf 954865381221597242) (lf 14027448523) (lf 14027448523)) (node (lf 16040878251) (lf 8781370831999322030092) (lf 16040878251) (lf 16040878251))) (node (node (lf 14026940557) (lf 15033491552) (lf 14026940557) (lf 14026940557)) (node (lf 104466155454634) (lf 11543167020) (lf 104466155454634) (lf 104466155454634)) (node (lf 122609976533143) (lf 8486466154184659615816) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147447) (lf 828753600967917590) (lf 8121147447) (lf 8121147447))) (node (node (lf 10478164998020038606860) (lf 117656804786262) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 125908377215173) (lf 119860995244116) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101305045) (lf 1026940569324912730) (lf 15101305045) (lf 15101305045)) (node (lf 3162391) (lf 8560036935707285307424) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597573) (lf 3424597) (lf 8560289146082511536176) (lf 1597573)) (node (lf 15369281669) (lf 116555749425176) (lf 15369281669) (lf 15369281669)) (node (lf 8043708269824413548682) (lf 963872580610506806) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 56631493189671) (lf 7231979435594699227144) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 95118293049477) (lf 3473791) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226791) (lf 837755300114546716) (lf 12819226791) (lf 12819226791)) (node (lf 62128917192781) (lf 8043735281518988918842) (lf 62128917192781) (lf 62128917192781)) (node (lf 1941709) (lf 8781415867995595816972) (lf 1941709) (lf 1941709))) (node (node (lf 12013756563) (lf 94562295316491) (lf 12013756563) (lf 12013756563)) (node (lf 34638576148527) (lf 13690830902) (lf 34638576148527) (lf 34638576148527)) (node (lf 5839069209) (lf 8486457149184428113996) (lf 5839069209) (lf 5839069209)) (node (lf 141303956185273) (lf 999900282413105174) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 4228128799) (lf 954848888546885656) (lf 4228128799) (lf 4228128799)) (node (lf 98530627489893313900199942) (lf 136354072559706) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123710025195727) (lf 101166210785318) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211553) (lf 1044936279357980704) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1122437) (lf 3490145) (lf 1044943977549987910) (lf 1122437)) (node (lf 102815948431523) (lf 125351842578456) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724082885) (lf 918844280247222326) (lf 114912724082885) (lf 114912724082885)) (node (lf 9076870068535266394310) (lf 8781541966586139164680) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 647199) (lf 117656804573208) (lf 647199) (lf 647199)) (node (lf 97318457409680) (lf 8412616103305648078876) (lf 97318457409680) (lf 97318457409680)) (node (lf 1008921229322190992) (lf 109958679560256) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 62129856946225) (lf 7453376395475658784780) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 86871553228934) (lf 102258876825607) (lf 86871553228934) (lf 86871553228934)) (node (lf 1441187618913386528) (lf 125356808634426) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1794139) (lf 1026932872743518284) (lf 1794139) (lf 1794139)) (node (lf 210014640652382) (lf 8781541974282720559126) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14966579351) (lf 15033171992) (lf 14966579351) (lf 14966579351)) (node (lf 8486466157489704943750) (lf 1008900880973873196) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 53332689952801) (lf 6493929528659879837704) (lf 53332689952801) (lf 53332689952801)) (node (lf 3457325) (lf 8560289137286418513952) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1368199) (lf 3285391) (lf 8781541996272953114686) (lf 1368199)) (node (lf 90673421238057828838834188) (lf 136349911810076) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8117504253868195217548) (lf 1008923970718318646) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 66528037642313) (lf 6493947545257412608012) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1695919) (lf 442379) (lf 1695919) (lf 1695919)) (node (lf 34638307581975) (lf 9150539909450900865052) (lf 34638307581975) (lf 34638307581975)) (node (lf 8043744303020015894674) (lf 1026943867054456896) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 679987) (lf 8191048005539336503318) (lf 679987) (lf 679987))) (node (node (lf 120407060603027) (lf 963880280480464968) (lf 120407060603027) (lf 120407060603027)) (node (lf 46734412161093) (lf 117661166649416) (lf 46734412161093) (lf 46734412161093)) (node (lf 999919527894007962) (lf 1117009263874408532) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227913) (lf 882806692369694746) (lf 3227913) (lf 3227913))) (node (node (lf 88521290514576) (lf 125351036895256) (lf 88521290514576) (lf 88521290514576)) (node (lf 4899512329) (lf 7527172396562072010796) (lf 4899512329) (lf 4899512329)) (node (lf 1859683) (lf 7010483398720960593928) (lf 1859683) (lf 1859683)) (node (lf 3522875) (lf 891813892429758502) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548869) (lf 3162443) (lf 855785096081817648) (lf 548869)) (node (lf 8338730055520019054755) (lf 109958679560216) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1044949476249747592) (lf 8412697176895033917484) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 130307766132901) (lf 7231916385199915925512) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1269899) (lf 3219847) (lf 1269899) (lf 1269899)) (node (lf 7449485359) (lf 1026906483658768412) (lf 7449485359) (lf 7449485359)) (node (lf 13893198023) (lf 1026922976333267002) (lf 13893198023) (lf 13893198023)) (node (lf 130857723248810) (lf 828753600296828940) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 11879587985) (lf 15301959780) (lf 11879587985) (lf 11879587985)) (node (lf 855786745484361882) (lf 112161729380396) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1108007568553951382) (lf 981894677446475848) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986798679) (lf 8560036930209727168534) (lf 7986798679) (lf 7986798679))) (node (node (lf 121506840682651) (lf 1008926172627337306) (lf 121506840682651) (lf 121506840682651)) (node (lf 117111747289221) (lf 14227996756) (lf 117111747289221) (lf 117111747289221)) (node (lf 14832803997) (lf 9150621013826612281444) (lf 14832803997) (lf 14832803997)) (node (lf 3293463) (lf 7231916398394055458848) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597579) (lf 3277145) (lf 936853188446388286) (lf 1597579)) (node (lf 10847144907794593103878) (lf 1026938369496236056) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 42336231399437) (lf 1035930175722176566) (lf 42336231399437) (lf 42336231399437)) (node (lf 108203214782563847118569510) (lf 8560145008904202862600) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 6346382602072256233604) (lf 85770966892568) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1450033) (lf 954848888547180572) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461298487312) (lf 9150548933142830039098) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 15906480301) (lf 8560081960708442816524) (lf 15906480301) (lf 15906480301))) (node (node (lf 1745043) (lf 981879282806915083) (lf 1745043) (lf 1745043)) (node (lf 12819316910) (lf 15033172022) (lf 12819316910) (lf 12819316910)) (node (lf 6510256153) (lf 963882477960216652) (lf 6510256153) (lf 6510256153)) (node (lf 136905708339384) (lf 7453340372176197894166) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 6375596059) (lf 1035913683047514136) (lf 6375596059) (lf 6375596059)) (node (lf 118210990497987) (lf 136354475212896) (lf 118210990497987) (lf 118210990497987)) (node (lf 122610245099679) (lf 122058139672670) (lf 122610245099679) (lf 122610245099679)) (node (lf 3195173) (lf 8560145022098342395936) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074117765) (lf 3424613) (lf 999913478834339920) (lf 11074117765)) (node (lf 12550791339) (lf 10469425180) (lf 12550791339) (lf 12550791339)) (node (lf 121509793849541) (lf 1026930672914726966) (lf 121509793849541) (lf 121509793849541)) (node (lf 9076870068535266164902) (lf 6051207673089068548108) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1187975) (lf 126452897726488) (lf 1187975) (lf 1187975)) (node (lf 3959873587) (lf 7822338307344378200092) (lf 3959873587) (lf 3959873587)) (node (lf 5839167571) (lf 1008918473160097856) (lf 5839167571) (lf 5839167571)) (node (lf 62129722695729) (lf 7674755338759085572108) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 18143619768329) (lf 981886979388424203) (lf 18143619768329) (lf 18143619768329)) (node (lf 5033746499) (lf 13422362688) (lf 5033746499) (lf 5033746499)) (node (lf 12765570287955624935450) (lf 1117004865827897420) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 17249009888) (lf 7010483408616565243930) (lf 17249009888) (lf 17249009888))) (node (node (lf 35736342749213) (lf 16643981336) (lf 35736342749213) (lf 35736342749213)) (node (lf 57729259987013) (lf 7822257251347178405932) (lf 57729259987013) (lf 57729259987013)) (node (lf 12986944728738600452128) (lf 7674521149379438624776) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3244337) (lf 7010528450110397169700) (lf 3244337) (lf 3244337)))) (node (node (node (lf 79791760533807327459983364) (lf 3408241) (lf 8781650082664010203198) (lf 79791760533807327459983364)) (node (lf 130304007577771) (lf 7379472334386467536924) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854109071898083468) (lf 1008926169741606966) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136904835915977) (lf 7453178237092054122508) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 2214731789) (lf 1105984) (lf 2214731789) (lf 2214731789)) (node (lf 11437512784544503480342) (lf 8265123215508996046876) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14295916741) (lf 125351842578496) (lf 14295916741) (lf 14295916741)) (node (lf 2023603) (lf 828750302432985110) (lf 2023603) (lf 2023603))) (node (node (lf 6862900449933387776138) (lf 981896878281670732) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 97926681115943860034904130) (lf 126457259802696) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 6241869901) (lf 9150566962934502342742) (lf 6241869901) (lf 6241869901)) (node (lf 3178765) (lf 7453340374375221149722) (lf 3178765) (lf 3178765))) (node (node (lf 123156108132496) (lf 102262098051096) (lf 123156108132496) (lf 123156108132496)) (node (lf 57729796874249) (lf 8265042159511796252716) (lf 57729796874249) (lf 57729796874249)) (node (lf 15369789635) (lf 7674566185375712411656) (lf 15369789635) (lf 15369789635)) (node (lf 3440961) (lf 1044936279760633894) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 286739) (lf 3457357) (lf 7453340386469849055280) (lf 286739)) (node (lf 1315106069256880132) (lf 981896874993221656) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12175202411205714526218) (lf 1008900882047959084) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1062977070778040484) (lf 8560081958509419560968) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 42334217805837) (lf 3441021) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468967) (lf 7379535384781250838556) (lf 7449468967) (lf 7449468967)) (node (lf 16040714439) (lf 7822338323837052616762) (lf 16040714439) (lf 16040714439)) (node (lf 1941613) (lf 8560036924712169029644) (lf 1941613) (lf 1941613))) (node (node (lf 1812127763) (lf 1106032) (lf 1812127763) (lf 1812127763)) (node (lf 4362575917) (lf 123156845821996) (lf 4362575917) (lf 4362575917)) (node (lf 6510272597) (lf 9150611991234194735176) (lf 6510272597) (lf 6510272597)) (node (lf 16712130775) (lf 7305703369191469744150) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805813389) (lf 1117018060974129252) (lf 10805813389) (lf 10805813389)) (node (lf 7822338331541218279556) (lf 125358687682646) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6510338139) (lf 792710508083281932) (lf 6510338139) (lf 6510338139)) (node (lf 3244315) (lf 8560081971703559094304) (lf 3244315) (lf 3244315)))) (node (node (node (lf 7158066364012550996100) (lf 3440987) (lf 891820490707484740) (lf 7158066364012550996100)) (node (lf 126455045701766) (lf 1008926169741606936) (lf 126455045701766) (lf 126455045701766)) (node (lf 59928820162573) (lf 112155286831158) (lf 59928820162573) (lf 59928820162573)) (node (lf 135805726957799) (lf 7674728314962298044424) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 7527046286980775231620) (lf 94567060045848) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 62126769446929) (lf 1026906483658850332) (lf 62126769446929) (lf 62126769446929)) (node (lf 123709085573325) (lf 1026922977138868282) (lf 123709085573325) (lf 123709085573325)) (node (lf 7584211023) (lf 936849886958714892) (lf 7584211023) (lf 7584211023))) (node (node (lf 116558702723204) (lf 102258474139659) (lf 116558702723204) (lf 116558702723204)) (node (lf 105015844126878) (lf 16643981366) (lf 105015844126878) (lf 105015844126878)) (node (lf 8120967241) (lf 8486484170782192386124) (lf 8120967241) (lf 8120967241)) (node (lf 892989) (lf 8781505945485701529622) (lf 892989) (lf 892989))) (node (node (lf 10805829787) (lf 442392) (lf 10805829787) (lf 10805829787)) (node (lf 127008023060679) (lf 15435956326) (lf 127008023060679) (lf 127008023060679)) (node (lf 1008928926708908190) (lf 6051162634893771505672) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227943) (lf 8560172043696106668064) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221798021) (lf 3408231) (lf 1071984267011932264) (lf 13221798021)) (node (lf 26941055131685) (lf 112160655638556) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301381) (lf 954875276826345526) (lf 121510062301381) (lf 121510062301381)) (node (lf 66527500755045) (lf 7231799293808627335180) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1302667) (lf 136348770959384) (lf 1302667) (lf 1302667)) (node (lf 12550824099) (lf 8412634117704157593628) (lf 12550824099) (lf 12550824099)) (node (lf 14698586323) (lf 981901273039798336) (lf 14698586323) (lf 14698586323)) (node (lf 13577312605488510795824) (lf 8191291194421656813580) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1269787) (lf 117656804573248) (lf 1269787) (lf 1269787)) (node (lf 15235326147) (lf 14630469696) (lf 15235326147) (lf 15235326147)) (node (lf 122610245066955) (lf 9150548947436481200212) (lf 122610245066955) (lf 122610245066955)) (node (lf 3318163) (lf 828753601236353050) (lf 3318163) (lf 3318163))) (node (node (lf 53330676293661) (lf 1008900880973791256) (lf 53330676293661) (lf 53330676293661)) (node (lf 44535120453641) (lf 900814488306450476) (lf 44535120453641) (lf 44535120453641)) (node (lf 141302345490593) (lf 5903651732698609958920) (lf 141302345490593) (lf 141302345490593)) (node (lf 3359031) (lf 855785095276511268) (lf 3359031) (lf 3359031)))) (node (node (node (lf 79174032212100) (lf 3539313) (lf 8560181070686570725444) (lf 79174032212100)) (node (lf 97318390243469) (lf 8264916049926136627228) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376005711) (lf 1035951066443415606) (lf 6376005711) (lf 6376005711)) (node (lf 128108541542600) (lf 8781343810401557757964) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 3288473609) (lf 13422911560) (lf 3288473609) (lf 3288473609)) (node (lf 11584834534455804051498) (lf 8412724189696705167388) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6376054855) (lf 7896161336625625464904) (lf 6376054855) (lf 6376054855)) (node (lf 135255098540210) (lf 7674566193072293806102) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 8043618172539877081226) (lf 112157702848519) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 117111478853827) (lf 117661435084876) (lf 117111478853827) (lf 117111478853827)) (node (lf 6510321693) (lf 9150593984532266614870) (lf 6510321693) (lf 6510321693)) (node (lf 3293453) (lf 7674755346455666966554) (lf 3293453) (lf 3293453))) (node (node (lf 2885984291) (lf 123151745286168) (lf 2885984291) (lf 2885984291)) (node (lf 128106595147973) (lf 7822338316140471222316) (lf 128106595147973) (lf 128106595147973)) (node (lf 15504007331) (lf 6272631650169745866760) (lf 15504007331) (lf 15504007331)) (node (lf 3547567) (lf 8560145025396877279270) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3244369) (lf 7674737344151785357360) (lf 1106053)) (node (lf 15369281699) (lf 963886874261880856) (lf 15369281699) (lf 15369281699)) (node (lf 13758980291) (lf 102258876825654) (lf 13758980291) (lf 13758980291)) (node (lf 1892455) (lf 909828288926007304) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017453136398098442) (lf 3359103) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040468655) (lf 8043618171436002656284) (lf 16040468655) (lf 16040468655)) (node (lf 62127843434569) (lf 8412634134196832010298) (lf 62127843434569) (lf 62127843434569)) (node (lf 7315693645) (lf 7305676342096147333132) (lf 7315693645) (lf 7315693645))) (node (node (lf 1728659) (lf 16643981323) (lf 1728659) (lf 1728659)) (node (lf 35738356244535) (lf 136350985551916) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510272585) (lf 7896161338824648720460) (lf 6510272585) (lf 6510272585)) (node (lf 1693419988264583272) (lf 855785094336987158) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 990879889489084556) (lf 837755296490422296) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8412670172896167501956) (lf 123159932829786) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 6376054863) (lf 101165808132128) (lf 6376054863) (lf 6376054863)) (node (lf 3391773) (lf 891813892027105312) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483134469) (lf 3277151) (lf 1044942878038360132) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 1026943867054456856) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100344827885064449117683724) (lf 123151745286198) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 128108608413863) (lf 7453376393276635529224) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 253963) (lf 4295163915) (lf 253963) (lf 253963)) (node (lf 11216124835161333678096) (lf 7527172387765978988572) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 123709085524113) (lf 981894675969933376) (lf 123709085524113) (lf 123709085524113)) (node (lf 16040911055) (lf 7674701295563557027852) (lf 16040911055) (lf 16040911055))) (node (node (lf 84022336846697872777953286) (lf 117656804573238) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1441187619047702576) (lf 116560715481146) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 12691900407449786155080) (lf 8486511192379956658252) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 2105565) (lf 7453376400973216923670) (lf 2105565) (lf 2105565))) (node (node (lf 10671579287) (lf 13690830872) (lf 10671579287) (lf 10671579287)) (node (lf 7896134315035445444742) (lf 94562295398444) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6510338141) (lf 7305541231908302716936) (lf 6510338141) (lf 6510338141)) (node (lf 3162411) (lf 8560181050895361425440) (lf 3162411) (lf 3162411)))) (node (node (node (lf 319495) (lf 3228009) (lf 8560172060188781084734) (lf 319495)) (node (lf 26941055082509) (lf 123155772080156) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323533) (lf 112157702848566) (lf 130306155323533) (lf 130306155323533)) (node (lf 66527500755017) (lf 8781325796003048243212) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1433735) (lf 11543830572) (lf 1433735) (lf 1433735)) (node (lf 1466533) (lf 8043735265026314502172) (lf 1466533) (lf 1466533)) (node (lf 14430134467) (lf 1008926169741606976) (lf 14430134467) (lf 14430134467)) (node (lf 974947) (lf 8781695091172493295628) (lf 974947) (lf 974947))) (node (node (lf 85232590831888008332066826) (lf 123151745286155) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161633475) (lf 917568) (lf 14161633475) (lf 14161633475)) (node (lf 999920078253867210) (lf 1008922872280514644) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3547567) (lf 7010555466210603302938) (lf 3547567) (lf 3547567))) (node (node (lf 87046201075363972919820304) (lf 4295409688) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5436416069) (lf 1026915279751872556) (lf 5436416069) (lf 5436416069)) (node (lf 1013431976714698912) (lf 6051252706886319079432) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3359035) (lf 828755801064947750) (lf 3359035) (lf 3359035)))) (node (node (node (lf 109960827576454) (lf 3252619) (lf 8781587036667273412678) (lf 109960827576454)) (node (lf 1062946280693907620) (lf 9150359765465805717532) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7449731147) (lf 125351842578486) (lf 7449731147) (lf 7449731147)) (node (lf 16040960203) (lf 7010483400919983849484) (lf 16040960203) (lf 16040960203))) (node (node (lf 5436219409) (lf 14362435670) (lf 5436219409) (lf 5436219409)) (node (lf 105015911276715) (lf 8486529180390187106332) (lf 105015911276715) (lf 105015911276715)) (node (lf 122609976631495) (lf 954873079682203720) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023543) (lf 6493992586751244533782) (lf 2023543) (lf 2023543))) (node (node (lf 33537051025421) (lf 1117009264881107028) (lf 33537051025421) (lf 33537051025421)) (node (lf 125908377182403) (lf 126457528238156) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101305051) (lf 8486511200076538052698) (lf 15101305051) (lf 15101305051)) (node (lf 3244303) (lf 8781650062872800903194) (lf 3244303) (lf 3244303))) (node (node (lf 11476967587) (lf 136347495432216) (lf 11476967587) (lf 11476967587)) (node (lf 128106595147913) (lf 8412634126500250615852) (lf 128106595147913) (lf 128106595147913)) (node (lf 57731139018789) (lf 8560027915313891016712) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342661) (lf 7674737338654227218470) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 90117) (lf 3293511) (lf 8560081977201117233194) (lf 90117)) (node (lf 15235080355) (lf 1008916274136809496) (lf 15235080355) (lf 15235080355)) (node (lf 1044949476249747652) (lf 8265096202707324796972) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 128108474425541) (lf 7674593206973476683784) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 352267) (lf 3473785) (lf 352267) (lf 352267)) (node (lf 3288719403) (lf 954848888547098652) (lf 3288719403) (lf 3288719403)) (node (lf 14027448519) (lf 963872580610555962) (lf 14027448519) (lf 14027448519)) (node (lf 16040681643) (lf 7010501415318493364236) (lf 16040681643) (lf 16040681643))) (node (node (lf 10805715081) (lf 15033171979) (lf 10805715081) (lf 10805715081)) (node (lf 104466155454618) (lf 102266124582956) (lf 104466155454618) (lf 104466155454618)) (node (lf 135804653068439) (lf 9150548940839411433544) (lf 135804653068439) (lf 135804653068439)) (node (lf 974951) (lf 7010510428015306260502) (lf 974951) (lf 974951))) (node (node (lf 10478164998020239958028) (lf 117655261069323) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 117111478853765) (lf 123159530176596) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101305037) (lf 1026943867859796064) (lf 15101305037) (lf 15101305037)) (node (lf 3211543) (lf 7010528447911373914144) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1204359) (lf 3490133) (lf 882809992917844030) (lf 1204359)) (node (lf 1026915284114751620) (lf 1117009263874179096) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1679437) (lf 981886979388424246) (lf 1679437) (lf 1679437)) (node (lf 61029808136231) (lf 7305766411889671651336) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112710479093893) (lf 3506559) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040452263) (lf 9150422815860589019164) (lf 16040452263) (lf 16040452263)) (node (lf 62128917192777) (lf 954865383100809274) (lf 62128917192777) (lf 62128917192777)) (node (lf 1941677) (lf 7010555458514021908492) (lf 1941677) (lf 1941677))) (node (node (lf 14161240211) (lf 918828887084204043) (lf 14161240211) (lf 14161240211)) (node (lf 4228341815) (lf 14227767350) (lf 4228341815) (lf 4228341815)) (node (lf 8120885273) (lf 954875278705459276) (lf 8120885273) (lf 8120885273)) (node (lf 140754200477928) (lf 1044936278686892054) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 6375612447) (lf 963856087935844376) (lf 6375612447) (lf 6375612447)) (node (lf 98531217785703672605851654) (lf 125359358771296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123710025195679) (lf 101166881873968) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244321) (lf 1071957877122252832) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 1071965575314260038) (lf 11074084997)) (node (lf 11611234467) (lf 126451354222616) (lf 11611234467) (lf 11611234467)) (node (lf 121510062301387) (lf 954873077803057206) (lf 121510062301387) (lf 121510062301387)) (node (lf 9076870068535266394278) (lf 7674755336560062316552) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 647215) (lf 123154362794008) (lf 647215) (lf 647215)) (node (lf 11879694480) (lf 8486403079600620503068) (lf 11879694480) (lf 11879694480)) (node (lf 1008921229322158224) (lf 1117002666804314176) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 62129856913489) (lf 8191246158425383026700) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 963857191810515078) (lf 102258876825611) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1597507) (lf 126456320278586) (lf 1597507) (lf 1597507)) (node (lf 52232909840411) (lf 9150611993433217990732) (lf 52232909840411) (lf 52232909840411)) (node (lf 210014640652350) (lf 7674755344256643710998) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 14966841503) (lf 15301640216) (lf 14966841503) (lf 14966841503)) (node (lf 1646665) (lf 1035922479140749356) (lf 1646665) (lf 1646665)) (node (lf 6510321697) (lf 828744803935240200) (lf 6510321697) (lf 6510321697)) (node (lf 3506477) (lf 8781650066171335786528) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1630343) (lf 3309935) (lf 8560199081786545356862) (lf 1630343)) (node (lf 90673421238059478307602444) (lf 774704901438930972) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707800064226900869260) (lf 1026938369496236086) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13282160193960349040712) (lf 7010456379322219577356) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7600842271574581133446) (lf 1138742) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437260579116744491030) (lf 8043744272225569259548) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1744981) (lf 1035951066443415616) (lf 1744981) (lf 1744981)) (node (lf 13651122103079349665842) (lf 6051252714582900473878) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 120409073885339) (lf 1008916276754251848) (lf 120409073885339) (lf 120409073885339)) (node (lf 55530505183301) (lf 119860189937736) (lf 55530505183301) (lf 55530505183301)) (node (lf 1810525) (lf 8412697199984778100822) (lf 1810525) (lf 1810525)) (node (lf 3260681) (lf 936849887898239002) (lf 3260681) (lf 3260681))) (node (node (lf 1008894837821505680) (lf 7516635160) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 57729259970569) (lf 7822320301741961707564) (lf 57729259970569) (lf 57729259970569)) (node (lf 6913040483) (lf 7231844327605877866504) (lf 6913040483) (lf 6913040483)) (node (lf 3350935) (lf 909828290939273254) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3195211) (lf 936849889374634032) (lf 155659)) (node (lf 1351717) (lf 1117002666804314136) (lf 1351717) (lf 1351717)) (node (lf 1044949476249731208) (lf 8486484153190006341676) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 128108474179749) (lf 7305703361494888349704) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1400971) (lf 3375485) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 85769423601692) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 1035930175722225722) (lf 14966972619) (lf 14966972619)) (node (lf 130857723052202) (lf 7305658327697637818380) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 14027071633) (lf 15436144742) (lf 14027071633) (lf 14027071633)) (node (lf 4362575931) (lf 116559775957036) (lf 4362575931) (lf 4362575931)) (node (lf 1108003719927611542) (lf 9150593976835685220424) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7986798647) (lf 6494019608349008805910) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537361549) (lf 119854284357643) (lf 10537361549) (lf 10537361549)) (node (lf 125907840311429) (lf 136353669906516) (lf 125907840311429) (lf 125907840311429)) (node (lf 14832738461) (lf 1117018059967430756) (lf 14832738461) (lf 14832738461)) (node (lf 3326231) (lf 7305703374689027883040) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335443) (lf 3342681) (lf 999903583229689918) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 1035945568885194776) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 51132727140421) (lf 102262098051126) (lf 51132727140421) (lf 51132727140421)) (node (lf 131407277777123) (lf 8781505937789120135176) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 7526974222789667537028) (lf 1105944) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 35737416622125) (lf 963856087936139292) (lf 35737416622125) (lf 35737416622125)) (node (lf 101553901350691461298454544) (lf 8265123232001670463546) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1957999) (lf 855785093665898508) (lf 1957999) (lf 1957999))) (node (node (lf 1286277) (lf 1008900880973791243) (lf 1286277) (lf 1286277)) (node (lf 12819316894) (lf 15301640246) (lf 12819316894) (lf 12819316894)) (node (lf 8120868937) (lf 9150548943038434689100) (lf 8120868937) (lf 8120868937)) (node (lf 140754200363192) (lf 7674701301061115166742) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 4228112407) (lf 85769423388696) (lf 4228112407) (lf 4228112407)) (node (lf 127007083520195) (lf 126459138850916) (lf 127007083520195) (lf 127007083520195)) (node (lf 1008928926708973774) (lf 5534653800828964536328) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3227941) (lf 8781505950983259668512) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221601413) (lf 3457381) (lf 1044949475108126800) (lf 13221601413)) (node (lf 12550758563) (lf 102265050841116) (lf 12550758563) (lf 12550758563)) (node (lf 130305886871749) (lf 1035937872303685686) (lf 130305886871749) (lf 130305886871749)) (node (lf 9076870067985174806694) (lf 6272568601973985820684) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1302673) (lf 9060614168) (lf 1302673) (lf 1302673)) (node (lf 1532083) (lf 7896125283639350624284) (lf 1532083) (lf 1532083)) (node (lf 6107603027) (lf 112157702848576) (lf 6107603027) (lf 6107603027)) (node (lf 62129454063665) (lf 8191264172823892541452) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214797335) (lf 102262098051083) (lf 2214797335) (lf 2214797335)) (node (lf 13356277955) (lf 13690830912) (lf 13356277955) (lf 13356277955)) (node (lf 12765561280206010400794) (lf 8265105231896812109908) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3162371) (lf 7305631313796454940698) (lf 3162371) (lf 3162371))) (node (node (lf 35736342732825) (lf 94562295316504) (lf 35736342732825) (lf 35736342732825)) (node (lf 40136939708425) (lf 8043618180232095678508) (lf 40136939708425) (lf 40136939708425)) (node (lf 123710025212113) (lf 8191029983444245594120) (lf 123710025212113) (lf 123710025212113)) (node (lf 3260721) (lf 8560054952304818077732) (lf 3260721) (lf 3260721)))) (node (node (node (lf 9740205138888510980100) (lf 3441009) (lf 8781695118660283990078) (lf 9740205138888510980100)) (node (lf 95119232770189) (lf 7527046286976412385308) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 1026940568519524406) (lf 1695823) (lf 1695823)) (node (lf 136904835899593) (lf 7674539165976971395084) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 3288473613) (lf 524299) (lf 3288473613) (lf 3288473613)) (node (lf 2031801) (lf 8412697168098940895260) (lf 2031801) (lf 2031801)) (node (lf 14832804037) (lf 7822338331533634011208) (lf 14832804037) (lf 14832804037)) (node (lf 1859795) (lf 7010483406417541988374) (lf 1859795) (lf 1859795))) (node (node (lf 8043492070650799079562) (lf 1008918473160097799) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 97926090784102505085681668) (lf 13422690376) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6241869853) (lf 8412724221582542372950) (lf 6241869853) (lf 6241869853)) (node (lf 3195149) (lf 7674701303260138422298) (lf 3195149) (lf 3195149))) (node (node (lf 123156108116112) (lf 109955995140120) (lf 123156108116112) (lf 123156108116112)) (node (lf 7047028745) (lf 8412616112101741101100) (lf 7047028745) (lf 7047028745)) (node (lf 15369789603) (lf 8191075019440519381000) (lf 15369789603) (lf 15369789603)) (node (lf 3473729) (lf 1071957877524906022) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 548883) (lf 3490125) (lf 8191210149419573297200) (lf 548883)) (node (lf 1315106069726666756) (lf 1008918473160097816) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 120410416455883) (lf 1026915280557473836) (lf 120410416455883) (lf 120410416455883)) (node (lf 1044961022799544484) (lf 855785093397463048) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 80999653353768227677749252) (lf 3473789) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702699) (lf 7527109337371195686940) (lf 11879702699) (lf 11879702699)) (node (lf 16040845519) (lf 7896125300132025040954) (lf 16040845519) (lf 16040845519)) (node (lf 7584194661) (lf 8781397853597086302220) (lf 7584194661) (lf 7584194661))) (node (node (lf 1237139) (lf 917515) (lf 1237139) (lf 1237139)) (node (lf 4362575901) (lf 125355869110316) (lf 4362575901) (lf 4362575901)) (node (lf 5839167561) (lf 1035937872975020104) (lf 5839167561) (lf 5839167561)) (node (lf 16577781975) (lf 7674638250666331865110) (lf 16577781975) (lf 16577781975))) (node (node (lf 14832378013) (lf 1117018061242564708) (lf 14832378013) (lf 14832378013)) (node (lf 8412634141899923931268) (lf 126458199326806) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510338135) (lf 1071933684980760588) (lf 6510338135) (lf 6510338135)) (node (lf 3277083) (lf 8781442900588476366880) (lf 3277083) (lf 3277083)))) (node (node (node (lf 872488965) (lf 3490139) (lf 909834889216999492) (lf 872488965)) (node (lf 126455515504774) (lf 1026940568519524376) (lf 126455515504774) (lf 126455515504774)) (node (lf 51132458639373) (lf 116553870213174) (lf 51132458639373) (lf 51132458639373)) (node (lf 131407277777095) (lf 8191237149027105013768) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 139275) (lf 94560952975371) (lf 139275) (lf 139275)) (node (lf 11215908654132681342992) (lf 1035913683047809052) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 123709085573321) (lf 1116994970223247418) (lf 123709085573321) (lf 123709085573321)) (node (lf 7584210991) (lf 1044936278015803404) (lf 7584210991) (lf 7584210991))) (node (node (lf 1237015) (lf 102263909990454) (lf 1237015) (lf 1237015)) (node (lf 35738356260913) (lf 12482773050) (lf 35738356260913) (lf 35738356260913)) (node (lf 6510157849) (lf 981896876469731404) (lf 6510157849) (lf 6510157849)) (node (lf 761917) (lf 7305793441184017317910) (lf 761917) (lf 761917))) (node (node (lf 10805829783) (lf 12482723864) (lf 10805829783) (lf 10805829783)) (node (lf 118211393151171) (lf 136354877866086) (lf 118211393151171) (lf 118211393151171)) (node (lf 1008928926440472734) (lf 6272523563778688778248) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3260711) (lf 7453376406470775062560) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1105927) (lf 3424615) (lf 7305793463174249873470) (lf 1105927)) (node (lf 26941055131661) (lf 116558702215196) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323589) (lf 981896874993221686) (lf 130306155323589) (lf 130306155323589)) (node (lf 57731273498697) (lf 7453160222693544607756) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1433739) (lf 10469212171) (lf 1433739) (lf 1433739)) (node (lf 12550824083) (lf 8486421093999130017820) (lf 12550824083) (lf 12550824083)) (node (lf 14295916739) (lf 1008922871206674496) (lf 14295916739) (lf 14295916739)) (node (lf 13577312604388730732592) (lf 8781587004781436207116) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 32437539397651) (lf 117653516058635) (lf 32437539397651) (lf 32437539397651)) (node (lf 13624729795) (lf 15033172032) (lf 13624729795) (lf 13624729795)) (node (lf 122610245066907) (lf 981901274516242516) (lf 122610245066907) (lf 122610245066907)) (node (lf 3350935) (lf 7010528444612839030810) (lf 3350935) (lf 3350935))) (node (node (lf 53330676293657) (lf 1026915279751708696) (lf 53330676293657) (lf 53330676293657)) (node (lf 7047028807) (lf 918828887084367916) (lf 7047028807) (lf 7047028807)) (node (lf 123709890896033) (lf 828747002958528520) (lf 123709890896033) (lf 123709890896033)) (node (lf 3408183) (lf 7231979450987862016036) (lf 3408183) (lf 3408183)))) (node (node (node (lf 900799099506311300) (lf 3359091) (lf 8560226106682844512324) (lf 900799099506311300)) (node (lf 130304007577741) (lf 8412490002516081475612) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449747535) (lf 123152819290166) (lf 7449747535) (lf 7449747535)) (node (lf 136355080093896) (lf 6272613637970259607564) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 5435957257) (lf 14228185172) (lf 5435957257) (lf 5435957257)) (node (lf 11584834534455804051482) (lf 8486511165991677591580) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6376054807) (lf 8043735289215570313288) (lf 6376054807) (lf 6376054807)) (node (lf 991349) (lf 8560009908611962896406) (lf 991349) (lf 991349))) (node (node (lf 1286173) (lf 1117004865827602439) (lf 1286173) (lf 1286173)) (node (lf 125907571876035) (lf 119860458373196) (lf 125907571876035) (lf 125907571876035)) (node (lf 6241820749) (lf 1026938370301657174) (lf 6241820749) (lf 6241820749)) (node (lf 3326221) (lf 8191291202118238208026) (lf 3326221) (lf 3326221))) (node (node (lf 2886000675) (lf 125351036977176) (lf 2886000675) (lf 2886000675)) (node (lf 110514274869385) (lf 7896125292435443646508) (lf 110514274869385) (lf 110514274869385)) (node (lf 1859779) (lf 6493992579054663139336) (lf 1859779) (lf 1859779)) (node (lf 3178821) (lf 8781505954281794551846) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138821) (lf 3260753) (lf 8191246178216592326704) (lf 1138821)) (node (lf 11611185285) (lf 1008922871206674456) (lf 11611185285) (lf 11611185285)) (node (lf 14698520779) (lf 900822184887795766) (lf 14698520779) (lf 14698520779)) (node (lf 61029942616135) (lf 936849886690279432) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 95118293082253) (lf 3383707) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745452199) (lf 8264979100320919928860) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192783) (lf 918836586081779770) (lf 62128917192783) (lf 62128917192783)) (node (lf 7315693613) (lf 7453250294686092181516) (lf 7315693613) (lf 7315693613))) (node (node (lf 10403111059) (lf 16644137080) (lf 10403111059) (lf 10403111059)) (node (lf 4362592315) (lf 12482723894) (lf 4362592315) (lf 4362592315)) (node (lf 8120967255) (lf 8043735291414593568844) (lf 8120967255) (lf 8120967255)) (node (lf 141303956300009) (lf 882806692101259286) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1302559) (lf 85766202163224) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 125358956118106) (lf 1630279) (lf 1630279)) (node (lf 6376054815) (lf 936836691275677728) (lf 6376054815) (lf 6376054815)) (node (lf 3473693) (lf 909828290536620064) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 1071964475802632260) (lf 4630618117)) (node (lf 10994466657705893576714) (lf 1035951066443415576) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 100344827939109294114947084) (lf 125351036977206) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131407143526599) (lf 7674737322161552801800) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 385035) (lf 109960223064088) (lf 385035) (lf 385035)) (node (lf 97318457409680) (lf 7822320292945868685340) (lf 97318457409680) (lf 97318457409680)) (node (lf 1008921229322191048) (lf 1008916274136809536) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16040911023) (lf 8191210129628363997196) (lf 16040911023) (lf 16040911023))) (node (node (lf 84023517438318590189256710) (lf 123151745204235) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1441187619047702560) (lf 117660227125306) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 12691792315561036808216) (lf 1008918474234003532) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 1941725) (lf 7674737329858134196246) (lf 1941725) (lf 1941725))) (node (node (lf 12819095707) (lf 14227767320) (lf 12819095707) (lf 12819095707)) (node (lf 8486430125394151096454) (lf 900814488306368556) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 53332690051105) (lf 7453115184498247565320) (lf 53332690051105) (lf 53332690051105)) (node (lf 3195179) (lf 8191291205416773091360) (lf 3195179) (lf 3195179)))) (node (node (node (lf 581639) (lf 3342697) (lf 7674737351848366751806) (lf 581639)) (node (lf 33538393350157) (lf 125354795368476) (lf 33538393350157) (lf 33538393350157)) (node (lf 121509793800333) (lf 1117004865827602486) (lf 121509793800333) (lf 121509793800333)) (node (lf 66528037642341) (lf 5903651734897633214476) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1695879) (lf 11543085067) (lf 1695879) (lf 1695879)) (node (lf 1515685) (lf 8265096193911231774748) (lf 1515685) (lf 1515685)) (node (lf 14430134419) (lf 1026940568519524416) (lf 14430134419) (lf 14430134419)) (node (lf 974899) (lf 5903651740395191353366) (lf 974899) (lf 974899))) (node (node (lf 102815008792731) (lf 9060614208) (lf 102815008792731) (lf 102815008792731)) (node (lf 15235375299) (lf 16643981376) (lf 15235375299) (lf 15235375299)) (node (lf 999920078253867162) (lf 9150593983432754987092) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3383707) (lf 7674638252865355120666) (lf 3383707) (lf 3383707))) (node (node (lf 87046201075363972919787536) (lf 109955995058200) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 57729796874309) (lf 1035922479140831276) (lf 57729796874309) (lf 57729796874309)) (node (lf 1153045214564941984) (lf 6125039683181291503624) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3391803) (lf 828759099599880230) (lf 3391803) (lf 3391803)))) (node (node (node (lf 109960827576452) (lf 3375481) (lf 8781695123058330501190) (lf 109960827576452)) (node (lf 1062946280693907596) (lf 837755296490635292) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6375989319) (lf 136347495825462) (lf 6375989319) (lf 6375989319)) (node (lf 16040960171) (lf 7453205258689818394636) (lf 16040960171) (lf 16040960171))) (node (node (lf 9731940489) (lf 14630469639) (lf 9731940489) (lf 9731940489)) (node (lf 105015911276699) (lf 9150611967044938924060) (lf 105015911276699) (lf 105015911276699)) (node (lf 122609976631447) (lf 9150539933640156676168) (lf 122609976631447) (lf 122609976631447)) (node (lf 991351) (lf 7010501420816051503126) (lf 991351) (lf 991351))) (node (node (lf 33537319477261) (lf 981902372551442443) (lf 33537319477261) (lf 33537319477261)) (node (lf 117111747322053) (lf 13691125836) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832853205) (lf 1008926170815397978) (lf 14832853205) (lf 14832853205)) (node (lf 3260687) (lf 8191093047033168429088) (lf 3260687) (lf 3260687))) (node (node (lf 12013838499) (lf 918844280247222296) (lf 12013838499) (lf 12013838499)) (node (lf 128107132035269) (lf 918828889500385324) (lf 128107132035269) (lf 128107132035269)) (node (lf 59930162274341) (lf 828753600028393480) (lf 59930162274341) (lf 59930162274341)) (node (lf 3162439) (lf 8191246172719034187814) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 1044936280029069354) (lf 155653)) (node (lf 12013887651) (lf 1026930672914726936) (lf 12013887651) (lf 12013887651)) (node (lf 936859236700815496) (lf 8265105209906579554348) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 125909316706469) (lf 6494019600652427411464) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 614411) (lf 3539321) (lf 614411) (lf 614411)) (node (lf 3288719399) (lf 981870486713974812) (lf 3288719399) (lf 3288719399)) (node (lf 14966989007) (lf 981886979388473402) (lf 14966989007) (lf 14966989007)) (node (lf 15235375275) (lf 8560027917512914272268) (lf 15235375275) (lf 15235375275))) (node (node (lf 11879456905) (lf 15301927012) (lf 11879456905) (lf 11879456905)) (node (lf 104466155389082) (lf 11543248940) (lf 104466155389082) (lf 104466155389082)) (node (lf 1108007568553951430) (lf 8265123239698251857992) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 974935) (lf 7305658333195195957270) (lf 974935) (lf 974935))) (node (node (lf 10805813403) (lf 1117010364392734806) (lf 10805813403) (lf 10805813403)) (node (lf 125907571875973) (lf 125358553464916) (lf 125907571875973) (lf 125907571875973)) (node (lf 15101304989) (lf 1117015860944175200) (lf 15101304989) (lf 15101304989)) (node (lf 3227927) (lf 828759099197227040) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597575) (lf 3178841) (lf 891817192172601406) (lf 1597575)) (node (lf 1368103) (lf 981902372551442456) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 1008908577555300406) (lf 44535388921925) (lf 44535388921925)) (node (lf 108203214782563847118798918) (lf 7674701293364533772296) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 112711552835717) (lf 3539327) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040583343) (lf 900805692213428252) (lf 16040583343) (lf 16040583343)) (node (lf 101553310987325458780586000) (lf 8412679170193105797178) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 15906676941) (lf 7453277316283856453644) (lf 15906676941) (lf 15906676941))) (node (node (lf 1286291) (lf 963864887317676076) (lf 1286291) (lf 1286291)) (node (lf 4228309039) (lf 14362001462) (lf 4228309039) (lf 4228309039)) (node (lf 6510256201) (lf 8265105227498765598796) (lf 6510256201) (lf 6510256201)) (node (lf 1153058410315186360) (lf 1071957876451164182) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 2080595991) (lf 1008892084880637976) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821735768226848774) (lf 126458870415456) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123710025162959) (lf 855780694075883568) (lf 123710025162959) (lf 123710025162959)) (node (lf 3277089) (lf 7674701306558673305632) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221568645) (lf 3375461) (lf 936859785516154954) (lf 13221568645)) (node (lf 12550774955) (lf 136347495825432) (lf 12550774955) (lf 12550774955)) (node (lf 130306155323595) (lf 981894675969933366) (lf 130306155323595) (lf 130306155323595)) (node (lf 8781695141208057757862) (lf 8191291192222633558024) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 81605370723245044590002182) (lf 125353386082328) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879678096) (lf 900805694897848348) (lf 11879678096) (lf 11879678096)) (node (lf 1008921229187940496) (lf 954875276826345536) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 62129856913457) (lf 8560181039900245147660) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117657878806662) (lf 918836583665713163) (lf 117657878806662) (lf 117657878806662)) (node (lf 4765294659) (lf 12483166266) (lf 4765294659) (lf 4765294659)) (node (lf 12765570287955625001034) (lf 1035940071998275660) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 210014640521278) (lf 8191291199919214952470) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 8191210140627843104918) (lf 15435874328) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 44535120453701) (lf 94565516623916) (lf 44535120453701) (lf 44535120453701)) (node (lf 53332555735073) (lf 7010438362724686807048) (lf 53332555735073) (lf 53332555735073)) (node (lf 3178801) (lf 8781695102167609573408) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1122313) (lf 3342703) (lf 8191291221909447508030) (lf 1122313)) (node (lf 97318390292645) (lf 6862963500321660567580) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132620) (lf 117655261069366) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136904835916005) (lf 7231817308207136849932) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1187857) (lf 12482723851) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503578662) (lf 8265105201110486532124) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12544308438262509879364) (lf 123152819290176) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2023651) (lf 6125039690877872898070) (lf 2023651) (lf 2023651))) (node (node (lf 120409073901723) (lf 963882476215304203) (lf 120409073901723) (lf 120409073901723)) (node (lf 55531042054213) (lf 123158724870216) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510321755) (lf 8486484176279750525014) (lf 6510321755) (lf 6510321755)) (node (lf 3293449) (lf 999900282681540634) (lf 3293449) (lf 3293449))) (node (node (lf 123156108132508) (lf 102258876825624) (lf 123156108132508) (lf 123156108132508)) (node (lf 7047094345) (lf 7896107278036934131756) (lf 7047094345) (lf 7047094345)) (node (lf 15504023779) (lf 7305631303900850290696) (lf 15504023779) (lf 15504023779)) (node (lf 3375425) (lf 936849888703545382) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 286731) (lf 3375437) (lf 999900284157935664) (lf 286731)) (node (lf 1315075282931302404) (lf 954875276826345496) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1663051) (lf 981879284283686956) (lf 1663051) (lf 1663051)) (node (lf 130307497435301) (lf 7674638242969750470664) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1663115) (lf 3391869) (lf 1663115) (lf 1663115)) (node (lf 4228243499) (lf 1116978477548355612) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 102262098100282) (lf 16040714443) (lf 16040714443)) (node (lf 129757540335786) (lf 7453232280287582666764) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 14027202705) (lf 15435874315) (lf 14027202705) (lf 14027202705)) (node (lf 4094124077) (lf 117659287601196) (lf 4094124077) (lf 4094124077)) (node (lf 1108007568553853078) (lf 8486529204579442917448) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7986667575) (lf 7010555464011580047382) (lf 7986667575) (lf 7986667575))) (node (node (lf 14832345243) (lf 1117012563415990362) (lf 14832345243) (lf 14832345243)) (node (lf 125908377182341) (lf 119861129461846) (lf 125908377182341) (lf 125908377182341)) (node (lf 1826911) (lf 1117019159479058534) (lf 1826911) (lf 1826911)) (node (lf 3162395) (lf 7674638256163890004000) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597587) (lf 3359067) (lf 1044939579503476798) (lf 1597587)) (node (lf 95668720124038) (lf 117655261069336) (lf 95668720124038) (lf 95668720124038)) (node (lf 44535388872717) (lf 1116994970222805046) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108608643271) (lf 7305793433487435923464) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 7527046280383705464964) (lf 196619) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62126769446959) (lf 981870486714056732) (lf 62126769446959) (lf 62126769446959)) (node (lf 101553901350691461164236816) (lf 981886980865081402) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7584211047) (lf 882806691430170636) (lf 7584211047) (lf 7584211047))) (node (node (lf 1745053) (lf 1026915279751708683) (lf 1745053) (lf 1745053)) (node (lf 105015844126878) (lf 15435874358) (lf 105015844126878) (lf 105015844126878)) (node (lf 5704851481) (lf 8265123241897275113548) (lf 5704851481) (lf 5704851481)) (node (lf 958557) (lf 8191210135125922136086) (lf 958557) (lf 958557))) (node (node (lf 6375596055) (lf 1116978477548142616) (lf 6375596055) (lf 6375596055)) (node (lf 118211393167559) (lf 15301738596) (lf 118211393167559) (lf 118211393167559)) (node (lf 8265145767599913156766) (lf 5682227753418909384712) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3162407) (lf 7305793446681575456800) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1351813) (lf 3506533) (lf 1044957171689521246) (lf 1351813)) (node (lf 6862972516324592599178) (lf 10469507100) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 112713566560397) (lf 109958679560246) (lf 112713566560397) (lf 112713566560397)) (node (lf 1908841) (lf 6493929530858903093260) (lf 1908841) (lf 1908841))) (node (node (lf 1433745) (lf 7516389387) (lf 1433745) (lf 1433745)) (node (lf 1466531) (lf 8043699236229295472668) (lf 1466531) (lf 1466531)) (node (lf 6107619411) (lf 1117004865827602496) (lf 6107619411) (lf 6107619411)) (node (lf 13577312605488510992464) (lf 8560199054298754662412) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1677910025) (lf 112155286831115) (lf 1677910025) (lf 1677910025)) (node (lf 13624713411) (lf 14227767360) (lf 13624713411) (lf 13624713411)) (node (lf 122610379350219) (lf 8412679184486756958292) (lf 122610379350219) (lf 122610379350219)) (node (lf 3187075) (lf 7453205266386399789082) (lf 3187075) (lf 3187075))) (node (node (lf 53328528777241) (lf 900814488306286616) (lf 53328528777241) (lf 53328528777241)) (node (lf 5436416071) (lf 8412553061706957799468) (lf 5436416071) (lf 5436416071)) (node (lf 141302345490641) (lf 8559964864919107715080) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309873) (lf 7010555471708161441828) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9740205143286557491204) (lf 3457393) (lf 7674737355146901635140) (lf 9740205143286557491204)) (node (lf 130303739125925) (lf 7822194192156302082076) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436465227) (lf 119854284357686) (lf 5436465227) (lf 5436465227)) (node (lf 1117020816129425608) (lf 8191048000041778364428) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5435957261) (lf 1138752) (lf 5435957261) (lf 5435957261)) (node (lf 1531963) (lf 981870488190664732) (lf 1531963) (lf 1531963)) (node (lf 120960574963908) (lf 8265060189303468556360) (lf 120960574963908) (lf 120960574963908)) (node (lf 1859763) (lf 7231844335302459260950) (lf 1859763) (lf 1859763))) (node (node (lf 8043618172539944263818) (lf 1008918473160097803) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 97926681079912863791333380) (lf 136352864600136) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510321749) (lf 8486511197877514797142) (lf 6510321749) (lf 6510321749)) (node (lf 3244301) (lf 8191210137324945391642) (lf 3244301) (lf 3244301))) (node (node (lf 1335331) (lf 117653516058648) (lf 1335331) (lf 1335331)) (node (lf 99135754491495030974873608) (lf 8486403088396713525292) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1892579) (lf 8560009900915381501960) (lf 1892579) (lf 1892579)) (node (lf 3506497) (lf 7305766428382346068006) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 548899) (lf 3178833) (lf 8560145030894435418160) (lf 548899)) (node (lf 11611185315) (lf 1026932871938015256) (lf 11611185315) (lf 11611185315)) (node (lf 13893214411) (lf 9150611975841031946284) (lf 13893214411) (lf 13893214411)) (node (lf 1062975421309026468) (lf 882806691161735176) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 81000833945388945089052676) (lf 3506557) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702695) (lf 7822257242551085383708) (lf 11879702695) (lf 11879702695)) (node (lf 1712209) (lf 8043699252721969889338) (lf 1712209) (lf 1712209)) (node (lf 7584194637) (lf 828755799320117260) (lf 7584194637) (lf 7584194637))) (node (node (lf 1269907) (lf 1138800) (lf 1269907) (lf 1269907)) (node (lf 4094009373) (lf 126455380754476) (lf 4094009373) (lf 4094009373)) (node (lf 8120885333) (lf 9150620998433449492552) (lf 8120885333) (lf 8120885333)) (node (lf 136356019618006) (lf 8191147084731138834454) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 121506840682637) (lf 10469212184) (lf 121506840682637) (lf 121506840682637)) (node (lf 8412670170696942895236) (lf 14362214486) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6376087639) (lf 792716005641420822) (lf 6376087639) (lf 6376087639)) (node (lf 3326235) (lf 855785095008075808) (lf 3326235) (lf 3326235)))) (node (node (node (lf 2483101701) (lf 3162463) (lf 936856486981271620) (lf 2483101701)) (node (lf 1035923583015338118) (lf 1035947767908483096) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928551661581) (lf 117653516058678) (lf 59928551661581) (lf 59928551661581)) (node (lf 131407277777063) (lf 8560172030501967134728) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 647185) (lf 9060139032) (lf 647185) (lf 647185)) (node (lf 11216124826914795126800) (lf 85769423683612) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 123709085556937) (lf 918844280247222336) (lf 123709085556937) (lf 123709085556937)) (node (lf 7449927727) (lf 7305766414088694906892) (lf 7449927727) (lf 7449927727))) (node (node (lf 47830836387863) (lf 4295409675) (lf 47830836387863) (lf 47830836387863)) (node (lf 35738356162593) (lf 109963645616186) (lf 35738356162593) (lf 35738356162593)) (node (lf 8120967193) (lf 9150566957436944203852) (lf 8120967193) (lf 8120967193)) (node (lf 1711431637323710524) (lf 7453367393773962166294) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 12819112095) (lf 524312) (lf 12819112095) (lf 12819112095)) (node (lf 127008023044291) (lf 16643981424) (lf 127008023044291) (lf 127008023044291)) (node (lf 1004422578034032798) (lf 6493884492663606050824) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3309863) (lf 7674737335355692335136) (lf 3309863) (lf 3309863)))) (node (node (node (lf 73735) (lf 3457383) (lf 7674728344649111994430) (lf 73735)) (node (lf 24741897609229) (lf 117658213859356) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 1008918473160097846) (lf 114912724033677) (lf 114912724033677)) (node (lf 66528037642343) (lf 7674521151578461880332) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1695883) (lf 1116978477548142599) (lf 1695883) (lf 1695883)) (node (lf 12416606373) (lf 918820093407363100) (lf 12416606373) (lf 12416606373)) (node (lf 14295916691) (lf 981902372551442496) (lf 14295916691) (lf 14295916691)) (node (lf 958547) (lf 8560289126291302236172) (lf 958547) (lf 958547))) (node (node (lf 50031738724379) (lf 119852807749643) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161600707) (lf 15301640256) (lf 14161600707) (lf 14161600707)) (node (lf 122610245001371) (lf 9150566961834990714964) (lf 122610245001371) (lf 122610245001371)) (node (lf 3449251) (lf 7674611231267590848538) (lf 3449251) (lf 3449251))) (node (node (lf 87045020344130017658339344) (lf 94565516541976) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 4899528713) (lf 954857684640202796) (lf 4899528713) (lf 4899528713)) (node (lf 141302345375905) (lf 7231817306008113594376) (lf 141302345375905) (lf 141302345375905)) (node (lf 3424567) (lf 8191210142822503530532) (lf 3424567) (lf 3424567)))) (node (node (node (lf 900799099506311300) (lf 3391859) (lf 8191291226307494019142) (lf 900799099506311300)) (node (lf 130303739076749) (lf 8486276978811053899804) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302214727) (lf 1117015860944044086) (lf 5302214727) (lf 5302214727)) (node (lf 136355080077512) (lf 6493974566855176880140) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 3288604689) (lf 14227767307) (lf 3288604689) (lf 3288604689)) (node (lf 11584834534455803985946) (lf 1008892085954936860) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 5839052823) (lf 8265096218100487585864) (lf 5839052823) (lf 5839052823)) (node (lf 958565) (lf 8781370837496880168982) (lf 958565) (lf 958565))) (node (node (lf 18143888236557) (lf 963886877550231636) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111747289283) (lf 123158993305676) (lf 117111747289283) (lf 117111747289283)) (node (lf 6241820701) (lf 1117010363386036310) (lf 6241820701) (lf 6241820701)) (node (lf 3162383) (lf 8560226083593100328986) (lf 3162383) (lf 3162383))) (node (node (lf 3422904355) (lf 126450682822680) (lf 3422904355) (lf 3422904355)) (node (lf 128107132035271) (lf 8043699245025388494892) (lf 128107132035271) (lf 128107132035271)) (node (lf 1859747) (lf 7010501413119470108680) (lf 1859747) (lf 1859747)) (node (lf 3195205) (lf 7305793449980110340134) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204357) (lf 3342673) (lf 8560181059691454447664) (lf 1204357)) (node (lf 15369347237) (lf 1026937269984591896) (lf 15369347237) (lf 15369347237)) (node (lf 14698537163) (lf 918836583665713206) (lf 14698537163) (lf 14698537163)) (node (lf 61029942616103) (lf 999900281473581064) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 112710479126669) (lf 3408255) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819226795) (lf 8412553052910864777244) (lf 12819226795) (lf 12819226795)) (node (lf 53331750395977) (lf 9150503897146556252218) (lf 53331750395977) (lf 53331750395977)) (node (lf 7315497005) (lf 8191120057635816423436) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013723795) (lf 94561624227851) (lf 12013723795) (lf 12013723795)) (node (lf 35738356211759) (lf 524342) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510272537) (lf 8265096220299510841420) (lf 6510272537) (lf 6510272537)) (node (lf 141303956299961) (lf 891813891356016662) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 2214846491) (lf 900805692213133336) (lf 2214846491) (lf 2214846491)) (node (lf 56630151028807) (lf 126458467762266) (lf 56630151028807) (lf 56630151028807)) (node (lf 105784551419033653416149022) (lf 999887086058979360) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3490077) (lf 936849888300892192) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630814725) (lf 3342687) (lf 936857586492899398) (lf 4630814725)) (node (lf 10994520702001000833034) (lf 123152819290136) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 100344827939107644646129676) (lf 7516717110) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 135805726941383) (lf 8191246156226359771144) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 647179) (lf 112159246352408) (lf 647179) (lf 647179)) (node (lf 11879694508) (lf 8043681221830785957916) (lf 11879694508) (lf 11879694508)) (node (lf 8265082710607389065360) (lf 1026930672914726976) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 131407076245678) (lf 8781505939988143390732) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 84023517546408279848181766) (lf 7516635143) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11806208975238779502624) (lf 119859250413626) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 12691900401952093700120) (lf 9150593979034708475980) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 17181802716) (lf 8191246163922941165590) (lf 17181802716) (lf 17181802716))) (node (node (lf 14966579355) (lf 14362001432) (lf 14966579355) (lf 14966579355)) (node (lf 8486466154191170060422) (lf 954857684640120876) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6510338129) (lf 7674476113383164837896) (lf 6510338129) (lf 6510338129)) (node (lf 3309867) (lf 8560226086891635212320) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1122439) (lf 3162479) (lf 8191246185913173721150) (lf 1122439)) (node (lf 90673421238059478307651620) (lf 126454307012636) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130305886822541) (lf 981901273039798326) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129454227529) (lf 6125012663782550487052) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1433759) (lf 11543863340) (lf 1433759) (lf 1433759)) (node (lf 12349489316) (lf 8412670146501176623132) (lf 12349489316) (lf 12349489316)) (node (lf 14698569923) (lf 1035947767908483136) (lf 14698569923) (lf 14698569923)) (node (lf 811091) (lf 828747003898052630) (lf 811091) (lf 811091))) (node (node (lf 120407194837147) (lf 7516717067) (lf 120407194837147) (lf 120407194837147)) (node (lf 8338874188302428700867) (lf 112163608428616) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 999920078253801626) (lf 1026937270790029396) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178761) (lf 8191147086930162090010) (lf 3178761) (lf 3178761))) (node (node (lf 123705863954589) (lf 112155286749208) (lf 123705863954589) (lf 123705863954589)) (node (lf 44535120437257) (lf 94565516705836) (lf 44535120437257) (lf 44535120437257)) (node (lf 1153045214564843680) (lf 6493974564656153624584) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3473723) (lf 855785095410728998) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1138699) (lf 3408249) (lf 8191291228506517274698) (lf 1138699)) (node (lf 1062944631225090188) (lf 85766202376220) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449731143) (lf 900822184887844922) (lf 7449731143) (lf 7449731143)) (node (lf 15906463915) (lf 8191075021639542636556) (lf 15906463915) (lf 15906463915))) (node (node (lf 10805715085) (lf 14630871130) (lf 10805715085) (lf 10805715085)) (node (lf 105015911211163) (lf 9150620974244193681436) (lf 105015911211163) (lf 105015911211163)) (node (lf 118211661586583) (lf 8043744296414825070664) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147495) (lf 7305649325995941199894) (lf 8121147495) (lf 8121147495))) (node (node (lf 10478020867438799962124) (lf 1008923973335646294) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 125907840344261) (lf 136353133035596) (lf 125907840344261) (lf 125907840344261)) (node (lf 14832853197) (lf 9150593986731289870426) (lf 14832853197) (lf 14832853197)) (node (lf 3293455) (lf 828753601639006240) (lf 3293455) (lf 3293455))) (node (node (lf 15235063971) (lf 954873077803057176) (lf 15235063971) (lf 15235063971)) (node (lf 114912455598217) (lf 9150503889449974857772) (lf 114912455598217) (lf 114912455598217)) (node (lf 107598678076773038304280644) (lf 7010510420318724866056) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211591) (lf 8560181054193896308774) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 286725) (lf 3424585) (lf 7453340383171314171946) (lf 286725)) (node (lf 15235113123) (lf 1035937872303685656) (lf 15235113123) (lf 15235113123)) (node (lf 1044945627757707400) (lf 8412679162496524402732) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 130307766132933) (lf 7010555456314998652936) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1155211) (lf 3187075) (lf 1155211) (lf 1155211)) (node (lf 4228259887) (lf 1008892084880850972) (lf 4228259887) (lf 4228259887)) (node (lf 16040730831) (lf 1008908577555349562) (lf 16040730831) (lf 16040730831)) (node (lf 130857723248842) (lf 6272640659568023879692) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 14026940553) (lf 15301640203) (lf 14026940553) (lf 14026940553)) (node (lf 102816283967642) (lf 109962706092076) (lf 102816283967642) (lf 102816283967642)) (node (lf 999917328870719638) (lf 8486484168583169130568) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 974903) (lf 7674593214670058078230) (lf 974903) (lf 974903))) (node (node (lf 88521223397517) (lf 1008926169741606923) (lf 88521223397517) (lf 88521223397517)) (node (lf 125908377247941) (lf 126458065109076) (lf 125908377247941) (lf 125908377247941)) (node (lf 14832804045) (lf 1035953266137808996) (lf 14832804045) (lf 14832804045)) (node (lf 3277079) (lf 7010555469509138186272) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1204363) (lf 3227993) (lf 909831590682116158) (lf 1204363)) (node (lf 10846928735012479320070) (lf 1008923970718318616) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535388921869) (lf 1026922976333217846) (lf 44535388921869) (lf 44535388921869)) (node (lf 108203214782563847118798886) (lf 8191210127429340741640) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 112711552966797) (lf 9060220939) (lf 112711552966797) (lf 112711552966797)) (node (lf 8781505959783715651750) (lf 918820090991345692) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553901283135817486237712) (lf 963872582355566650) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 15906676909) (lf 8191147079233580695564) (lf 15906676909) (lf 15906676909))) (node (node (lf 14295474323) (lf 963864884028997643) (lf 14295474323) (lf 14295474323)) (node (lf 105015844126878) (lf 14630469686) (lf 105015844126878) (lf 105015844126878)) (node (lf 8120967253) (lf 8412679180088710447180) (lf 8120967253) (lf 8120967253)) (node (lf 140754200477880) (lf 7305766419586253045782) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 4228112411) (lf 1026906483658555416) (lf 4228112411) (lf 4228112411)) (node (lf 98531217821735768159698950) (lf 15033303136) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123710025162911) (lf 104465953628222) (lf 123710025162911) (lf 123710025162911)) (node (lf 3326241) (lf 8191210140623480274976) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1155205) (lf 3391845) (lf 999910180299456586) (lf 1155205)) (node (lf 11745452195) (lf 94568469331996) (lf 11745452195) (lf 11745452195)) (node (lf 114912724082829) (lf 1008916274136809526) (lf 114912724082829) (lf 114912724082829)) (node (lf 9076843046387410583718) (lf 8560226073697495678984) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1187979) (lf 125353654517784) (lf 1187979) (lf 1187979)) (node (lf 1466419) (lf 9150485866255372320796) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 981896874993221696) (lf 1728595) (lf 1728595)) (node (lf 62129856716849) (lf 8781541968785162420236) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117658348609670) (lf 963872580610506763) (lf 117658348609670) (lf 117658348609670)) (node (lf 5033730115) (lf 136351925076026) (lf 5033730115) (lf 5033730115)) (node (lf 12765570287955625000986) (lf 9150621000632472748108) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 17249018081) (lf 8781695096670051434518) (lf 17249018081) (lf 17249018081))) (node (node (lf 1318945) (lf 917528) (lf 1318945) (lf 1318945)) (node (lf 4899528773) (lf 837764092986343468) (lf 4899528773) (lf 4899528773)) (node (lf 6510223393) (lf 7305586267904576503816) (lf 6510223393) (lf 6510223393)) (node (lf 3211569) (lf 828753601907441700) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9739988966106397196292) (lf 3375473) (lf 8560289153779092930622) (lf 9739988966106397196292)) (node (lf 97318390292621) (lf 774704902110019612) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854107422429315212) (lf 1117010363385823286) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 128108608659657) (lf 7305604284502109274124) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1140957193) (lf 12483387450) (lf 1140957193) (lf 1140957193)) (node (lf 11437512784544503578646) (lf 9150548916650155622428) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832804051) (lf 1117015860944044096) (lf 14832804051) (lf 14832804051)) (node (lf 2023635) (lf 6493974572352735019030) (lf 2023635) (lf 2023635))) (node (node (lf 120409073868947) (lf 981896874993221643) (lf 120409073868947) (lf 120409073868947)) (node (lf 55531042086981) (lf 125357748158536) (lf 55531042086981) (lf 55531042086981)) (node (lf 6241869909) (lf 981902374027870294) (lf 6241869909) (lf 6241869909)) (node (lf 3326217) (lf 1044936278955327514) (lf 3326217) (lf 3326217))) (node (node (lf 1008894837821505680) (lf 900822184887795736) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5436416009) (lf 8043681230626878980140) (lf 5436416009) (lf 5436416009)) (node (lf 1876195) (lf 7453205256490795139080) (lf 1876195) (lf 1876195)) (node (lf 3408193) (lf 999900283486847014) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548875) (lf 3391821) (lf 1044936280431722544) (lf 548875)) (node (lf 10773348923200854310916) (lf 963882476215304216) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99739700883462732043010058) (lf 8412724198492798189612) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1062977070778040516) (lf 8191147077034557440008) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 837755296893321244) (lf 4228243495) (lf 4228243495)) (node (lf 14966972615) (lf 1116994970222854202) (lf 14966972615) (lf 14966972615)) (node (lf 130857051963562) (lf 8191102043237306908684) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1204243) (lf 917511) (lf 1204243) (lf 1204243)) (node (lf 4094124061) (lf 119858310889516) (lf 4094124061) (lf 4094124061)) (node (lf 9076798001593970114710) (lf 1026930673720262728) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130791) (lf 7231916392896497319958) (lf 16712130791) (lf 16712130791))) (node (node (lf 121506572230797) (lf 123152819290123) (lf 121506572230797) (lf 121506572230797)) (node (lf 8412670172896167502018) (lf 123159664394326) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 53332690034775) (lf 891787500862357512) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195163) (lf 8191147090228696973344) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597603) (lf 3391835) (lf 1071961177267748926) (lf 1597603)) (node (lf 1035923583015338118) (lf 1117010363385823256) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132727140365) (lf 109955995140150) (lf 51132727140365) (lf 51132727140365)) (node (lf 128108608643239) (lf 7453367386077380771848) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 7527046286980976582794) (lf 1138712) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 62126769446957) (lf 1008892084880932892) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912858317001) (lf 1008908578629353530) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856897071) (lf 909828289194442764) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1745029) (lf 1026915282369413164) (lf 1745029) (lf 1745029)) (node (lf 12819218590) (lf 917558) (lf 12819218590) (lf 12819218590)) (node (lf 8120868889) (lf 8412697194487219961932) (lf 8120868889) (lf 8120868889)) (node (lf 893021) (lf 8560145016600784257046) (lf 893021) (lf 893021))) (node (node (lf 6375858207) (lf 11543085080) (lf 6375858207) (lf 6375858207)) (node (lf 127007486189767) (lf 136354743648356) (lf 127007486189767) (lf 127007486189767)) (node (lf 1008928926708973726) (lf 5903588682303826657288) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3211559) (lf 8191237162221244547104) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1613957) (lf 3359079) (lf 1071978769453793374) (lf 1613957)) (node (lf 1417261) (lf 109961632350236) (lf 1417261) (lf 1417261)) (node (lf 121509793849485) (lf 1117002666804314166) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129454243941) (lf 7010438364923710062604) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1695889) (lf 136348502523928) (lf 1695889) (lf 1695889)) (node (lf 1466515) (lf 8265060165114212745244) (lf 1466515) (lf 1466515)) (node (lf 14430150867) (lf 963886874261880896) (lf 14430150867) (lf 14430150867)) (node (lf 13577312605488510992432) (lf 8781559983183671934988) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 2214797321) (lf 116553870213131) (lf 2214797321) (lf 2214797321)) (node (lf 14161584323) (lf 14362001472) (lf 14161584323) (lf 14161584323)) (node (lf 122610379350171) (lf 963886876006727764) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195139) (lf 7674566195271317061658) (lf 3195139) (lf 3195139))) (node (node (lf 35736342732817) (lf 954857684640038936) (lf 35736342732817) (lf 35736342732817)) (node (lf 57729796874311) (lf 837764096207568940) (lf 57729796874311) (lf 57729796874311)) (node (lf 123710025113761) (lf 8781325793804024987656) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326257) (lf 8560081973902582349860) (lf 3326257) (lf 3326257)))) (node (node (node (lf 9740205143287027277830) (lf 3482023) (lf 8191246189211708604484) (lf 9740205143287027277830)) (node (lf 130303739125901) (lf 8043555121041219354652) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436465223) (lf 1026943867054456886) (lf 5436465223) (lf 5436465223)) (node (lf 136355080093924) (lf 8559982881516640485388) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 2214731785) (lf 13422878792) (lf 2214731785) (lf 2214731785)) (node (lf 34638576050203) (lf 9150566931048665137180) (lf 34638576050203) (lf 34638576050203)) (node (lf 1761367) (lf 9150503904843137646664) (lf 1761367) (lf 1761367)) (node (lf 1728691) (lf 7305631311597431685142) (lf 1728691) (lf 1728691))) (node (node (lf 8043618171440365453450) (lf 1008918476045942860) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 112713432342723) (lf 116561923440716) (lf 112713432342723) (lf 112713432342723)) (node (lf 6510321741) (lf 1008923971792142422) (lf 6510321741) (lf 6510321741)) (node (lf 3260685) (lf 8560145018799807512602) (lf 3260685) (lf 3260685))) (node (node (lf 2617548835) (lf 119852807749656) (lf 2617548835) (lf 2617548835)) (node (lf 114912455614661) (lf 900814490990870572) (lf 114912455614661) (lf 114912455614661)) (node (lf 15504007363) (lf 8781370829800298774536) (lf 15504007363) (lf 15504007363)) (node (lf 3522881) (lf 8191210143922015158310) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211601) (lf 7674728336952530599984) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 112157702848536) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410282221763) (lf 1116987273641852972) (lf 120410282221763) (lf 120410282221763)) (node (lf 1062977070777794724) (lf 891813890416492552) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 81000834017446539126980612) (lf 3539325) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819243183) (lf 7896044218846057807900) (lf 12819243183) (lf 12819243183)) (node (lf 53331750412365) (lf 8265060181606887161914) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584194605) (lf 7010528436916257636364) (lf 7584194605) (lf 7584194605))) (node (node (lf 1466515) (lf 16644104312) (lf 1466515) (lf 1466515)) (node (lf 1564735) (lf 11543642156) (lf 1564735) (lf 1564735)) (node (lf 5839167513) (lf 1117002666804641864) (lf 5839167513) (lf 5839167513)) (node (lf 2039929) (lf 8560081966206000955414) (lf 2039929) (lf 2039929))) (node (node (lf 14832345229) (lf 774704900767711256) (lf 14832345229) (lf 14832345229)) (node (lf 8412670172895966150788) (lf 136353804124246) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6376087631) (lf 765696606900404250) (lf 6376087631) (lf 6376087631)) (node (lf 3375389) (lf 882806692772347936) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630585349) (lf 3244383) (lf 999906881764573252) (lf 4630585349)) (node (lf 1400875) (lf 1117012562409111576) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947140) (lf 119852807749686) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 135805324288199) (lf 8781532959386884407304) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 90119) (lf 4295163911) (lf 90119) (lf 90119)) (node (lf 91882494649641645491191824) (lf 1116978477548437532) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 123709085556881) (lf 954873077803057216) (lf 123709085556881) (lf 123709085556881)) (node (lf 13503521126143398363182) (lf 7453340366678639755276) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 47832447000599) (lf 109960491499574) (lf 47832447000599) (lf 47832447000599)) (node (lf 35738221944865) (lf 112162668904506) (lf 35738221944865) (lf 35738221944865)) (node (lf 8120770585) (lf 8412724216084984234060) (lf 8120770585) (lf 8120770585)) (node (lf 2105581) (lf 7674728322658879438870) (lf 2105581) (lf 2105581))) (node (node (lf 14966595743) (lf 13422362648) (lf 14966595743) (lf 14966595743)) (node (lf 127008023109831) (lf 837764092583657516) (lf 127008023109831) (lf 127008023109831)) (node (lf 1843297) (lf 7231754255613330292744) (lf 1843297) (lf 1843297)) (node (lf 3326247) (lf 8191246169420499304480) (lf 3326247) (lf 3326247)))) (node (node (node (lf 188423) (lf 3178857) (lf 8191237178713918963774) (lf 188423)) (node (lf 33538124898317) (lf 119857237147676) (lf 33538124898317) (lf 33538124898317)) (node (lf 121510062301325) (lf 1026932871938015286) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129454243913) (lf 8191029985643268849676) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1302663) (lf 1116978478823964700) (lf 1302663) (lf 1302663)) (node (lf 1515699) (lf 9150503880653881835548) (lf 1515699) (lf 1515699)) (node (lf 14698602707) (lf 1008923970718318656) (lf 14698602707) (lf 14698602707)) (node (lf 958515) (lf 8781650055176219508748) (lf 958515) (lf 958515))) (node (node (lf 85231410240267290920763402) (lf 119856096297024) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235342531) (lf 15435874368) (lf 15235342531) (lf 15235342531)) (node (lf 120410684874907) (lf 8486511196778003169364) (lf 120410684874907) (lf 120410684874907)) (node (lf 3482023) (lf 8191120065332397817882) (lf 3482023) (lf 3482023))) (node (node (lf 87046200935750735069642768) (lf 102258474139672) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 57729259986953) (lf 1008900880973955116) (lf 57729259986953) (lf 57729259986953)) (node (lf 1153045214564942032) (lf 7305604282303086018568) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522871) (lf 8560181053094384680996) (lf 3522871) (lf 3522871)))) (node (node (node (lf 109960357789828) (lf 3424627) (lf 8560226107782356140102) (lf 109960357789828)) (node (lf 792728653582860428) (lf 774704905331245084) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989323) (lf 1035953265466703926) (lf 6375989323) (lf 6375989323)) (node (lf 16040960227) (lf 828750301761896460) (lf 16040960227) (lf 16040960227))) (node (node (lf 5436088337) (lf 14362402902) (lf 5436088337) (lf 5436088337)) (node (lf 11584834533905444192282) (lf 9150593952646429409308) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 52232641372183) (lf 8412670170690432434248) (lf 52232641372183) (lf 52232641372183)) (node (lf 958549) (lf 6272631657866327261206) (lf 958549) (lf 958549))) (node (node (lf 51129505521691) (lf 116555749425163) (lf 51129505521691) (lf 51129505521691)) (node (lf 125907840311491) (lf 125358016593996) (lf 125907840311491) (lf 125907840311491)) (node (lf 6241755165) (lf 8412724223781565628506) (lf 6241755165) (lf 6241755165)) (node (lf 3211535) (lf 8781587012478017601562) (lf 3211535) (lf 3211535))) (node (node (lf 11208532131) (lf 7516717080) (lf 11208532131) (lf 11208532131)) (node (lf 114912455614601) (lf 8265060173910305767468) (lf 114912455614601) (lf 114912455614601)) (node (lf 1876069) (lf 7305649318299359805448) (lf 1876069) (lf 1876069)) (node (lf 3227973) (lf 7674728331454972461094) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 8191291214212866113584) (lf 1335429)) (node (lf 125905692565637) (lf 1035944469373550616) (lf 125905692565637) (lf 125905692565637)) (node (lf 14698504387) (lf 954865381221548086) (lf 14698504387) (lf 14698504387)) (node (lf 57731273252903) (lf 1044936277747367944) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 112711552868493) (lf 3441023) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040452267) (lf 8486340029205837201436) (lf 16040452267) (lf 16040452267)) (node (lf 62127843418185) (lf 7896161328929044070458) (lf 62127843418185) (lf 62127843418185)) (node (lf 1941733) (lf 8560054939110678544396) (lf 1941733) (lf 1941733))) (node (node (lf 14161207443) (lf 837764092583575563) (lf 14161207443) (lf 14161207443)) (node (lf 4362592311) (lf 13422362678) (lf 4362592311) (lf 4362592311)) (node (lf 8120885321) (lf 8412670172889455689804) (lf 8120885321) (lf 8120885321)) (node (lf 136905775456441) (lf 936849887629803542) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 2214846487) (lf 918820090991050776) (lf 2214846487) (lf 2214846487)) (node (lf 56630687899719) (lf 14630649946) (lf 56630687899719) (lf 56630687899719)) (node (lf 123710025195735) (lf 792723702222815268) (lf 123710025195735) (lf 123710025195735)) (node (lf 3178785) (lf 999900283084193824) (lf 3178785) (lf 3178785)))) (node (node (node (lf 9463472261) (lf 3408225) (lf 999907981276201030) (lf 9463472261)) (node (lf 11745468587) (lf 1117015860944044056) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114897932) (lf 136347495432246) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131407143297191) (lf 8560181037701221892104) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 385055) (lf 116557292929048) (lf 385055) (lf 385055)) (node (lf 97318457409680) (lf 8265042150715703230492) (lf 97318457409680) (lf 97318457409680)) (node (lf 941365585509941392) (lf 1035937872303685696) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 62129856946281) (lf 7453367388276404027404) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 84023517546408279781031942) (lf 7516635147) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1441187619047604256) (lf 123157785346106) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 12691900407449786056728) (lf 8486529206778466173004) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 7449862207) (lf 8560181045397803286550) (lf 7449862207) (lf 7449862207))) (node (node (lf 12819095703) (lf 14630469656) (lf 12819095703) (lf 12819095703)) (node (lf 8486466157489772093574) (lf 981879282806997036) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 6510338081) (lf 6051207670890045292552) (lf 6510338081) (lf 6510338081)) (node (lf 3391789) (lf 8781587015776552484896) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1237127) (lf 3244399) (lf 8560181067388035842110) (lf 1237127)) (node (lf 90673421238059478307651596) (lf 10469900316) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898132676) (lf 1035944469373550646) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 66527500738633) (lf 6272586616372495335436) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1695903) (lf 1105974) (lf 1695903) (lf 1695903)) (node (lf 34638307680295) (lf 954848890426392604) (lf 34638307680295) (lf 34638307680295)) (node (lf 14698569875) (lf 119854284357696) (lf 14698569875) (lf 14698569875)) (node (lf 811059) (lf 7010456384819777716246) (lf 811059) (lf 811059))) (node (node (lf 102814874558611) (lf 918844280247222283) (lf 102814874558611) (lf 102814874558611)) (node (lf 1613893) (lf 116561655005256) (lf 1613893) (lf 1613893)) (node (lf 990912328639266970) (lf 9150611997831264501844) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211529) (lf 855785094605422618) (lf 3211529) (lf 3211529))) (node (node (lf 123705863938193) (lf 123151745204248) (lf 123705863938193) (lf 123705863938193)) (node (lf 7047028805) (lf 1116987273641459756) (lf 7047028805) (lf 7047028805)) (node (lf 1153045214430625952) (lf 828750301493461000) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3506491) (lf 882806693175001126) (lf 3506491) (lf 3506491)))) (node (node (node (lf 106507) (lf 3424633) (lf 8560289163674697580624) (lf 106507)) (node (lf 1062946280693858444) (lf 900805692213346332) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449862223) (lf 918836583665762362) (lf 7449862223) (lf 7449862223)) (node (lf 16040878283) (lf 8560009903114404757516) (lf 16040878283) (lf 16040878283))) (node (node (lf 11879456909) (lf 15033171975) (lf 11879456909) (lf 11879456909)) (node (lf 102816351084699) (lf 1116978477548830748) (lf 102816351084699) (lf 102816351084699)) (node (lf 135804653068487) (lf 8265105225299742343240) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121147479) (lf 7674584207470803320854) (lf 8121147479) (lf 8121147479))) (node (node (lf 10478164998020239958042) (lf 1008923970718318603) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 112713432342661) (lf 117661971955796) (lf 112713432342661) (lf 112713432342661)) (node (lf 14832853149) (lf 8486529214475047567450) (lf 14832853149) (lf 14832853149)) (node (lf 3326223) (lf 7674593220167616217120) (lf 3326223) (lf 3326223))) (node (node (lf 11476983971) (lf 963880277192015896) (lf 11476983971) (lf 11476983971)) (node (lf 128106595131529) (lf 7896161321232462676012) (lf 128106595131529) (lf 128106595131529)) (node (lf 107598678076773038304280612) (lf 7231871349203642138632) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227975) (lf 8191291208715307974694) (lf 3227975) (lf 3227975)))))))
set_option maxRecDepth 524288 in
private def p34538 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x472624285b482730b8409c51c7819e0b0a8e2c033012d47062368055069247028e1c05523830f441d151bda37a03128dfc815094d46f63bc876100d51dfe3bf80c4a37701540a4813aa373032c06e82bea35317048d451b78ec220628dac775018921d68a882288dc7223c43a86e2a3670c6c58d4c21863e30823e4c7610f9146c607791af80aa01ba8abc14901de0a1409c47b58b8225fa15cc33505711e262e084aa8273015409c883b0f6a089c008800722ad04e602a87650f1204e28acc0c522b2076a8d6c0cb01ba0b0a8d5c32312851e463c287908f7b20ec3de47f790f21fda402c7e310091eb63d680c48eef1ddc06250c3818a430c25251a9818a12ac861d0c30ee9469e02a80e7012601a48d2c7610ed9450e0309142a34706ec8d0c297065908e60418238a3231bcc8c8519f86160c6c19c519d913a1f6e44787daa3371e143d1514180ba01048a0518d80ba46328ccc81d0fc61dca8cbc87f0fd11d463a8881ca32b1c6439a887d111e22328c9c0cb01ae45c28a1c2952285464637d8718a31f2274417c88f105d44ee1fa84be8fb345743ec889b227521fe440887e8efb1df4062481f911e207a8c6c10522e144c619c91310fb1462e38285930e894626328909ea2bb0b2419182f2a29303f48a447bb847603148ae87ba8f73221c3dc47b190f21ec28c3c7a30ec321e43b0407181f601c28c2c057018a45a409f518391361f628c0c0df06611f1e3dd87c7056901ce02080728ed722243b5514da29a0ad28bfc8990e89428e379913711331cd48518898a2fb423c42248738bfe1b8c4398844a2ef020c02c81f322ee08ec3d7916791121eea401c05922ed1eb63ba88870ed11d4e4028751818a1d4c3bf474d8f5a1ed43a687510eba200c8b3517b8ef203128b3d16700d545e643c87fea2ef07cc11451758322078209cc067000a04e28b9c04321a51f1e44487c6a2e30104038516f811a45b624080e2a2d745a4062478590f21e128b4c78510f21de23e6c7510f99459e00483a2a293021c0c891488f03221c3c0516580ce452e062914b0eb91e4e4308792a2c71fec3cf5161834a04e28afc8870f591e3e444878e8ff7221c3fd515d91121dda8adc79f03ad45668a5879e82db02240b647b3822605023c3c78710c21eca8abc13900ce45563c088870eb921ce44d8872a2a703fc15f51518f6a03143a8877c82e3022408d8170a29f0acc8a6c0c50f8a452e4438774a293011c054514781960334198514580c20a848a1c1f7045901de02e807690db1b3c3abc75710d942de02290b6a283040c038513f811205c2848c48f0b690cae37d909086530cac06e83288faf0dec3acc58709d9080e3ac87d68403080410186f0a27b19a4391513b8fca0cea89cc15502fd1d6e43d875b113244de37d87448eab21fc3aa87e9067120fe39a85c9107e223289ac7ed067544ce8758030a2631d6c3f2512f8fca1d6c44c912aa25b07e40248222a2571c1c3a251298fca1f4644d87d0a24f070c197483f911e20fa892c57d0e79448e09b82e6904322044105121809a088a88fc83310861f7a416c89b105921de3aa87d505cd20c62a386e31062220443b511d8e8e1c8a88dc6a10afa106c22f51198e821b34262c8991136219a25dc4bb019e131288bc60f0e7613b288ac01d005a0e42889c1fb03f20c1a888c05d020a01c285fc353217d443e31686f09a8f443c6a2cd450c9e196c6a34d459a9219446a2510f9a86350432a8d3ea21b1d1c395510ba1fe391c1e98e3aa2130ad43d688870f89441e06580cf0b6144168738728a207123c0e085010b59440606780df03c543fe1f283cd1c7d43f603183bb0e260ee2039c05d020601ca87dc009000a000423783cd09ea0e8409d90f9900243de4308786a1eb0eec31bc62d0c6e1bc2879c2cb05b943c606a80db006143be34986f50c0243b639a884911022242875c1fb03fa1bc2283c7130a0e018c24483baa1d3018c24483b8a1cf1c442d550e580c61c8c38787110781138608c84e0a1c71b943758508a1c3121486fc1b70b5943763878728a1b716442e450d98206435e02e8070906b221c41a50d5822604c20f5c58308d107960f580cb03c9434e02e840100e94346354873ca19f173c866c4850985432e16180dd03cd432633a86710e1e1bc2863c05d07fe01d2862c1090585430e4438814a1830a6435e50bf811a1224210450d8a1a1b9c28350bd8baa174c39e50bb8b9a172c39e50b98a12141c38985aea16b02341a690b48b5f120c03183ef06960eea2d5c5af01be16aa85bc05d020e0ff403950b58882120421050b389060fdc1dc50b18e6a0ce4446888f0fcd42be1108219006142b635490a8a157052c72750a98b161cf2853c545214b1cd441690a39136222a850c1ff0499427e37987190bfe427643e8847911e211a12ec25d21371cd43e0886f1125426635485830e79425e2b28546a12b12cc25c80e2a1271bcc37d86470c96193435590918e321d0c43d908f913622626acc12302d5353e37586e70c8e1904151822c991b32346ac85151add323628d85271a9d2a86646830b06262a82646cab5061e3232846c313062a2f72845cab5062229da26ac4d309aa00c2844c697055e1b4a843c2c9063241a618582f09fdf41a482e86231fdd08d60ff829b04694216157869704b9420e24f84a31a79) (ReplayFast.packedGroup 6 0x132c2a5479b90221e6a95ec08701fa038a95dc57d0abd3db602580aa9dc33b840d292ba9dc33b8476f81ad1ed93b860d581a7035e3b8292fc10b24bd4aee0d481a71e594ae63b587fca56f0e8c8e9806aa56b17b434352b381d610a401d8096a56300dc1e583a3255f474c03452ad9d9e188c76052ab807e02aa954c1b9023605a2953c6a908cd17762a98d588bb3177439c85d8a48f024c92381d6a54b04841658168a18f011486352a383720502950c4d70af2167c2ac529f822a06c40c28168a53b0d2c2809234a53703b401d842d012d48ee34f923aa53305a40b681230ab14a5e0d981e8a52b06d40f45293838616ca900c5f524014a46016811702320f04947c63b0c7a1bc2946c5410b694a2e2c4873ca51312d403a528786ae0d543785285a1fe0e42907c4cf09d909ce139920ea50704341615281891e0f0293fc3f1077549f62388842a4f703fc16152798066019a93bc5cf03d149d601983dd085a49ce0349271a34a0252937c1c1028149b6350868ca4d71a8485452698bce183a933c2990575478602f91e0a4cb0fdc03a5263808e02a2930c0dd03c1497e2e781e6a4bb11cc421525b8b0e1cf292cc2970585495e14b81c323b14956098811705b9494e35e92518bda1a32927c4cf0fad49362e384a4a4970d141d052498fc61eda923c76b0f41491687f8394a48715cc39a5241845200541d1523f8926487a91ec2850c3a1b1435b523b8bce1a3291cc5ed0c8d48de1f385c7235e461c0eb5235891e0ee2919c42d0129434e08390d2a4630ffc03b522f820e435a766cec10c3e3b32916c483077148ae2e381d6a4530b543784457890612f20cbc101032e115c0555227a306222a912c34b0721488e0178392a44343ac111519b8b7e13cc0eb919b02754426142861d0d8a4424114515b9086456a8dfc843237d083e2fc820ea43f0a9435e479182761e440ac521d86960f0290dc2cb060d486627e9084a42f1d8403552158922484e1a583baa19703c41f390caa423010c86b51fd815647f40f3520f88b202b2906c6a304f1482e0df87b2a4131fbc39a47c785061f1c11d51cf8d2621728e2c2a50659470e40a84a4a3771a8439e51b58d4a42a28d3c761235d45de0808455015945c61a58394a2af1cd4885c7ef067543fe1a8834f0de143d60d48842a1971b1c23984a6a11b0a94197508b8082435a037c05500dd1eb603f87ac90eb016443a508580c643d23a9c4750ea51d3602d874c8a0f141c284489b81e6473a3c4c4710f110ae614382b8912f01fc8d348958c9a442a447c109219522360cf91ba9113067c8ab488788de470a440c07f238921e6145917690df0f9c87f406b80aa01aa033c05500cd01b602a806c80d3015403441578102055a113c059044d025e03f80968477020c11d4159810205621d1c05b0745024e03f80928823021420843a180b60e821d3c05b074d0e9602d83a484570164115422980b208a209fc057027d04ee02b813a827b015c09e440f810a103a04ac07f0129026603f809889cb1bdc27247198de61c6211ec08304792196846908a90c70c4484246018dea18022fec6f50bf917fe37a85fe90c3017c8b848539102214a403c881100d1f5644087d490932204424485d911e2232407c88f101d1efe44787be8f33223c3cc485990f22162413c879104d1eae43c87aa9087221c8da474b910e1d2a404c88710b91fc644388088fdf1fc43f747e18fe21f82420c843108120ce42188329047210c41148139086204a3cec8430f3921564378854902321bc408484b90de212a427c89b109d1f8e3f1886490b71f8c42d483d8fc620f2415c7e3105520763f1881c8ff31f8c3fc483b9076218a41cc861107120a643088288f4b21843d240179112005a3fac8890fe91ea644487a88e6b225c39a4893912a1cd2446c88d0e69222e44587349123224c39a474f91221cd200bc74f002d1d2e3a58016a2c3044402b9160a40f1c3c89e52058e221c9a859c0632165433e08590ce8843023421040b1810e02c2056c087015908b6030822c84630184118422f80c208ba119c06104650936045824ca143022c85043bb80c60eea0a0c05f0281051e02f814680f3017403c40ab810e02aa054c087015102be04380ae828b017c0a2414380be050a03ac05d00e935660448d5882d702240b54169811205a20b7c08902dd0ef603183bc877f018c1df43b980c60ee2874c35321d145ce0839172846b018411a5203829e075a037c5c707ce01ba900c5f3006147fe3a4873c8f8321bc3e051fd88b242f28fdc1b30f67017c3d951f980be06cc0a051f780be044c8c98140a3eb1c4439150e18b9e43828f9c24f22910f0603183c0a3e306dc2da51ef8b6216cc8f6c4d70abd47ae351827aa3d3042c25f51e798460c6c61b478d910e1e328f2c07f01d6096401c8092a3c7045401851e18366038a8efc3b10a15477602e804300e9476e247864a8ef7195c88c40c58ef60312038c03f00ba01c2888c04322214766086848501c51eb63d68096a3af29ec18f8a8e80f7011403d51d58d8e129a8e9c7fb0eb91d4e02a80850ea64702438c8710fe21fbc1a051d18de60caa8b4c7fd1017222440547ff81160a4c0714779818a45a409d4775818a1dd43bc888710f21d743ff806900120e828e7c3dd094901be03791cda30e076a8e5c89d0e81)) (q (ReplayFast.packedGroup 6 0x50de1f383eb20ed508ea118900a86b20048bc90f722f6002c09d53f987864fe2a11c5b7284550ce2f28610a8631bac372850aa85f008c00c90a9026150462f185fc8c931c4ca0846458c921b94322542d80664592a15c3d520813c6e78d81491f2d50a61e59034a453181491454278df61d02a12c41b0d0d0b16170828f0589508e46185310a66233aa10c4ef0b65507e2aa85b0a83b0c6c89b541b8692103a9afc1a526bd5066a048e16a56f005400392b6a82f00dc034941586da1fd43af54138aca45faa04c3d107ba40c2a03c75d0ff60e82958c6a70e7938061a292b092c71c44a08496180c6018402e83cd07ce38023e4c7c90569230ea039408917722ec461897d0a662582461c51d0a42258a45dc8c311761464460541180c6017c267850aa8135024455851d1201503e0a688aaa81b4a0c80d4dcb80c6017c02e8dcb09ea38f2a04c05f00c65022a05c14d1181502628688f6a80f036c06b806300be16cc2d8871109ae142a6e1c14b1b8504fe1158787027d40fe81f8623209d501603180610e1e48e2a01c31f2256500619c93ff8fde22929fec0d901920b0a9fdc57f0e794bde353821d25ee0b729fcc0db0192130a9fbc76310020f441d0800900d14fd614288748e9b1d3411453f3a2520cea9f8c6eb0dde08229f7c345078e0e829f6c29104514f4e2c484eca42f129490b8818807f00fc9e953eba1e20eea9f4c49107754f9e06f80cf03d14f9622693e3869a10829f0c28901d645ea9efc553227d4f76100822c8efb015c0d6877ca7b70d6c37853d98192031c1a6804f00614f5e2aa90bea7ab013c2048392a7a703ec03a5399a7321ada9e8c5d71e7e425233fc67f0de14f3e43e88470bf920c62b582c902aa20c29e6c04100ed4f1e18a93c6a797106c23353b78bca4eda97dc6110c1e014497d53c98bce08fc34453c78d3a024421fc891102210fa9e2c5650b2215129e1c6a9014e09ea9e0c373070a00c29dfc31f26794ef602580b0a4a302340459250a777212443553b9a00a3acc129900ea74b0354069808d01161b9438793a4a76f199c30753b58c221bb416e53b3893e1b3279bc08d011215fc2ae4e519e6e39542128e509e6f109c2148f36a7630354068808d01121b9c2d98560a73f160c9cf53af896a177a9d6d08f0e854e7e046808b2476021c014801b0d424e7a9d5c5fd27531b7427253a78b1611929c0c0d501a60234045873727014e9635e868ea7471aac3a153a1811a022c91d539f88ce119425a8394a73b1cd43f0915ca70b021c04586a727094e6e043808b23d5477e38991dea73320ec3be53958de60c8c1954ea384aa09447514fcd81aa0344046808926e616cc2ae4e839d06094c7e65123811a02242bd93948e1b1c348915397804e006c098539589a2157a9c9c73b03314e463ea938f82660b9a315c62b0de14e3644887570d9921b64368890a717224442585fca71309ec9c3c0d3018e0b0a9c2c21d04f94de617393790e314e0e06a80d3011a022c9c0d2530d154dfe44c8742a6fb22443ab86d0a6f7196c48a487790ee227a9bcc20311094dde2618464a6eb16442a35373811a02248f65371806601a48d28880a6df009c0688140a6db0f8c2fc8b66a6cf0a549b3536b970a2dbc1b18b5e840f081410386f0a6d3020c141877ca6cf07dc11753658b66032c2605363869e133c1cb866707214d8608684c0a4ff0d2c93f535f82221de29aec57d26214d6e0428477108536be07580f51b5d4d660f7820ca6af053409e535581fe099c056535383760bf40b453518e061d0a9a7c109036a038a9a6c58308961cf29a5c109269306dc071534789220efa9a2c483097d4d0e0fc824c9a27197c32d8d12a62f1a4c98b53418caa19643288d0ea67f132c2a3509d8cb6180484e8718a67b0c4419d4f3f80be3cfa96fc4d725bd4cee0289244a6730c4415790b0a66f1b3c99ac75711054abe95783a0a667463c2a353318d1e1a84210532f90561d9a7a0c763105214fa79fc0630a190ba679f8f410c3a3c12171c2e30db60ba2996c033084e0252995c543081d055e0d2811102ad4ca614b832ea64f46dc2535325a34a024a991c08b053a038a990c6a10d114c7e17d8328a63b048489f477980ae1de298dc28303e2094411d516b88fa186c1d1479b8372046c0a1439989120e62162c19f22d604f20c0c577062a024421f879b03010af616280cd05794c6654a831319014c5e2f185fe909f189c427884490e7178c43953159082228a989c58109d94c4626b855aa61f04540b4530d89da1bac307530b89a21f5a984c29d065d4c1e26884eca5db0c2c976530589261af2981c10109810e661a983ba871f0e3c0108398a60322443ab86d2a5ff040405652fd8096113497dc34d07214be639186e50c214bde3768614a5eb176c24091e8a5e71d1c39e52f188364a82977c16324354bb618d82f4a5d70e1c30a52e985964b9e1228306a5cb179c34352e38afa106c2ac52e18afe4b7e0b1855aa22f0e0488b52dd8bd600c22a4c5910a914b6e14e832ca5b31fd440b443b89421a5421d52d78bd617a401852d589a2156295fc567257d4b4e8cb833aa5a3077c0ee80e2a59f0abc12f52cd8d221cf23cbd1830f2d4b2e1228688a59320cc2a552c7848a0c02962c24525870b2c18052c1810a01fc250843a85ef0b2419182f6a57f) (q (ReplayFast.packedGroup 6 0x5faa25c5250a4e144468154498a4a14444ff54478a362862a22c1b103cd4fde8ce8742a42f03cc90b53c78aee4f1a923c0e9248d466e0d1919aa46f03cc91b406f81e601ba427c64f109d372e3288dca89331c0c24c4ea381e64fda741cea31d054f8603f93e0a40703bc9015365890a4d920c0c69d03014a4624892908ea703cc3a95031861e40c277ec6a31df9189601c862482730f5409c53cb8afa4f2a9acc03526b1344e3288d12a46703b4919534f852e4d3a2a4c5650a914b0634a92c0a4eb03b493a478981ee1e2215cc0f50571225e0198896a20b443488250db8aca436aa1cc57f2871507e2bd941e9ff311b47fc4f39837a3ce2a21c1bd12c14f2635193c8a7631c449d854418366050a6d7c0f11b5d4c5e3279316a87f0c7c895543d8386423296fc57f25bd4a8e08d92a2a4bf06dc92f4273820209ca440c0e711014b9634f92e4a55706f4955543b8e8e48122eec1bd0bb9065e0238196a1430a6c850474d8c461d32a1cc1630ab950de0b1942f8ab61bbc1835423853e038aa0fc16320e9503e0fb822c84bf426c12f540d89a24c4a14ac29504651dd63ba8003001e4abaa05c1f704614fe634985fca7eb179c34f8610a6634cc434452b785960c0a057c101015d1d3695b874ca6334c64185830f15514fb6185830f15554f7e2b385750ae62b329e7c10d02121762992c65d2649362632e86570cc236229a6cb6d0caa2da244ad34d11294da608282c290df4d344378e46a69b0f54a1b534196ce4c963308baea5b30d9c1b28b5c9a2b193c32e865b1a29344668893411a19019e0198066a12313e484852ab82464f7a8bac0fb2555454602090d4a27307e4111507589a2156a837c1bd261d40c62b59138a0331bc487f8ffd8be200c27fdc34b24593fe61a38425081d3fd631993e880cf039c99280669e7b048c2ab913e9e7706cc07e91749e73122ca0f4f338d4217cc20c86869e0b06fc1974efd848a09e2427c5e3262e1ab44274eef809602a2721c3d9085a00ec076846f068a390c9f787fd22f21fd440c836b0a521292721c3d9085a00ec07685170a3a0dac96c84a49c1f145c28e85231ab5382e03c8077019e00841dc4df78d3217f26e5c6fd0bc64f3c38c4dc78d32427a6dcc62327d926060f793f492fb15042d649618aaa05aa11cc2390f7a4da24adc441097d24960d684f7027522ee99e82b491630abc1888340914f10a404a488980c6018438986468ea30b84444462584b2025a254c7510951089e0f7822689331ab431242c58d5a0c7c9a841358dde1ba4287405380a6385c1f0903080a70f541e38e148047014ca1185850b02008c00c813080a704d402988a7058a249424c858d1e7e0f0c27888bb1e7e22c2492c06300ba22542c68f3f00be38ec6e38e3f0b7a13cc4be88b18bae1c844c2853711810b162c68f3f00c6017c1ea83e712c23cea029c95b07aa04d49fe895b1162163479f83c301b60324031806100be014c78283e107d613cc7fa89251ff9014e09a93fd12b622c49fc83c301b60324031805f00a636e478883e101e20a1479982c505b642f425f8efd1dde110401a814f03463ce4033935b0eb9249625f8925130136e609a858d1e7e25826c7c0f1050a210c3bc875d000a019a458c95b00c604d42c68f3f1161256e4ad813492c70f4c1ef8e2c92b7163479f806300be01744ad8dc712c313cc47b495b8b1a3cfc27888f6924b125416282db08aa09fc492873d0c9a1c844c2895121124cd48c848b180be0f5478e84f32815229e031943910070f541f3903c8933018c02e83d5112a0f34723413987c20fac8384135826a0f5409a806300be04e41f3940f1e7511761458802858b036c0648e42827304d4a1182c50b9604e41e180c901b646ec25f432b92220abc47442c582720f0c06d80c900c60f841f3906f20ea50eca17413981b2018c09c83d5058a1734a0642c580c64ff41f3901882730f54031806102723fec2e6896082730a1416280f107d6053419581ab02710cae3a3875b122d0b16031805f1e7a0f9c2e68f3a826b508c1e1806300be01746e58e0f112a50e416289611c76371c71f83d91c5a0b6c6fb81ef026a1d1c2e893fd1bca382c07b832b066a229c24c895a8657017403193fd1c16363c48889170d8e0caa09ac05d00c60b6c6fb943d00be371c71d80d900a6009400c85df1ff21cf430390c50726258c7058423269a117435480f9050a38e46dc846d007209643d688b1026a2492453c285033e014c1708335044e229c8a842c580c6017444a8dcb0786018402f83cd078e380c6e48e471c6213d4a1f87470ba24ff46f48e0d0296245c07a80530df6464443d908f0e821d1423e8335114e0b123adc75b232150fea1e802500321cf430386a107253fe601280191ff150f6012801909d6160c1c8543980c60174722ce17079a386a707c3c301b6032470784be9c6738fc1e38e349c1f508c7078dca873b0a140f782590f5a025c1ce876d0f6208a2707c6a12175258e32489630cd9372e1e180db01b20324031805d1c3a38f479f8dcb079a0f1c7228e3305b650eca1c87372506254425f89811c1e1154157827f124950ee012801908a213ac1c8543980ba018c71e83c71c660f3472283c301b60324a17c73d1c87114c25f4dbd9c8610a46de4ff9872a0e44352942e92c3018c03089611ff1) (ReplayFast.packedGroup 6 0x569608b81190de1560637d9580ab4706dc2d952a78b164a9a9a6d34d16d556862bf8558ab3f0474285559786365162a17c49f285d516e26f855aa85f1a549804d618bce1a8c12286891ac2058c2bf942f287a0c126b0cd610bce1a8c122868d011a1a24053858b28be4f0c20c827d0532085c16180c9021200c40af81989ac3179c35182450d121a342468421069a087430a4d03a8b6509a012c019004a0174031839708090cce19991d099f7123c2044a4599f6565c29685171a05273e6b08a450a2e35d24e6c9cf0a5614bc4e649cf97c614dc4e74a198a5614dc50c559d888a1cf2acdd08f257d5666389864299f73544511852119f5565e5058513145d5656285926f0a09564e0b1855eab231b9c276558f819a032c197558d86960ef26c6c6531b19562e32f865b16d556262648b8cab0f159c2b98c52aa6354c444555858b1a176aac1c2eb05b95606382870718cd55fe9ff8742aafb1ccc18f910b257d44f63878747227955ee3a393aeaaf3033c2da4899863e2264a2c5577896e12c407155758a4e14d450e55738e261bc47fec5ef1ff955c60b183028a8f1b842a3556f8ada2e02ab6c16325be16a4984556b881a1512ab4c3b108054dd63df87e6a31f15b42c89375231e44aaab3d19909491d5632d82af0ea908e61418238a67b14bc28a8a26a4130c44904933caacb0bac8795563890a16b29d6d3ad10cd558637b85672989557e18f8338aabb031441c859caab719a486e53338e0a13342ca93330e8955665ba8569173121264249316aaaf0c4490493beaa2f21743f39516aaab16442c98d66944b16442c98a2490e321c43695089855e4224aa9d5430671554609b8f16aa9f122c2d6554da50e0f02426c84d0c01552e284850b091e16c221bc49f086d552615193dcaa5b54b4678851d13f954bea978cff0a2e280aaa3c0cf0b6555162998cfaaa871d5c3f55361a6c2043407082c0aa83047c0a2553f821607a4a9ec0df098154ee1578b4caa730c5c11b92c2aa6f13641d4835caa6b423c9d1537d855e0c449be5533855e2d42436c2af10d954c64168546aa5f144c2968a26aa5b14642998a18aa5750fc6285309860e4c241814d018e063402a94c2af0d9d549e373855eaa4b2c44a91c2af16a554860fb8646a39721748e5551f8bca5292a8cc7132a315476151822caa370ec420454a587625292a8cc3b10c8d545e1578340a6eb132c9ba550faa1e51d2a8ac5270a5614bc50154578b161a940519456aa1f14a42968d0aaa1b47ec85c5475947e282c2928a22a6ef021c04680c701aa4ddaa25d50f289651d4a865513a9fa0c02a87d5152a26543aa8acd4b1ab6147c67a55138a2a14ac67f551187721912a87cd0b0a2635c2a86cd510a3233eaa85c7370c1d54261499152aa0f0c0c182808b29f95416044808b0609540e29a851b0a6227faa80d5010a4614dc67f55019406147c51354ff819e16b2832d4ff20ca171c7d354ff8b7e16f47d254fd85a20b4c01854fb86021a0437854f985a217ac37854f78cca1ca2a7ac6e70e455006a008742a9e717ac2f293eaa9e31654a1354efa66e4642a76c6470c8653ae24883b8a8ff1a94a3f54e9a57e0c7ca0054e790c61f043f58338a9cb21743f38340a03300c41689018a9c7133ca3b54e18282143aa6fc1cd02fd51362b8944ca9271644a4954dd863e462aa6dc5950b2235c2a6cd4d91afa15ac57b54d98aca15c457754d78aca295aa6acaad0aca2abaa69c3e507be0f4c83654d18b2a35aaa67c57b09a213b4a66c34d2997013c1c951358e261bc269ec79d2269170e2e18ad70ade2bda2e1c5770ae234f22dcc31f0b8616e4897d12f0675531ea63856f0ae22b42a64c57714b1531e69b857715e1531618f90b08eab1d5438c5487a90e1412a61c69b10b953060e385d8a97f1c4437851898bc61bf48c452dd8c2e18441c592dca97b1c4c1d88504a9531bf4a5454bb809202c2a5cc6ab257d50de2bf9436a7b70d649ed4adb821a0aea130d09b04c110f60488893102610f2564d4b929762b242b78adaa97715c42bb8d1ca97315cc2b68575159d52de02480aaa96b33142bb8aa8a96707448ab54b1863e0ceaa57c2a904f152b608080aaa957137c0b3855aa953194438c54a78d32372aa52c7130c81442e88588a4a9470c040dd816aa9431e643f345ffa1da17faa4fd1fb0a19527624084c2a9371c3c325549983a2072c51c54978e26192a4f9c9f31561525606f832ea3c70234276834d23c5524e2c98d62873b03ac1ce5491853a523e0dd832ca91b00ac89f548b82a20662a44c1c70675521e3758640a90b136401852bf8e0e0c7c3a1484d90462132852d0a5257d520e1ad834d0c1d516ea2d889ea9031bac3728504a8ff0df49db547d8372046c0b5547b8216130aa3cc1330a19403633285e520191d0638186ad0e8151de3888504a01b1c3c320500ba0163e142e0900ca89314a4a2454758a3614c4678547389964f12a38c03105a6225626d86f090df22544374d6d8b2a35b22fdcf7b0bf63ebaa37c595205546fe07c91bea8db03740f4546b8c96190c33483b8a8d312d42eb5467a11e5162a32c6690c85518e1be8614a8c30144234545f8716517610f8614a8b721fc8c854598d5a4d42a2bc38b08d1515642e945390fa4642a28c6930e69513e14982c293e707344f9544d83a2)))) (q (q (ReplayFast.packedGroup 6 0x5b5e8d28880a13b1a4c84e56d58ff620928e9d1d32c495b4e1428228ada311bc25256cf8ff61fcab66c4551ed958262f1938aa5a703ccb044d278d261a546934d578e024b4a50fcd570a6a287ab65c5270a5e28ea57ecafd0c9e2bfab64c52f14515b1eacc9497076219d2b62c70706460c3c9bf56c38d465b062f68688ad7f09141258222ad7b3fa479182e120595aee17f85dd29f55ae608a9442a95f0c2c18c9087067208dca5756b786325ad618590b0ad67567caca52bba57641bc2ac5223803e488ab58c04701615abe1888338ad5b1a9c10e9432ad57040c0f156a98b0e0e1c27655ff892657faa1cc41b2871578e0de95e2ad4f135c1ac56a381e25a8ab52cbdb28b22f72b51c0f501f237a2b50c5c103b15a7e02a80f105060312a13c591284d5a762bc858502d55a6e02492fe84d309a415e56998b025a5e02784ecad2b0c8c16482f08f5f1a8c122830506021bb409094430d1908363d787a904195a4e3528616a8b70454a2d56918c9e1ab438191188e9b11f43a65415806e0d1c21494152d1f039c035568d89060efa898d087063244c2b45c3631bed4efe95f93ff277d5a262eb810b0bb55a1e37b857510b948e691c86bcad0b5a145d78bb50c9e2eca99ad3350da55a16b428bad0caa2eaab42c6510cb62ec2b41c03500d11f2e3d287ca9b87053c6e14dc1829e052c6e04dbf829e052c6df56818066024a6fccdf907aa3f5ab3fc111027559f60888158848f1aec1238688acf7081c1265679891615549f1567783760bf494c567589164f8ab39c54102d559c61439158acdf068476f566d8f4a076ab35c10d097d59a627a853a9ff70fbc7fd5667869211d41d15665806601a2b31c6970d262faab30c0cb01be12fab2fc4f513fd59762c085deacab0074b2a565b85920bcab2cc1c1028d595e04180811cbd59560168392aca73f84170902495e71a8cad349a995e626a40e98ab2aca31d1c2ef522b81ee48aa14dc5e50cca18420ffc1ff053608b2b27d40f0086033486b49ed89120d4c1e049a393da074c0e889a293db27b40e68aaaa1830a648e390c0a49b0f34926561f8d3e587ab26c41b2575592e089814485470a8c1195649837e051a3e4c0f10f9201aa253c46d094d591e3a391f4ac8b1c44394564389161082a58c313296159063568655272958fe24f83630d9a4eec6fb563d90aa2282b1dc41f0ab1453e0d78325229d58e626d850aac6f51648be9316ac6b0c3c42e514f81f211c48a7563380a2573a981c447260558c6311861d208121de3838877225545b60d88089021645b2b17c1b102d158b635482bca3ab03e48ea562b831605aa8dec055237908c6100823091bb022c043827711b958a623d93eeac4f11bc27a93eeac4b11d41a483a0a4e70f842149272ac4716fc0d19202ac43046ca21561f8bce1a2283ac57b20e95876078806aac3717b496556198dde0c0a4a8d3ff2b8d24e64a8831f1271585e81786232049529e2068686918b529c462561581de07548c38068ac2743b46fb5611800a04ea99ad3350e31583e164831905c94b2e35192caac1b0e049db544d86265132a34c58328d1213e381884e9d4711bc75152a7814e4a9aabdc5832af5564e2bf9592a8bf1aa4a2f52eb8d4a4baa312c0eb0c494f2e35093caa58315bc96055e78af2579aaedc57f2bb5536e35394daa60f15ec983560b822651021cec05b073947f608091fca86b0b44180446380ae50d2230c4630e761182b04c3dd006e01a2957c1491d460f4487b888d00260014957535f81024d7ab03c0432265530e37a94c2ac0b15a43a75115809e44540985603809e0e42b00c20b0c014b4e9698718abff0a649a555fd8b2244aaafdc087011a119aafcc50b2b961422afbc4770a86506aafac5e906f2183aaf9c4cb09c9275e18d89d6abe3070c19655efa5b606d40dd8198a9b717ac10b8610a8eb0334a364d7da9b651d46be55ed8062057ca83435d89b20d72af5c1852bd34adc0da9308abcb066409295e4abcf167c98848958e262252af2c08900615236044808b060d4006a46824c9f933a0c8008e9704b23f22ae7c08d2b9d578e0e18302976f0c7c18d8bb6abc30c6c17951eda3da1574aefc4850b650aee06380d30575577608481e88c8b1914acc90e8abb70584a2d5511ab325442aecc29305321a22aebc04500ed5756028860eaba70c44a005233807648caae8c1bb227d573e1a68030ab9b04ec005884286b30d642105579819655e2ae5c48f0775572627b935eab8f0c2c18d833aab8b0c2c8ae55c3882e117aae0c15d0ab556ae09290ae987f56ac61f4c1b8636306aa81c34b2b7546ceada91b316395406a819500823f047c37855bf8c2217a42f595bd824a00c2addc2cd059e00c28bbc04b22ed56e606f83baab6f135cad044bd890a12f2adac31f06462ccaad9c02311dd5516aa289fd0a6a33d2aa2c52f0a4e280a6c7c0591b1d48de0a79236987f323c1918c3eaa1f40a42e38f94a8eb164c6b44d5baa1e51d4aa28d5aab630c6c1858745233a0bd23a8cfa11c3e3c8c816900f0ea23fa2ad7c58d1a0556b610e827eaa5b029c9d353f786360c2c9fb82f498430c6c6104c2da57e30b43a15069863641a2512ca25146216545135449a89254b23bac05b0ee930ce6408323186556ae18f8c2d863630b2ad4cc850b2a320aad3c58525e5) (ReplayFast.packedGroup 6 0x4f2c024826b015118d631a82a28a8f44dc44e87db105e151c1795503aa06299c1858a64aa070c441868a8ea6d7018ca81416982d205bc0de8558a5b338c42138e2e9e6b394479a4f0ba5b24dac5bb4ef7811e392477b82591e155dc694383b8aedf007c0158130a4c30334930536ba6d64b641b08b66a48b013c92252d9a5b24daab6ac47b0b7e13c41d096d50a755db61f09407ac46461cb98532b88ee4caa8c2d18508de501abb5c0470331521608c9484aed34b5c10e974caecf04540b554ad808e52b2bb2c115036205aabb1c0fd2ec3011c055575fa50e0ef2baec4df09ba42babadd5bb0de130d66108c34aeb31a3413e848d27c936366c6864f0cae2d9a6c6cb690cba2eaa6c3c653175934466888d891b1a197c32c8d869b1b36246c68d8aa84b1a84a124d8d8bee36246c65757805e093414f8f32aeab17d493e57538cb64742ba8c02b003a088a03bc04300ed5b2e351824504f937de1b38df6aaa71ce4234534983960cec3f7907f8aee1cd2810c5ef076a1902754c5770d2a1d3a742d5530d9d383e189830b15312af62ba8abc9aa3383c6a8852f0a6a352a50fd6cb143d3456046848b2691094668a8ea91d0a094474f4d519c1e35446b841eb896a07aa6a8ce0f0a5235426bccd7920fe1b1480f4d798d861b1c8104d659aca164c6bc533daaaa35ea511d33d147e288c2888a2eaa9f06f4aa75447837a44fa99ed447267a286aa23c527288d5c3e35484bea7771a4c32785e30d9a4eec2fe47c58ed21d743e288812d1e127c15a4dc39b865c3aba7c4cf2d5110f618a869d0879098618a869d012215dc130574d8d4e185288bc6e50dce445aba5c6ab2c3d5d2633a86448f2304443c8562b8622530aa96c6a3048a1a3293ec41b24d902a605481012235490639c873708be119c08080a8a0071aa4a964fcf822a58aa7e5c0f52481275e4eb831f0646279268acd15200609547e74d1584b2094c7e54d1381ee49f2688cd111a26345468b57478096573aba2c6bd091a1a32ba1c6a12569333e28d8527199d153e2a7816aae0f011486b5241851245ea918c28508de0f3c30f9717103245e43d8924088c711bc0cf814b079a13d4231800f2e0d118e0a583cd08c545ae20096f8a2bf01149184463833e13d42314db9a2be1fec6dc801522d55d062f38614ae770684b9d551586965452b9fc4bf0b06130ab9ec6a304fd4d6e0d1935aae770cd40ed573987aa5cc2b9bd72b02755cd62f686f0a353068c8d4573387ea48b2b98c0ef2e5f053c034446388c60e82b96c3c524955cae8aa91aea2630c2c89857298bda1a0c32157278f1620141d2572589ee0e92b8cc0f3237947860df8142a30b0f44b8c441182124782115c46d027f0d1c20840118356015c170813f22f646143d88011045504fe005800d027d46fe36391be823f047408f51a988e246a2ae6c819102a1e14ae6572383420a1c421572181060a348bd50b3a50e42cab8fc1c102855c7606680cf0d795c6e1e680352e3303cc035571781f21b2c255571587e601eab89c62308fa45e43d883a3002a36e2b88c3f300e949269248228aa8b188c1a2847d074d18c613891768c5718c4315551587e23fd26adcd5b2a8a545429b8531143530ee0268130984f309c61d83231911309e18f831b184d2ede5db8bb906462f1a3e3c0f90f8d5c3e6ef814d1dd13be661c8323190d3926724825504a23932724ce4904a63be2b86cbd517ae149c5ef55c18afe570278dcf1b1c295c2e23785c7079a12aa9b8c0e726e1129e21284a6ae1303cc1f384ab236e01a29b3c23526ce09f2b83c77908c65c1600983a0ae070c1c0dd830093af275c4ec56fdadfe5bf2612c31b063e3092b80c56d0ae2294ab7fd6ff03a6073452656ff96a6072c52c56fd938226d40e889949f9b16c47e680e2adf704840b456f9820e01e260dc31f18352a46189830b152151be8cf8b34a7632f8c2ba8a689a031c14680538186220c4c534537b820a01e22a6c4490a9a59d29bbc01f005e0e5299cc4cf22694c561f7860ea1b74c5486d4309a7420c224b7c6a512dd2626449879d02fd25be2c383872bf525a61c0920e921324244b7856512d124262b4856f13110c26484937b0611486e351873c9be715e439e49938dd21bb432049338d264e844c9491b8d2e4ce247ccf9502923c62473c31b12650c2648d83091be2239a184c30905b6034c06882ed064e23b44718319018e0b0cb7b88dc86130344069808b0112193419793810e4a1ba438893b10612034406a85b501a60cbc47688e311ce23f447c831928dd36d606980d1243536ce352937706fa57ea6d8cdb31be636c41288db49be7094c12a8df2adef021c0458fc8a763023404486e727625bd62bc855ea43737c41964933863e24ca702c17503ad37c60458089243536ce6d98df104b2381296ec6a525b95bce37482dcade31a9430756ef956a516455956edadda15ac2b38a94addb2a642ba8ca099575bb4655857115315bb62b5856515355356a6a85710ad63362b75d6e70482544ab74c4d106ea4c4ab73c03102ce541ab72c4130b421562a2ec56f0aee2a6a169c5e7005a091416992cb24760c1c246816708410e36353838d28b95b8e1228efd2dc309f407f80aaac7f1974b1f557f863655fcae356dfa1e60134b5f56dd862a15c442e56db854a1a22b6cc48d243d)) (q (ReplayFast.packedGroup 6 0x2b92992d3252b164d045d65325976a4c945b6507d88e611fc23c907c9cd349a4b5f455180fe021473443598aa2122c1ac5727ae4e04ea9adc5c126b56066577859515cd4cce0aa9332b02f55e42ec581588fa0e92ae4c31314bd357e37a86f71abd46662368427094a466404b501b89ea13cc80d559d8102572282ec4f309ea4172221c4432b393d0e0b994429e3b13c478e4f3584f61cdc2ef4d5189be13740184a239aa2288a728ce511e6a394c2168f42b0271aa40f55811863e0c4c8ab580f976a2c641578b5ab01b11cc36384aab017044c8c98142b0133f147dc86231f01540694180e12a01601e3359030b00b15e43a384d70e22167cbe5d7cb0a11600e2ef81b70bad60062f397ffaf9233d2bfec45b1ed95feea96848d259553262b794c8aff3360c2c98d72ae6f1a8c2fa82430d1159be0a697369db73b6c0d2819f03563d2276dcedb033a069c7754edbacde3b6abfbc24523d546563799194a5735cb495c929aab33438cacc50f5810243d2bfac4f32cfd4d6e23680f726b6470abf9c1bb05f65beabf8c0cb01be130abe6d7cd21c55fbe26b8508941b15dc50651bf88e646fabf6c32929fa4c2287cd0f92cfd5fae041828322f5540608684c2941713bca808d0b0a3a282a74cc08300fe3a628b4d41b22d25892bf4c6e90dde018c28557e7848a587a4c4c3131311442e8859458afcb13c42798f269ddf1194777845e982b5f946a1869d18295f9634d869917f95f8e34d97e18d322c22befc49514315f7624693e2ad17194c2f1968aafb7106cba152ebad521bac9754209848617d410457d9a7ea0df433947458e0616443a250978ce649a2370c23705e90bce3ed882f05e61b8484b511fa23e15223ecc3190fb15f5eaec9282a0630df49344d3d9a7a40c22a3c31b0a8d5f5618d9196afa742d434357d1891a10828cbc33b232e4642be7ca8f0ad63212be6d5cb28615f2e2ed81b32f7d5f2635d92b4a62b0fd498a57c7af8e1e8a2a3c1550ad6151abe2d0bf06b2142a897c31f225d475ebe291d688ef02042a184772ab91f2e07a82b30f96076abe3c7852cfd5f1618d832314f949e60739278af87133c98957c1878601aabdfd68903c2176abdec4cf21724c4aac2c1c72b0952ce2b894b28db70c6c445917f23061b6cae14c97992e15c454957bb858609dabdcc1d129615ede0e995c6af6b5ed47c686c51f7d5ed636586c31f255ece81490090d8e40ba3c3c4d70f0d5ec65bb869316f533aebd88d1d19d614cc50657b1af6233b429489faaf6314942968a12af5f074c0e58a9a8f0f1e1c2ac57ad8b1a04cc43b4a15942a1a4c50b428d851e0a347ec49ab947a27dc0e889aa8f0f135c98892a90a0d1176b2d82f12cfe1e1c22e51e1823a4782b17d06f2c5e17620b4c1690abd5eae191918aaf530c8c8954e05833a3812bd3c6972a51352e3278d4a9b0f195c6c3576d806e5db2b92c47b2e49118e07b8462ae1703dcb8556918d265a42b4fc0832d3d03c607891aea4ef06dc93b51d588e64752a0dc475283508ae212822aae5b11bcb9657a58d524492bb2c2672a1140863899020a25b09ac8965267821a499ab72c5792dc9091e2f88246accb039cb32568f80665a3a981c481260558a62789628a8d31d1ca3452d58af64b52bb1c1912ec55b360c29764a4d31a7c934565780fe595ab4cc4cf2d3105c60dc8170ac0f0404b6655e180ba581aae4c47b2b9142261889088a6fb1a5c9be546b8e1e51aa037c14f00dd570e18595e0a9e715f4ae14a458a3e29129d7c583275d10ee2b7843a9a0b17a4a794cfd99fa164c68257a38b7a40a2a11c6870d1a1244a11568187de115aaa7c5552a9d44ce02691329c0b03a4702567f834a59fa8cdc2532d01256e240895aa0db017c04481b92129153e0dd9322831b06f408a818d0a9d38ee0a5919a9c5b38b41ea83cd078e38c2716ce2d07c20f6471d4e2da0da0f9c7165419a83240f2bd0c5812f3f1d1c2eb579d8b061a9425a837d08bd5e6e18c978aaf33164c9ff57978b260c8c8bf57958b12483abc9c6ad14315e46205921d08115e3e3558d02a7ff07449ff578d8bba142abc5c2c90e1954c62b581552a614cde99b8718a90f1c4c1d89486ad4f1ab48e846d18396571a262c743098a1b42a2ac6f328a958f618a86970e9d5706189874eaa1b543498950ed8dea194c2f1869921da5a2a9ffd43f27fe52c2a97d689097e175a47cc8f91c2550b603f805501ce50b2106c1ef04b200e410654498e26142a2d4c5a92b81426e18a80910aee426c1314cf78dea1bdc67b53bb8e225a9c37852bb8d3a5b7277bc41b2576137c098804f008e4f2a6a5c5e30e8258f424c4cf58d1a1a1c678c29f0d7928669d686cc93fb1ab49dd451f93fa147c50c49fd93fa148c2978cf093fb27f428a89fe94375124a978cf5143614846a547bb81061eea724cef71c92392aa86c5d72a1a176a89ac5e522695e2628581132b295e1e1258208af0b3df478081491bf50a860ff92c3060e0a840dd832eaf070ca4804479782aa0c3c0e5831920621e5cb2d578185ba1ba4393577f89ce1cf2a33d46710895df62f18df6aef7133c276804f072600b41a59594ae831a7cba0577989ae4b8a9d1c5e10db24e8c3445777a4fa1bacb2657758636462a957c46f255d5dce0cf81d6a26f134420d92ba8153179c93e86a52e82) (q (ReplayFast.packedGroup 6 0x306e60d8c2f18360c8c63e50458dea4e2a784c48f2ee13b8e267947099db1cec13f4c4794fe15c46234abf94fe15ac6224ab9957215dc2b88cec95732afc2b78ab895232a447848c7c9d5f033c06f81e09bb336fc6ec814d1dc537666df8dd89d5b05340a58de71bc610946f44dbda08a36f421384251d5936f6819842d1d5d0cae1958dbd084a10b46dd50459d6241142149034ab574bfc2ef458f8b1e20fa9f9c31903a64fccbc55577a99e4b52ab9c27924f609f2ab8d28f27d1550e15e900e80330064c165513803260726a8c0191aa153e600c94f8a2670064899550780325fb2a11c0192845153e00c854ea9fb0064bae549b80325da268ac0191a29521600c94849ffb00647fe5471803255caa27c0192eb545be00c916ea86f0064ba35405803258ca9fec0192dd54fe600c96e6a5af006496b4fcd80323f329e0c01928e14e0600c9512a2db00648b6534f803257fa9a5c0192bd94d2600c95bea6470064ae752e18032579296ec0192b554b6600c95baa5a30064abb52bd803253f295cc0192a0d406600c9018a533006496e51e38032478a945c01927811ffe00c87fea4af00649a5520180324c8a8ecc019269d455600c92bca2a7006496851258032495a857c01923b1425600c90ae81c70064071506b80324252018c0190061135600c84d49a9f00646a750618626072c1a0505d86264d227f9c8f325953d1e9c08aa5062a2f4279fc69b0d262fba784c30b061e2a92773d2990ab92af62b38abc9c7f08dc3444ddd8d52029c13e4db7989a196c6274db19982196c66149918e0246524c4c1cb13112616168897984960c0249cd5d922a5245e24991ee92231a8420d927d0d1617b491f4905a5c650e43758904921700640b192e1025660b2482c57d083649f4b3b855c920300646a8963b006123de37888f380324802477cb6b11d30abc58348c38256230a46cc8b12a865e9a465c2372e952326350912491870064a1b92e104823542460c1b1030a078245fc3750eb105b617e816c916b13dc95c48ab803204acade41438212513a08fc11f028515162f686a30d1e4284a4d432ba5b236da174c34506d50ac610e86a72769036e34c960481b310942a240d7908e5802064c30f2a61018e351868880c337740a68ee680bf36c40a68e4880bb0b2c98440238222008a012c5410841008e2a081588033009401180191216017448b866911dd017638b82eb0561009601282b1280a0baa012c90b00332324482801911560cac00c802501b2186406d86bd00ba193c488405d81ae0324031806100be60240f4964705d2017478486231e8d017606c80d7065e01740a684f5127238a2174c06300c2017c02e8e3f029a0ba2195c0d901920b0c19548ab81b2035c197861901b61af447488cb116a193c356831f20d50cae00c88e900c6017c02e88ab2b6624446e084090e061ab43278693066a5f7a012c8bf122d006645f89172b66193446482b101ae032439089050bc6009446c8019215a0784abd88c2804b244434980d901920b0c45588e900c6017c02e8311065623046e088710fce1254423840506be4fe200cd5b311920ac439080d901920b0c15880190d46009405588cf85b609fa012c6a301b6032457984c125160092464c8bf00462324477866b122d232645f89172b66018c02e840707020df420480c901b61304b2388ab11e6145c47b48c5a0d63fcc30f9060917f008c47788ab27fa1bf448886550e3222143f788c1117e236410e9741070214bc47948bf917e2412460c8e900be01741578dc1116122fe488802311de52a443e88470bc619449fc835f0bee1c5c30c806300ba19bc20348bda0ba3cb2454c0a70d5209fa444c6a72b4d21368aa967e8c931a642f1961285632134ad982b1119e222445f88a90c9223044bc88b48c93160492797c30c9225a445e835f118a2322454c84d111222fc4748901130a3cfc096858d116a4ffc45449858562213446789911201222642682b1119e21344748889063e22d2444c8890a2a2302444c06300be3cfca18858d11121d6c4c288c89323146c460498d8346075a4c2c655119525e647480d901ae0c7c1979652909b017c02e884d1b8525d61659570909b60c4ad982b101ae0324031805f00ba07a40f08585030a25d44bc9833130a5fa4af38f3f05ba263493b85d10416159c265840508121cf41af860d0c9a1a44272884d132160ce158983112ea145c4bc497581ae03240f081e90b0a60c4ad9806300ba25d479f92770ba21014204873d0c0e1a840124975b06214bc2918974b063035c0649831025a0782c18c05f00ba370ab29c05f2ca613d478c42b1856256cab29c06300c2017cb2948df8e1e1c9a158c8df11d260c433480d901ae0cbc48880db0d7a032416183c3063e018c030805d201240bc8128e131fba0ab4158874cb06344344615653aca63c9ab5fd6bf25855e3e2c085d6ac6b15acb1a5497a84a1bac971488980c6018444494970c9a5e3ac17c5e30c9e17f2c16c6ef1aa260ae1258306b053091497383050dda070cc13d08d259560962688d58aa931bc417f967a93271bb437486ef0c8e55244c958238d0e1a3414f967ab04343a4972581f86fa5bc2986c66b07021c8c39b873926194ece34a93b2a9f353e4a38581dab4a13a4899581b8bd607dc3084881884e22029a0cae90b2a) (ReplayFast.packedGroup 6 0x15dc5bb4a8998ae15dc5445845861e4e726aecd5d0a2a35cac21cf19029a384ac20cd230aee2b7a45acf9f1f3a39dc7cb8f99116a3ba2c1fc1bb211960f69619703065d60eea498ac4ae970594ba5855d0dde578aba5c1650abd0ac617582b09adb578c9844add8ca228a2568cad115b935961918b3c9a0f35942c88d6c98e32d043288b4295bb341c56e4bdb9a1a5d2c5584ab3adce29341888a4694eb2f6c53a831115652f6e189831517b5317e638852718bd60e60168021026160de38983b1306b133cbc454e18b52135caed94e0ae031364aca56b38dde5acaa90c2dd02564b620e1c1c3037e1432a5bd4b70ae215dc62a54b5a96a15d42b98aa68b731ccc2dc54c9a9922dd42b88a5095a315d42b98ad098770b74ba88c3a9a9f54846a754b7950215bc5434a83a96e31442bb8a82a96f15d42b98a80a76352dc2ba93b0add35ba4b808b82b06729742bb8b789a7f2be42bb8d3eb063167ca864cf3870e33ca6a6cd4d04f160b65b08523136d6076445908f287e0c7c2df9156b0131aa492d4d339a662b542b48aec9a6715dc2b58d32afdb179438984cf2d325f0c1bc94f8afd30de4befc2cd17cd5dde2d3950caed30454984575d8aee15ac629575b98920ed4bc44aeb95d615a4568574b862a2f62697c56b1a5d5d1e37d8742a50b0b2c0959284add715d42b98ad498bb31742b48c50add315d42b68a58adcf0c541898b04ad9346cc3a156938ae62ddab43c5370a562872b31cffd0c855346a6889b6acb7264c1da92d8aca7087430b563b9d5e1762ae7c3772de15706ad28130ab5b2934599815516a155d6188830b160555b61c396f099e719343529693024e33caaa3d1410bbe12e48455503971214545ca54d18a5e14dc5af54b796de15dc52953b18ae62942999c3811fe5490635395ac857f042415f51e38c9a4fd289bc3092129426e06680e10981196632c871726991966330865917613fce32692689b6f15ac2bb8d3099e71934afa83090c1e1bac372913299af149c28a8d2499a7334c2b6856f16dd334e6798b82999f333c66b851519a528ee4d481cb03a228ea6d8c1bb23893536a5b827a9a3f044c84a4d0f8bd25f325f0cbe12d923532686c311062629ca625d50318960c3c18a8bc69a1300bc01082229a0f15dc68f4ac5a9a235da2d4c4d70b51287e50f8651158905a6268857b02d204542af4cf98ace15cc5b94cf38ada15cc5ba4cc18196551a65fc5350a3626f254bc313152d32f626886f099775a5c0184cb9870601042054cb7ad2e478a5f3c12f17cd32d62d981bd0abd313654b85951531312e189950298935a641c997c2988f120cbb84c458a5e271a621cba70a6a271a620c11502dd30be6178d6f0a4628f2617c5350a3628b25f7c52f17092fb634e909a97d735cc2918a4097cf04a40184be58af2177c2ed85a320d52f8e2b5933297c3148c28a8a1c8a8f0c4c2a34bd19722148c4e14bbb8b0e44da562d57517452b0e189968695831364a384abf822a04c255ec4d5117d2a9620c924094ff0c5c9d14a69883e54b249bc6c90d7e53a2199c9372b760ccc65e8db119821a4c5528df10de6464443e8a691e8e2f44a2a96872dba15dc2b58cb7197632d465c812f14fe0c5c961824b2dd24fe253fd19110f6423c8e89459157929a653f831725890cce99295bb066624dc55f9191110a1fbc5348ac52962072c5044a69a32222143f7831f0eb616348e886ab10fe21f437986930d5a2b0c39985632abe0abc5dd8ac129564b545f18a690aee106c5f04be3825e37c47f94ac1958229a42b58be695832b042b5961b1a0d2eee39993b115825a1c5af4ac3923657045348ac1ac362b0a55fcd0f15820c4c992831f2322474444286ab0d5a1fbc686955f2c360abc5f54a7fa32221ec84791d128b21aacb0d8cbe926f56ec6f882cb14fe058c49b4a7f825a4c94add8b67066629fc65b852f13d529fe8c8887b211e37c495f86ab14fe342467c856712ea3cfc5f7831128a929fe43d908f257e1aac44287ef058a29fc683961b17ce0c449c54a7f90f6423c1628693257e1aaca1f887d103e37c42ca8a7f1322159c5af4a7f85961ccc188897517c62fb45f284cb0bda1c4c27286f106ce13645f086a10d12092c4554975859604ac973815f1fe524de4ba93090386242a199d5bb189a31246db8c2f0d260ccc6218c2f14fe0c4c8c894551106311c55f85770eae04bc620893717765e9c35586ad19e524de49b8c4b23a25ba418b93fc988729fc1898c4d0d26573c6214333825a56ec19982cb2ada2912461c163059625d446181c326110cceadd8c4d189236dc3498c450df630bc1888bbb18960ccc99b4c4b8d561ab4b0d8c4a85e70c3c19195fd0b220554179889cab0b455cac2917eaa1b133c2c0950cac67160c2ef4cff883e1a1a67eccfd0b22165467f450789ae4c44adb92a30a1a141c1da8398ac27029c2c58198abdb0c8c847918322561634af6965aa8271644a095601826e165443b55ffa25e1f642c695ed82a241d29cec1550ad64e72af2c749215131166229454ab9f15d4a2a4abd8d562af2adfc7db22ba5a54adec151046e5dda679cc4b2fb6310255eccb52fb632fa55dcabd19e62aeaaddcc1b06524c9433a95b385d640b29c5c2af2abd3116621856718893cfe79f96631a1d33ce2ba856b19e531f635c86bb01c5))))) (q (q (q (ReplayFast.packedGroup 6 0x17ccc4a90f10d79350620c926c9a0f0dc41d484069827387c7d081491e452fe660986970d2a1a4c5fc4c139a0e304c34e8d409a0f1a6434d8bfa958b2b14683864f29252b16683864f158927564ea98d78d2e1a6c52058d5a50e142ac69c2cf02813126be1834b1891634620c923ab19f4944c6253398bde5f7c99c587b85b261ea4c9c3b513254dae027936a9c1b38341f083e7202d383670683d91c11633624284beb1970b6cba054d1a9a22db2887c713221e5e22c64c2d7025204bc77158c7869643f271acfbd07a23ee24b1ce3507d60f7c1f28e30827304e44b18e32b18b17b4c6058c3971614b44e458c1912a2b0401858bf87324fa497258a9a7c633d2723cb0731521a745ae4e359c6a0f841ec8e469c6b38d41f39072b17b220c8c858bbb17612742518b7ab1772e9c24f8b74b17313b439d8614b16f62dc4e48531138162de29b8533175162d630998b38bd617a445558b18b262d92c57c4830985342e68b8cef0942342ac56c5890b160e3ac3cd879139162ae5b689b70a6a2d92c54cb5d160e2db452785772e330c54a2a49fb941227ec2508a0287130e2425d560186460b24b0048038976200a51ed719147a127c50958a783fe18d4b0f589fb13e37eac52c33316d928de5178595146d628e1bc8be6ae3312742518a169fef05347804eb1ae3246f40738eb09bff37fc70183e11fed37fe1f383d91bfd628689c9894b13f3f841e88fe4ae8b5d14344589da1d218cc972589b937a26ec28889c0b13326dc5b0851716bd625e43795bab12b1a24345808d11e554c646f8670872b013cc1c8394a857013c1ca542981ce03bc73b515981d2456212acfc71d1209547ec5419861e54c2a04c0ef03b538ce09c8e32a07312142ed5035a856387a6a7c6eb0dce353a70ac4d309d90f7681a83dd07d20f6c70a43dd9c3e0f7481c4e45a8325024a148e1a9007200c7225555870e12ea99ec45324b517c6aaa933c8bdf17bc2f88be6b0f32cc409b8b96b0ef15d42b38aeeaebb12746a4533d9ade165499e5409a8120f1470a518181c2460297bc10b0981414602690d4a087410c7f5861f20a140d68258e1b07c640d25e4d2f7043a2f228a9c3672755354e2c09647099e1c4490783f12f112b7e6a9856b15bd36de6db8ad295d315bc2b4857715d13476536857717e132668a9976a97eb2fd42bb856914dd2fd6535856b17e92a6664c85770ad22a6264ccc950ad62a4a553cd1d198e15ac5534a9d993215dc54e4cd194ae159c5294aa9955215ac6684acf8ad615a4567558794b215ac5cc4c69aeba2a042b48a8498bb561c62e4a87950e15ac6344a7b94f661da531ca6330f1624e1919458a713022c0439388a757211c40f93aab123022c043827cb11b15d4c464d1d8aee15a45564d198af625a21c5c6ed059e0b3430a8377071600c2484d1231211146e68e851b1a31623e0798068b11b159c556588b8ad63372c44c31717a9621e1688241310b0c1cb819766a533573c84a9298b0a716044b4496f92de4bacc2996a8b1070c4c1888996b1031c5cab2587f809a44e2a79c6a506ee53cac3ed2d905b92f5e0e68bd6b0f7179499c587583962ad2c25c2192b05050e45481431bb960bea90980d842a22aa8a2d14503fe4b0abadc4a317ed5d6637496b307524b62a4cc713099e5d6a640d3850d4e32029a4d26122a9267e2ba899e99c30c4c1888a6c990304ac9a44a7b86260c2c53d4a6386260c445314af5b0962b3255acab503a62bd24f9c129025e32024d3c9a7293227cc6705723877a0d54276527381ce49ca687c5e51a1d0cce38b833292eb37c44ba53f386164fcab71c7172b75242e79b890aad7703e4c06519b81ce466a926c0f72499495607b9254a55f03bc9575299ab9e4a62a8fc6672a3d05b60dd816cad431a4cc1751178cd6445a93bc10b24ed573e2f495ce8aa302042a84d5f8de6357ab1fc2fd2d755736bac86888f8b03b43e2516580aa4592a82c7112ef53bde2be8ef6887b15dc21e549b80ae57328dfc289237d49ce01d9272873b00e41ce518587a246129fec0f52e45344e0d18d1280230a3c00853f9aa0a4fe29f6c6a32dc54e0634c963e8e9b0a443a6524d88de493292ac1a32d4132069c2949a97ab54149fe4af1aa0a4e02558d2dd2a41269e55889a703a62bc25e4c04f24a92a5e9f68a9730e927964f28bd5061a32024f2c31106162f224ccc9e506260c2c4cc499b93360c544e5587994fa0c545dc587798320c3c53e49e593360c3c4f24c87955e0c3c6435875a7da320ac39cbd5062a2aa2c38d871154e0c545e9587186220c4c535586fb0de31fc1878aa6b0df0c4c1858a92b0c31c4c376986125b10d761da835cb0db43fc0278396b0d71bc487f84e92c0561a618f902cb0cf616c9895865899e5a640949470b0c714ac29b8a20b0c30ed43255373a6e6135ca38585fa6d651c2c2ec56b23292996532856b17955c0601683b52e01616e1b88be6b0b313b4c2bc4d317cd3226c2b8a9d06263222c2bc30b061e2ac2c2accbf1745614e09484d3212934a66b7856f1a5161460b19308b09f15ac6365531899a1654a98584daa762c2aacfc3090c9a264c1d592d89a5f567c3784aeb95d615dc697499f8ae6267ac24c4d70b3e52f2c20d84130922942c25c565159d61262b48a56b08315dc2b58b72add75bacc20584794b6) (ReplayFast.packedGroup 6 0xb96172872f27625324c2397c306be372cc19845db06e5262172d1b30df6312c37984ef15d62fe4851937f0e6a222c2c686ab0fde080c3f08c711952089458e8b0112362cba112c6ab0c9a13bc16482e505ce089430e813308ba56642978b86995346cc37d8c4b19522c745958b010eaa2cba654d15d059257b417282e72b5a187422e814b2b8d31c63268b4118e2197c2f694a52dc52bae37d9191232a21f457594c32fc12f8665493b118962f82654d7932b052f869fa864d29c251525e8c3192b060b3c61f8329028a0bac6544aeb96261a745bb4319a8ba2f84625945d0df6560c1668bcf17a20c64575545dab060b3c166974131424a2c5224be198962fe49d88be128a92f466258bf917a1325ea2e8c9697a31bec8ca86f317a2196c5a28b2f14be4e745cf4ca9b0f23c62633cae719520bcc633591787025d02a9ec0cb2a7909460458250b22b1a8cc6759138c5a50c2128c309010e09429cdc0c701a60b0c9cd5911a2821022bddc08b010e031c06997bab21f534c9e648dda7424254ba0425184a22372a7fc0cb29fd643684d9282a8fb3564a3e8508b21732fc4e48b970a3a2ea2c84ca6116fa024458c5907862652ca61dc2eb187564165da8bb30cae2db2c81c2cb3109612e166984ab203149c4dd588d938214bc5c14d37947a1a5469b5559b11a55623ecc30b0fb163665a9852716992bbec6c8aef1759317e62f9194a6f31c041649378995f32bc651c52719455ec6185831314952bbe34a97b095af6404577856915ad64062bb856b1a6963fe33396acb1fb448cc2d9306b13b199cc4e5589899656225e4c2eb179163ee3758686afb35f64ba0464986ce1922c7cc6990d263162c7bc2dd042a2f9ac7ac1d10fb1636634c97b0b1434e84bc954e1a9c22c5c34e8b7a997f32fc5c78523138162362b2856f16e53346668856b0aea2e02a69d14129a6435aa6acbdd29aa465260bd75131412ff6c468bfd0d2a305aa70c6970d2a2c22283c7130afe53841d88506adc3636455b830f191d29beb708a6eb1e703342614c07855e301a436c69710d963c61229884909321243a74cfb99f65e4277cc2a51df163be0638074b1db5a3409c58e784863552c6dc35f26256366189830b1545635e16b986ab19b1a2434585f30841623634e86971a916186c3098cea90b00c4a4281130a11613e16592e703165b2ac11d3ed008e5b2a6c1c1cb142928f66c186991a7527ee51e89faaddb56f4abc98cd297d2a6654c9087154d58262f3869f27422ac416e834d069e1ba4c1155bdaa5e037cbdf54cf808e04c255ec12f157a2f9a77cd48f2be2156a67fd895011623cc67f803099cf04a4097803121fe6162600d123179f63645f349d583a6275256fc6d90bfd2aa62498cf494db312c5548a6d2dda2b7c2ba856715d929b653685750ad63002545d84f15152f365e686930d362f3a658d5c52b7a421a5e6cbcd0d2e32c262fc6fd0e02317a537cd830d2e303a18ccaa717ea34cc54c8c6906321d52536ca6d0ace29ba552cdf1025e2f9c3508aa494ef072c0bf4a7194ee0744b7049d5839629c24e9c9d313a92f765ee86970d3633a25eecbdd0d262f62661c6990e692bde6128ef882d3533c0b449f999ce27e40e98af697bf639c6618bdea0e71bd4b044cc3b1ce41ca4fcc9f919ce2ada627ccc3189e60445634c2986220abcbd3919f2abe1ab461456ed8d2e0abc42e919f2dd9604e185885d0e6a1f9c3f094ae9dd715cc6184d6d8b1a1aaca4b490b82c635b448541bfa5464c240df830290db0c44436418dabc606349844de1814e0dbcc09425f8aee024412f4dc59bc2053c0a58dc49bc337840a68eeaad671ba41d896b28583043416055039866308428a8c3e97c32f8432d9502939f540c4e74a83950652d20a4c1491e5d48561cc92150d0d5f3e9168138a3cf475c2b591e7063e0c8cbe758778af263aa4d6d8db13595f262c391baadc31a6c3498c10a9a712e42ef54bfb00607842ef549d825e638233bc5f50ced0b06aec82c0a92b525482983d51c41274ec6b869313a552561f083c71c4543c62f697c926861a3263fd5ed10f530c66188323063e31fa618cc1d063630c283bd10128f529de349869b14ed3cdea4e84668cef23cc33b808b31290ece1d98cf49e534a1c878954c9aa33cdc6a8855a9dbf3ca42a18ede9fdb058c2bf84dd083e157a791c0e12929362e26c94be9a87187430d8fec9907350cb708d8a986b17ccbab8d408cef23cc340867701a63c8a610cc35064630846415073862629e2838d4d320ee41cc1e69070a0ef0f641e39076adc31a4c34c8d489aab5b8413c4ae1b0ee35542b58ae09553623455458eb8b3e1e1a841cc3f0a5630ce619831b063e307a685d0831a1563a6ba0869f2646608ac39c7390e4d52ae2bc94aa99c33384c395581ab024dfa50ec6f50dee2872c73c31506222ada673c1cd0396339ac72c6931131350e34a86931a85638e2fc89a6b1c31354c3358df8b6a1762c6ec14b1e31636e51f81d113f1620e3a38726942b285434a869914812a0e18f8a829a5b15c469657938dda1bbcbf498b8a4b70b2c96c97572f2517fe37a85fe9337620c4cd4aa586ea2a9492d49f18b2227c24faca3b13e9636620f8168af271bb46a092d89a4734ec2938d22958b2b142f85493829e3e827b2c1ad1ec949b638197929e47)) (q (ReplayFast.packedGroup 6 0x2a6a615c2eb31ed308ec818bf585d65b7a5e7ce910c463b125e2d05f0c463fc256accb1284a1f843559796951f1c0438c887b211e2a3c56a96ee95c730ac61186930df6617256fcbc72d4a2b562f6845c959b475c55695fd14f92b2e95f8d6d287d2b26a788c2123a12b06122983c954f092c5784a9d8496621254cc7f1238506be8c888830eae474468186cd29de0c940d7859701f2430a543d42729324f12542ca870ae22a12541d19110f6423c19195fd173d2446a2a86931505241612292c512222412549d5870ae2535a542c56515092a0e639853513c52a068c8887d298651543498bc494d71344506d42525c6242635595ae88bb464443e87db272a5a543558433846e4c82178c5f70866428c54986a30bee11740bb820b08661bec541919110fa21ec3ed908f1212427c36f93a314d608dcc3782f1192e2b7a484c7310bee05dc5498215041610cc22e8a9915be2b3c56489090df628348c886a3213e21ec8478a6b179e34b45404a998bee2bba549c5f70866428c2fb843308ba2a4a506c177041651548c48a0c95272944a648b092fc65c62544c2452c361aecc1e44338866196c22e8c42886711742198a8902ee1c5c10586fb2322371c43d908f14d6079417589990a6a0ca46438af706165ebc7ca4a898d461c5c0bb820b0d322b7c2b191fe94ff164c5714a6b8d460b2c963824514fd117654490a3151205dc1058a6b0d461bec8c88a83152621f443d888523a21f6c84787ef0d562a7422e9189213e36dc9d1961b046e2a6254eca890d2663e456a8ccb1b0652c2549c17714d6085410d857915121a8c54191d10eb61aac2c6945b19fd11760bb820b0df6515484f986f0bc21172541c21b062e5afc6184a6b82ee082c5fc8a8930e22b7c37d919110fa211c5358a83154e2fd46998c69063e1d52541c20b281a1802535d4b514d65bac54187549503464443d908f0bc21c5c5408acd15260c8c9ca912b27461aac2ca81ff2d8e2b2a544c6991512196c3288c7f2b922d62544c43302ee086c9cd82150d32082c54498e106660d8c300884b31792a260bb821b0d32082c37d91911b8e21f42f088470c020d9c9d88adf26320b2c12296bf2e06609a219c17729762a2434c820b0df6464443e88470c020d7c983804d05b644e4c818c4b08652a2634c81770416464443e88470c020d9c670939888670ca434c8adf0e3215dc43e91d7108e3aac219860088bb0b2c12292e72dae5c0c016816a863300b456042bbadbe640a0bbcaeb02ee2ddc112c3190576089465f431995d605dc644982317b50aee0bb8aeb308e2bac0bb822505765e1c38b845d0de61454a2a8309264a2e14ab28319184e56043559737293924be16896e288bb1bcc42e889d0fce5154631955f257e1b146b942e5881a08dc34642bb8d2a08940bb8aeb17d50896bd8817715d61c5c61d956505760894a6387172aca2bac0bb8a9d151211745d696411a7d0aee38b832915d605dc61382e5125e0aecb7b4c3b95d61c5c0bb8ad1044a2f6c61d9454844b2bac0bb982319120894a2a4c3b86120b941658c3aaf632bac5775797914a4afabc3caeb02ee2d52a57c36709c950361af940ca7334ec4569417782ee1c5c9cc95652f614e660bb8a4d061e5b9cc118b32a0d3150485f4a4b846e41a20bbca4b02ee428e32d8b7a82ef292c8518b210e022d2c38c88850fde21f43ed8a510e2e5154a5881772aca457459b50a394962c843808b4b0e322bac3488bf9110a1fbc43e87db304652bc59b4a4b8d32292c32d865118fd348e0ff96c298ff348c63f8b589a4715dc52f4c7f965e297c489890f039d292e38b8ad3276215dc2b48a4914ae55943808a4b18fe1c62569c69928a9073e3799811063e42c40e481cf27da428c144847f273128f63498a3c941b34e42b88ad293431a4c691499f933e28344d04d1d8e8213c424c4a6b9a3a15cc2ba8a6aad7f0874b5f56e38bea5e1a6a8c57f1aa12bd65748af4a61b1a7cb714acf8aca2b3a640c21d190135062f98d40917f134c45f5117a22e4c3269ec30f1a791b6e18586daab5b1c14bcb4ac180522b02461cdf1118511de0d484768f8b00cc3e251a981ee46a249bc731126d2406ad689008a8b151495a56e381c26002b17c1152c5d5b5ea9697fb08415b26af185b295bf2b7c8ca56098d5a4ecaaf6cb130cb62c5a9d5c3670ae64eaaae6d88d0a6a6402ad6c089011a15729e7c2c32af24f3aaccc57316bd46660769198a07340e42ef54a7b09a2e2221bd3b3086e526635594a6a8bb3abc2d285d9090e5f4a9f6c6f30df64dfa9cec56f26013b9e20d94250afa54b467a849301be3b9a9b5c2452b99424eb6b92788f970a1c19a87caa1074fb402596ca99531c4c9e04a99953231a2638c41b284a33d4b8e84871ddd2bae5759385179262ccba68717024a3204096958330966204c5386e9251619cc638936b21252f265e4974098e3420c60d4bc98e2e2bac02786a7270a2f2497598e731452baec40974115d61c5c175960897c3618c5b54aebb1022baa5e8c37d2e812bae38b93a105ca5d041be85e718964bac8f1919110fa21ec3ed908f0df646ccb6486ab2642509411b8bd12d2a0bd45758a4897a32ce42958b3495d7055459342e597a22f8417242258de61cd43f0820311161bec5a08b2b14b64e7419196c51736428caf6858d0449) (q (ReplayFast.packedGroup 6 0xabc4da438d89aa0e34989428b891616c20f9c1f305161eea554c0cd01c2130c838807b10dd29fe2c88a7e89ab1a9c2f582170c290e36375838d09a92a9e97b8404922743ac48944b1896a160cbc79803096216d2550c38126252a7e58b926d16292a6e4f692d4951f195cb044a8b976a1a5c58c4a858bce5d12541c48928451dee356877a9503072c5724a698be629a4c784a7b8d46107c487845c94e329c45c18567173129c62b2956e94db3cdc25d4a098d261a6c58b49ffac6e2e1a258c6a1019e10542588eee8e1327fc50187091411299637a85730c91298e35691ca941b519cb50441988324a9a384c6f50d261c224e6d3ad2f4d2506356938c8e131c243568940932345f4b5049418b26472a49ecd0b1b0a5d7468b4913840e3552479cae911e524264ca856b137d21ce37a88728a37335c28d48f395ea2b3c6964851a79644b493e47c7ad9e0ba23aac24308b9151e045808704f512de120943488d3038415283b90c950dfe428889d1a39028e35081af0b16108c38b85f70eaa028c12780a727360bcc23484b5096e0ccc33a958b23ba14dc85e8199009a045447997d706fe151a234d39b20061064175982e8147028c0efc12d035d028e15e87550e2e17dc17580a3096a0ccc33a89cd2b162f84295953b201d028e38b8755273e1a840d785f7122624240ee81df0146305c2348c7d2d09028e2c580a328c111a638b81af05d61d549cf89131212077c0ee85f71a12082c15e86a10b1622ac89c8c1703da064463e84690cde1bec1af900f209640149dc909d0f8d24262fb8717035e1d549cf89130d4217640268c171212196c6228b88922f17b463e94a49227560c095925a9223090c6ee490f95521a1a3aac6a1035e1c5caf245fd883200c2179c0a70d42162c0a18ddd1152066411f82432506045416193a727b211a2178c2f30dd60bc22a3ce1f21263aca22ec57f2bb624021b7c41906de17cca9b444f889e3d9476e444f834a06a4790437f85b622a2179c41b2b250bc62c5841b284a50e40b1974b122d08c6553934a839f0fec27641af85e21c5c2fb81af0cb61944ac58b2f2d0a2d64487891314be0c4c1188b9f0ad6073c34d95ed05e62d141658a8885e7151c17981550b1a2e9c3ec84b5298108c618987170bee5a142f6865b165e562c9858acb15aa2e2444e8b450aea2414a6195ec835f1c5c17885f7046206bc61187170bda2fd493e41af846217b438b82f10d42464443e887b105e423c22781af0e920dfc39e98090ac6244422e8a9b2632321c566830f190a132c543445da8aa11743498cae86ff06bc22782310bda0bc42fb8c4b06fe11746558bcd28a906be227919110f6423c11885ed0e2e17dc2fe875514f606bc189830b257e50fc62686ab1a465b1a0d7c75514f62a8439987310bfa113c11885ed0e2e0bc42fb81af23a21d6c35596c303fe5b1cad48a97061e165455641af8b6e464443d908f0d42494438b85f7064632144a08943035e30cc49e86ab15926194be183752fbd24f62f686a124a25d0cb61973703fe04bcc709748835f464443e882f084614ac26581af0d561cfcab597428eab17f48c8887b211e08c42f682f10e2e17dc3aa845d16664afc18f943f1aae1aac2c681c72e865b0c0ff9749096a17623aac5fd089e464444287ef10fa1c5c19482310bda0bc421185f715022a148cb833923a21d6c0d182a90d565d0cb6181ff2e920f0c25a82eb2f6640a449e893f237d17f62279191110a1fbc43e86fb046217b417886a124a21bd42fb8c4b186a17f422e8bcd28aa29b48f38a652fbe1d6cc328c4d2b5215ac3aa8cac8bfb312c227919110fa1bec5318a81150a2a2c3aa8b00889f08c42f6871705e2509450686ab09a2135ca8191d084631c5c17886a1046217f43a490d113220b2c962824515823c8c90f868b052e113cbfb499184620bc438b85fd0e9243442b198092f4a1bec38c887b211e24445388a9b13221a4c5d38a83194529c62fe82f104621c5c3a497a521a2158c48886fb0e3221ec8478a71151d244653d89108bfb08c417885fd05962414c7845fd8df61c6443d908f15be17f45508a7106260c2c1628a9e94e32a848d996ef28b20c3c64545fd95be0bc41188a710e2e0ca42fb866f0bfa2a3e37d82f123662a3c8e88b590d261ab4c45919495bf0bc41188a710e2e0ca437d871910fa17dc3378a812b662a1653d91d706362b8a540c6f5186e30f460c8a7d0d2658d2538c7170d424bc477386eb0bea4b8c2c6875b1802540a118cab305e21c5c11887492376158c53197c911921bec2fb94d518be0c7c5388d5694c7298c540437f950a2a02118c7170bee08c4611837f0e2e17dc33783290bfa312c1bf82310df61c6444287ef10f6423c441875715022a2c8f38c2928b22f0a2fec2eb30d10dfe11887170df617dc33782f117ba2c7461182bd0e3221ec8478c4b065246548f38adf151e40542b5953319bd08c617885830e2e1a849788c710dd617cc2fa92e30b1a1d6c18b8231096a4c2c88d837f27f2540a118c2f10d421c5c2c18c710dd64b8c2c6875b25e25b942f983c10bc21bec38c887b211e21f442385f70cde0ccc118943f14c62a0439785fd06be4f2c01f8e3284630c5c17892f10d421c5c2c18c710dd659343cd8715046217dc3378b1d05d65af254dca7b06260c2c707831f2bfa) (ReplayFast.packedGroup 6 0x18bc325cb9324da2e52317d7e5117918b631691bb30d918b620285d7091e55322a2cf8d1cea3e247218f8a838b268c513405fa72e5dbcb2582db05ae1c8438f80ab0cd619a4194805f231a422c038840122820334067971d2e7a09340e28cc10a8a275c610851d15ed1516832989b0a8a3924741814b1f051516602851718050716b28963317ca1cecc66405f8652017cc3691bb0b06071202fd39700be0ca40e2d1b3313607946e2405fb072193402f928107825cccb1d405f865210140e2873d0d22017c4eb8c210a2e30ca02fc405096a52b424a976f2436279c15e84951b8a4984126805f153d071625a94ad092a0ca439d85790ba6172c62081c520d611648d98dc513cd116611f827c873b11642ef4269839626da09ccb0d169e0abc5ca40ab84d204b417580ab0e1e04e417580ab04d204b49e6964b05b60b5c38786650e424914316839d0c9618d431c862f1c5a151493584ba8a8b1c3c37893cd025a491471681ff2b4e1514856845903fe0a844f5464b873a04b43328a1b0b0a46ec38793cd025a49142c2864b1c5a3c242eb45458b0a1514347835925e915162c296510bae06141ac95e90a89192e62385852b4e04ac3878af325fe17b4378864b0d7219ec35d952f23d260f495593928c5b09a409682eb01561c3c16b8665248a1c849e682bd17c242b4bb8862d2cd638b2316c269073b04b4c4c4269a79a592c16d826901a6031c043808b2f760b0c478839d115d13867d683d71bc509a69e682db05ae0bac055870f04d21c8c39b87390e8e50cc31685ef19ce1bc465e802f09d253b40ff988509c2276a316c0ab05d61c3c09c44e1af9e258a134c2eb0156592c16d82d70e1e1c842708129025e3ff43788cbd30ae18b44ce8a9d04d25f2425d42698e1e04a40978ffd197a31049e686f130ae13a4bbf826903ca07b426986191c5a38348748639077237fc07080cf01be11ac1938edb2f920a14b5197610aa221d2134d50104d238b431c93f0933b0bac05582d70e4213843878129025e3ff4be486f109ce32f4b76462da79a18b454e81e518362a441948dc5133918b627397c92dd9138650d82eb01560b5c390989909c2199438783bd248a60e4316966126120454b4e95bd0bba5cd2316d3cd1c5a063431c862d07722b7cade418d8af206342ec96cd2bd113862708a1a97c303848e344e18cca1c3cc4c83bd09c12ede02f8bb689c34914c1c93cd06521384b7695bd0b420ee4a4a8be113ad1386c1c857909c25cd2055c2db0156034c06382c304a24e843384bf596222c345808b0527e62c0a5f0c5211841281e4849584873b148402f8b0c81630c7c82e40ab8156281c058958d2bae19c4175839d315a0b5c0969245071e1c7439e845310dd0e76c5682eb05ae592c0969245071e1c7439e90ad2c5a0e744db40b18156281c0584aa9abba037486240b195524f3433882eb05ae02c2554caa9025a0bac5798a1a84ef07fc14a8276955326dc15e964b073b2c1c3388b6b163e2d245b08d8d055e55420c0cb6b1692442c5b440ab85b6281c5f0818101550e563a3909883035634aeb867105d6592c1ca812909d621bcb038bf503020e7455484bb2506114c13f439d8e8e486a0c0d58d0ce2575c4379607072a13a4275804f140a0af40c08aa909765fc4119832f08461104aef92d52dfa37e4bb38ee107390606ac686712bae21bc24a835f0e8e447497985db0df21a44229858d24465bb499196f502a206025fac1e51d5e42f422991e897c3293c5b589b7163e2d245b48bdd8626072c18f910a979b4f6c210429786020a5cc1e4bc3932a15d44dd4ae58dea1bdc5c2439d9f223ee47c0839d1cfd28166c38d8d1761276e19485ab03ca33f460d8ae51faa415cc7190668e132ca409b8b8e877b160c8dd413982721c8a058d8ed140902ae50382eb05b602c438480ab02731d1c50d40aba79a19c4c1c83bd0272286c33887230dca42644ed8bc30e7615e45e6827f008e52b4c0b80aa979b57649e74bc3a13256f4b28858d092a2d9c5b5969116d1276ebb192610d4637cc9e7827e8e13281c05893cd05b60b5c33882eb260e1c2439c87470e3a339c2d5975f310e04e41948c1b19fa415c7ea906726da389a384d30701624f3416d82d70ce20bac39198090dce4c4c0f285ab0976281467e89da81634f34b2582db05ae19c41758709260e02c4373975f223a04e40f28cfd0b56276eb7e8ae48e134f343389839077a04e467b8f471e7e293c5b58b5f163e2d245b48575113102c615e93cd05b60b5c338812f26264c1c276858703ca16ac47980b1097628145838f4719fa1c244ed8ae59f5e3dec6f5936d1f81281e5038ae495eb4f9ca3d4ae981964a92572c2db0bce632c17593f50e3e2b94bf4838730d52b960278ae4830306042908ae9138d060652a8b7103022c32574c77b13892b9638f86032b81281e09682eb0d3e569c50d4a0592c638b438f975e94031c1cac249eb865252545db805f13ad279e4d789b52112271a4edc14f029636fc6e082591b552676500899d13b605544f348d996d62d2446c8b0693b7276c50189eb13ce63d44ce4709940a1c24503449d95ca127424f8c1095cb5d6c5fd4ae3890e1af256fc49323b52b567f0847b1fcd09ee96d91a104f52b3e3328724959b2c4c1578bac95935ed47de8fc50d8e3e42556c9c7135e)))) (q (q (ReplayFast.packedGroup 6 0x30fc0518c26980b494463e4c03a05613c48124c01863e2c7a4f1c5050a1a136c8fc49df859660f214bc2cb052d27764ef89dd0942278a5fdc5552c852ede5db8dc493ef27dc5fd83d7079e37a25fdcfb507d237925fad2d72de12f963d0878f0f461e14088967f02b213bc56fc5410b552b3e92583a52076188c7ef4acd82ea3aca4c9c0291326630219ec6930dea0abc188962b22fe4c043f385c106792b1638794f6956b4fd493480510d3e0864b2d98ce954f07fcb0f4a898bce517c12292cb2a5a634457892bd15125b62386c1370e1a21dc3ea858d0fd252242ed44438b0a4a842cf84430bad2a7e3878ace953b1a9c2f38d61048a5d049b5927d210525464a89774952308745754a87b0424032525c0ab0e49290e5668b5491df23bc1a04a41803663ba510c21f042e00c24fbce351bd91c265a493ff149d089e14282268d73044c87f91328cc71cdcaa9420d8cc608341754663829647dc78c420d80e20834845810731ba4f34c05964507f2457c75590292046390c812420d85b6083432686630e1e01c40e387230e6e1ce43a396ff03324f34020908b231a464c08a80cd020e09fc38492a303fe4f74acf983d255644fcbf786b88e13083432686630e1e1c8c0388737038e1d1cb7f918d04fe422c08380cf019a1ce40cc811500824f34184966324720ec41d582310f36330435cd065174e1c245fa95231e19083633189f70cd24f320f7c1ef041a5b4a331ca21038e4f348fb82db0082422c8c680c7019a033c08382330cc61ae452086e70e221c7c66089f720ca290c90e89ed316a5684562814b1e59290e0a58f2b1e063c349188f26948328849e680410cc61ae4096908b23ee1c8c1fc8a3b00bd198e0388a21038e463409282d7279a422c0668107019e08cc8fb90ab01d2464c02082db0e721d1c390871d2e3a27dc520954d080643fc0a5866325c23c0c7868f3104b207b48844a418332031c51d928725c2261489f84d711ed28ee285850d09ae441a510d6ff0e8e071c5109647279a0104845919329a6033c083857931bd2886b7f93cd038e1d1c8b585df0b021c7c1fc8a2100825704a18805e9443071c3a3916b0bbe16048a84a178e7609f413f829326d126a64d48a3b039a338a4fbc14f029638a48fb8f2e93d72ad40e6987519c927a69c885088a4b14944dd49e7981e07445ec49db9c3a150c6e949cf829605346f6499f89f24212270c4e107920f8c6f248498d2621224c8c9910e8126762be86a11dce31c236fc6df14964e8a492d23b261a4d0a42dc6a528c510de42e889310d2204c21b485787621c4cbc4474d89f6140c8754275ad3609d485d46638296053c77d91f71be9188643e887b105e423c54344c98c664d1a075c0eb2fd50ed68798b3485470ed44db82a316ca1324394851d0e222d82264c2a316ca198c5b084c911e21d3490284cf0e7213b433886212d2e575c1ba851f02263b8c16680308e9b26dc371c52916bd132626486650c9a2d245b48b6b0e061ab47d188d92afe430477e8b348c432d943a68b6a899319943268b6b16d21ab410e88d8876b62ac151c3b50546132228fcdc3136d0a8e1da82a30b0250ec3a3965116c2176cb468f9909ea596477443b590b22db4c1682a32d325f0c267871311e24f344db97891b860ed49058113203246cc7ca42a38a3e2d7c15184c98ce64d347d042a396d62da46cc943b221a2d84680864d163e1ab42648fa305464d1c7be8f990c4213c41bf86e31f3e0b7c91f8f948a3f215c28f8b6d10b31c3cc414857a87653423a6cb5d097612847ce46638a3a26da1d1d3f524d217dc7d192e50cc60e8c7cc4663a5ca1224934834d2c3e3e8c34f85e70bee3e84331874d03fe54423a6d2691f423e8c2f394a507020fbc7ce90dd0e99198e11a92150b5e3df41e18f9d0522187436184730d6e198c42c885e8e9b1b0c4e743a388fa3e841d18ddf2c9e3df48888f85247a217cb8983c3079e3e74083895a8747186c1eb83a30cc61b143618f851f3a450c3188f7d28521d321d1c61b08fa215c42d87fb0ece0e8c0048db91efa593c8a18ddf2c3a3e1243ac46d084a226a33dc5010f350bee17d931c88f71e043fd84f708f65c14492464b806e01a496980ef1efd16d680d8f1509e23c42259d3e72e3a51b435e405f8e4202ac16b805f0b6a12ca2a2c5451e223c4c7268e431e1d16d6020919326122afc35c85b48a8b052c2a244b3896616d62da989a8c5b14444de45b590ea19ea259c05f05ae1c84055862d0b0a57acb2885db0966578cc2885b48c5b0b5c02f82db0e421c7c055866b0cd219343168495096a608c3258a15133e266c50e89c5128325044e3464b815612d424a866b0cd219345778ae527622acc3258517170e25045c4464b964a2d3c18f864a8c5b063431648bd918257a243ac5170a3a2e0a33dcb8f0a522dfa02fc05f0256592c16b87210e3e02ac334867b211610041fc9141019a5c7411986b919820ca48d99065174a2e3cbf28fee8d731614a69467b8cf6626c4eb866b0cd21934ad385850d221ae4abd85df092a21d493689c490eb288450b8a41148627dc4f4830b14c91ae64eb81c7138a271c4da89b30616442a33dc3290cd619a433d868f03264f9caa691bb30da2a9a33dc6690cd6569c348867b06521a3e8d98dc48cf71614194864d0c5a12541fa92772366) (ReplayFast.packedGroup 6 0x13bc35989ed1fd64a3c2ab962311ff05d47a8463b9efa00cc083973082db025c7f28471020e12a440c88170ec2202c3b5816d1fb603fc08481051d123df46fd80332e6105b608380971fca0a1c14482831fba3fac7ec88ff1d12109c3128fc703f205b47ef80512d1e18ec6fd416d9ff248cc2a0854302e605b47a8463b819e031c1a583f300620eec87e863b2b4923fe08380fb01fa37ec078920b2f0912a608380971fca03942528427084a3a247ef80ff1fb60a24254463d812e3f947f3847100d63a2407d80ff01fa3f6c0e48dfb1efa025c7f2810701ca053c208c055103220543b08d13000601a20e4c107012e3f94b5d97171fd63fa4319971c80d7025c7f28fe708e2041c072807f00d63c0402b81ad10861dfc40a883d094a108c2138fe3217e1504279859c80d7025c7f28fe708e2041c07280cf019a031c0e48f7d020610446fd8fdb006601ac90b8767085a20747ef96bb09535c5c7f595151fd10cc66fd8033012e3f942388107084e485a0e4c07f012e3f947f38471039213bc1988d1300aa602c6fd4331820e025c7f280e50eba2054252842d084e3f7c7f190e907e637ec019972e83933f9c0d1807f012e3f94238810701ca0cc4421955d102a15042528423084e0722198c1c7012e176447f4107812e3f9406783c307ce0f641e683e51bf63f7c7f08fe9020a03ec081834b2a2a3f6c7448f7d07723fac36385c709de0a242548fe7020e068c842833109fa147e02b8f008953025c7f283e71bf604147ed83cd1fc20f947f483d91fbe54547f5828908e60f0c0818f7d0b8e03ec744807f0d8e0394065929d1e02015c0a5819f0952456c213839392c23f8a083c0971fca0f647ef83e71bf601141e68fe10696031c95e81031efa171c2ec810715ee3f72198c0971fca11c403f80e50952557421184270a82072685f8fe2820f032c06680c7257a0cc2080c34d0d060e4c7ec860b26363f1a04bc101020e3a246fd81c924f2025c7f581071bf6147c1f083eb07aa3f7c7f495151fc1147e0858f7d18d21d7c3b5875d0ff6025c7f581071bf60404744810b1efa04347ed80e5019618f428f8fe1190e322c1fd8fdf2c523f9c4b0919b141525860b981751ea204544b04c8b8ebe1dac3b08dfb00aa101c85a86831fb25fac8cd8ad502ea15547a84c87839226da642d4431ea131fe9b88c7184a6282e3418fd88a3f025c7f581070216033c0638353141643a41cc8ff521fa591431d95a516da147c27e98a522662baa505c75f0ed6025c7f581071bf6042c7be81011d1204347ed84b90d063f648cd81732df918f63af876b020e37ec0808e89021a3f6c7f18a0b1fc218f41f78fdf08524acca0a8625049e094c2fb8fc730fe3f6231ecfe314163f8404b8feb0c7a00b408b81192ae1282e3ae87fb012e3fac0838dfb00aa0404744807f02163df40868fdb08ea5894b3393fd09e218647ee923f1fcd18f67f187630f4a1d7c3b581c9020e37ec0858f7d02023a240868fdb019618f42db8e05240650245b58f5102e60abc0b592b325423fec7ef463d812e3fac083810b0c7a3df428f8b650a0216fc7f3463da68e13245b0863d0e52282a62fcf391ea10ace0a38f008393041c6fd810b029e3df204bcc5f1fbe04347ed8289020e37ec02a81011d1200cc03f810b1efa03941f097310eba025c7f3847f0346210a04bc0e5021a041c0808e8902163df462f8fdf1bf600cc1f0973103921d8c3d2875f0ed61d840a780551fb6033c06680971ea205d40ce92732336025404981d527c23f8c7ec8423049e0cd423e835926863f740268fe105f21a1433e913906a64c54842860e812f1d7c3b5875d18be3f7c0868fdb0512041c6fd805502023a24019807f02163df407282b327fa210c7ee819f1e02046c04b84291fc61554b10817102e6466c17e8fd8812f025c04a825302e64d4c7ec42b381960334063847d08f23f847f193d70aaa4b4488341c98eca1f343af876b0ec23f6c1448dfb00aa3f1c31291e504b210a40b9817505663f8c7a881c9022a4f84a21847f1fcd317e0868fdb0512041c6fd805502023a24019807f02163df40728c5f1fc211f41ea97310eba210c634c1a3033a067c7f38f511e02046c9374c5f9ff60fbc067834b21fa04347ed8289020e37ec0808e89006601fc0858f7d029e317c94e8f0118d211e47f18441216a167c25d4c69833e03948b24c5f820e37ec0858f7d029e13bc0868fdb051201540808e8900fe03940658fe70b7e11fc0d1915b2aba05cc0ba854128fa3d42622c7b32f0929c60b592b68e87606ca8e456d8dea1a4c44542f199a65ba42b682f114e115b65388c4519a615b4345c41b0d421ccc19187430d56525c345858d046e44ac8ce9694989b1c2c18f86ad280115b659f856d16711b868c897d5063621f444281c70fb61fbcb0983390552054437093c2988b2c8c2b68b288eab1a8c13f920d01421d524fac1c12bbd1d0e383873306461d0cadf889c93d71c3c39149ab93d626aa4d4c9a913e924461f3921688333114b0981150832179ca2f93a114422444018441986ee1062622c21d0285310eaec8d4c987b13442bd88bf2d2e2f5212ec697123654e412e4c3b9b4a5ad2614c6a7048a2a12611c16725312b062c894732932472a4bacac1258e0a944ba4c1982a21f6260bc44112b6488cb2a93d8981f)) (q (ReplayFast.packedGroup 6 0x502419a811bab1e3f72080c0c51bf6024c04b8fe5019604047ef811b1fee390c7f08501028d046e0808fdf02f2031c0678093019a046c7be92571fb603146fd8107012e3f94b3293710eba1d9c12987f1103a3f648658feb0d0608ac7f1410182f2031c0678093019a046c7be92571fb603146fd8107012e3f9411e966526e21d9c127825904a620747e38fd92196014489c8feb0c161a0c080825b88da3f8a11ec179018e033c04980cd02363df492b80c51bf6025c7f280cb1fee051c08985030a0213ec87f9133094e3f820bcc0c7019e024c066811b1efa495c7ed80c51bf601fc02a858d020e025c7f280e51b42108c213842f086210b47f18fdf069a2fec7a8823d1fd611cc14486c705d259943ae880910861adc0d3870322fe096c0bc889685d303146fd82ef1fed08f62118093012e3f942138fe3085a3f7c1a68bfb1ea259d41ac854d018e033c066811b1efa495c7ed80c51bf61a0c7ec828304a60ba411e87b90f890bbe06587b285d30bb41778ef91fb9046e0628dfb0066024c08380971fca171cb98814f0ebe1d8c3b3876b0f4a20747028f5102363f7c1748423084e1042174c107012e3f9407280cb012a12942368392823703146fd8033020e5cc43b3881d0ebe1dac04b8fe50b8e024c065923310ea0e4a062c093020e025c7f280e5019603ec0818e891efa171c08d8fdf085a03140b981751ea22584bb38fe30a8211b454c8ff8818b03ec74480971fca046c7ef842d018a3f840818f7d0b8e04147ed8093020e0394919876f0ee61e9440e84a5095a475406086cb1fd648ac7f4814b07f213242808f00823703147f081051fb6024c08380971fca033c1a583f30772267c08d8fe8818b03ec744807f02063df40828fdb0126025c7f280e5018e0ba47ef80450d66108c2138fe3069a0d64b3a8bfb0a823d440ba819d018a0564087811111ee3c04281971e818b11bc02d85c70f2a1e4c3c6881d018a1e7cb8582ad03b11ace04b8fe508de040c7be8093020e032c9268819102e45e4405876b04ae00241d084ef09ea0aca12bc0fb1d12040c7be80e50196025412b81730c7b05d42a0863baece3d42174c1031efa03ec7448107012e3f94072842d0076493440c881722f21fdc3b5962705d2025478084e302e64542253cfdb1f8e321c8d2862488b73d44208d6791fc5095e07280cb012a506c1c9423b89de58920b6c0fd1efa03fc7ed80fb1bf6025c7f28fe108de016c08380e5006e380403486190eba1d9c3b087f1103a05b43638feb247e3f740d09721045605ec7ec416d812e3f943fd972d09de03f47be80ff1fb611bc02d810701ca129c2558fe30b6e553c7a88081033a3f2cbf58a0a82371b2c5b54093812e3f947f385bd0125040608380971fca03947f4968f0d964c9a049cfe702da3f842088e8901263df408180eb06623f8a075c1031bf600cc31d80971fca11c4083921702123f6c0818dfb00fe016c04b8fe508e2041c07280cb085a1a0c7ef8fd9050603ac8b387bd0eee1df40d4845a81d7094c141805b04764c6c0f68fc7280a31a407581a9035a3d4408d8f00812718ec03f805b012e3f94238810701ca068c04991a91a2645ec3bb88150c7a459c2528dfb0846109c21681051fc63f7c7ed80450d963fa41ff8100812718ec04b8fe508e2041c0498dfb020a3f6c14382831fba3f6412b8819102e45e440586831fc60d2421396252656103c27b8f510a823c0417e817084af041c04b8fe501ca1294213817b8d063f8a049c1a30c761aac04b8fe508e2041c07280cf1b4200cc31e876d103220dc2528423084e10bc218842d1fc63f7c9f186830a823f64146859d0e0a4dfc12b817b012518f601981070ec25cc231dcfeb0c763f6c08281091efa016c08380971fca18f4359878910321ad408380cb22f26054b9284ef056518f66fd80331efa01fc04b8fe5020e344c3ae97308c7701fc02d80971fca11c408380e501960a24b5d8815108643d40d6845b9ea23c0408d8140882305b47f0805b1fce041c04b8fe501fe03f47ed8f7d08223f8c042845b1fd60a2436391a888b73f8c07e8f7d01fe3f6c07d8dfb00b6025c7f28fe708e2041c072863d1fbe18ec211809d08b612949ad8817050e0a0c4058fdd1fb257dcb3b8f508c7b11c401b8425242d18ee7f180fd1efa068c07f8fdb01f637ec04b8fe50c7a3f64141863b0ea518f60258fe301fe3f6c07d8dfb020e025c7f280c70c7a321c13581f9277a44e43058fe90d962dac1b988aa990f37ecb8d8fc68c7b025c7f2875d0ff618ec8e0441181fa3df40d180ff1fb6016c04b8fe508e2041c07284110ece1d8440e97eb2d76282a208c0fd1efa068c07f8fdb00b6025c7f28471020e039420896bb1fd61a0c7ec97eb190e45e431e4c8781fa3df407d8dfb020e221e00497308c7b041c04b8fe501fe3f6cb5d8feb01f637ec443863b8c325c72208c0fd1efa03ec6fd805b012e3f94238810701ca206440a9179190e344c20890f5001e5e147a883a109de1e6a0b6cfe70c7a05b47f1863b1d12321e07f8c868c773f9c31e816d1fc618ec6fd8105190f3f6c14482831417282c7f5463b812e3f942388c871fb6042431d4c87820e072440c8c698ec25a3a31dc16d1fc602fc04b8fe508e2041c0728f7d0c761d743b18767106a1e9440e84a50956108c85f85410b3a) (q (ReplayFast.packedGroup 6 0x3c0409b8a7c8097001c7ef8019008a04047be8225020e025c7f280e502e6012c08280fb1fb63a2421692330ede1dcc3d2881d23aa3faca1e8fdd066a171c0ec404b80963d440b980071fbe006402281011efa089408380971fca03946fd81790c9600dc93a875d0ec65854744878d0f4a03fc0eb8fdb0b6e0cd4a7f8fdd0a8247840ac806f82223c02025c173000e3f7c00c804502023df411286ed0dd21bbc08380971fca0394066804b1bf605e402a864b24ea1d8474480ff02da026c04e8fdb2a924f5c7ec8fe308da5faa025c173000e3f7c00c804502023df411286ed0dd2041c04b8fe501ca032c08280fb1fb63a2401d842d2466012c3b787710ee61e943e6881d23aa3faca1e8fdd066a0a1c0ec82b70936047c28f87ac80cb05d49528f50800f01946fd80fb1d1204147ed8019008a04047be8225020e025c7f280e50196171c037817302ea25847a88fe300965bec236919905da0bfc000800704723f62037c06f00ca37ec07d8e89003201140808f7d044a025c7f2922b0f4e20740d581a706960d347f08fe3084e49320d5c0971fca01bc0808f7d00320114112922b0f421dac2e380651bf603ec74481051fb6039492380950356109c1a68fe2844b06840cf8fdd03f7478478041a781f63a2400c86e90dde031c01c8fc7022e5782037c1011efa011400c86ed0dd2032c0a5811f1e0101960808f7d008a006437480971fca033c065806500aa05e40378f01033e171c0e48fe106960ee41f8872902361d743b187670f4a2074901817304563f8c4b08e89034e11340fd89c9044a26e2115c0971fca0394042846d0952210a0e4c4f5255d069e00c8117286d05e6080804500321bb437480cb023e5e12080c04500321bb437480cb020637ec08081791fbe031c06780cd24ae3f6c06591551d12040c6fd80190dd21bbc08380971fca59943ae87b9034e109c7f1834d022e013c0189133040a3f1c98d8fd88357006406680c7049e09641298fc71fb207ec02892bd0499069e08396650ebe1dac00c80cd26e2189412782531f8e3f640fd82cb049905e606380cf019a495c7ed80cb22aa3a240818dfb00321ba43778107012e3f94072842d02f24dc412782591f8e045c026913324420d0c2fb941682f3032c0818dfb008a006437686e90203047c7fb40938a820722025c0190dda1ba437780cd049e094c0d340458032025c7f284ef008a3f7c02581011bf64b4c3ae87630ece1fec3c087f10f4a2074b968fe10a023c04049967f1fba3d440d5812102f23df4b6685410aaa07267fc8fe282f3171c901887502e6510c7f14101809601147ef84ef0032041c04b8fe501ca032c08280fb020604047ed8e891efa3f8403f842d0a023c042e38057033e46fc7f581790eda1dbc3c287a52cfe5dcc7a88173254905e600c86e9012e3f94919929b02e605d41298f511fb258fc837404b8096040c7be81011fc214040a58f00820301147ef80fb1d1200ec04b8fe5085a13bcb9687fd10161dac12b404b89de01147ef80971fca37ec0258fe1006e0d148c2404b8a023fda022c4ef012e3f9402580c3018211cc237846d1fd63f847f195150a023c0408080451bf63fdc0bc40459fba0d2c00c8107018e01141f992bd183505e67f480190dda1ba43778107012e3f9407280cf019603340638dfb02f23df48aa92571d123f6c01986cb2cde1f24088824f04a63d440d3d5491fb105e66fd80971fca171c08d875d0ec61e043d2888d2cfe480c0878f431ea1046e6fd81072361040604b8fe5009611cca1e8fea818b47ec7be404bab1e012a049c4ef003259fc98f8f5080df006408e926e8097033c06680c71fba012c744806f1efa040c92b8fdb050e024c0d381ab1ea24a8c78040939bf600cc03f810701ca46f2037cfdd00de37ec0828fdb066a0a1c0d0804b1d12025c7f280cb0b8e024c0a587b31e01024e03f88b722b101be0d0804b1d1201fc2778019020e025c7f280e500aa00cc2e3814f006a5cc43ae87630f02210c3d2828d063a381490193571ea205cc78082ff2551012e04b8fe501f603fc07e8dfb1fb63df419a81a100dd00d62e3814f239a5cc200cc107012e3f940728093018a37ec0808e8901fe03f47ed8f7d0b8e053c00c811b006a012cb988fdd0ec60cd40d0966c823711cc237846d1fd63f847f184f909fe19fa025c01902023a240bc8fdf009603146fd80fd1efa053c04b8fe50b8e03fc7ed8093020e039401a97312e121d9c36386cb103a3fac7f484a5247e108c9b1862a806b006427781791fbe040474480fd1efa03146fd8093012e3f940638005006a3f1c08d8fe1255e3c0428184fb0d71046e00c84ef02023a2407e8f7d018a37ec049810701ca1404780819f2cdd00660808e8901fa3df404b8fe501fe3f6c065811b1fc200647f5828908c60aca00cc1011d1203146fd80fd1efa053c08391b1012e3f9408d8fe108de040474481791fbe012c0628dfb01fa3df40a785c701fe3f6c049810701ca1d8c3b387a5103a5c5c7f480192e763f7200cc0cf0196031cabc921f0c5647142a98018823705e47ef80c51bf6040474480fd1efa053c04b8fe501fe3f6c08380cf06960ee41f88fe90d9603c43b287cd0572046a0bcc0c51bf6040474480fd1efa053c04b8fe50b8e03fc7ed8093020e05b432587630ece1e9440e81c90182) (ReplayFast.packedGroup 6 0x2647f0924f09de0f0c7f284e300720004bb08e8901fe3f7c1ff8dfb1d4620a429d85c70b7a3df47f38179836e078a07fd72d007610b43e34099a49e0f0c7f284e3007200041fc83f11bf63f7c9839795006e4b4c85f97610ebe3f8c6de87f502f1024e7f4809d1fca00e40d381ab0702024c0ec83f3013203fc1d781db0b8e16f47be95a31fcd076e51c8a3f0cb630ba07fcfe900725e4467d80ff01be3f9c0a384f31e01026686e809919f62a6a0ecc09d1fca00e47f081d5141e289c2508a2c83ab13c427a8fe72cb23c02049c09d034e06ac1c080932a365914b428fe8812702740d3809303573f9401c8fdf08164c1c20190bf1fc6109450985c70b7a3df47f381b7091e16b4bca96aa834f493c9858098817f43a47f1409d8002027405f8fdf034e3f8c1a381ab08ae12f47f38fe109c600e41e384f12daa2d84a4f8f7c835702fc0d38fe303564c1c04c41ab87863f7c1a384e3007213bc90781971d1200ec214836b0fe61fe43fd87672c4a59947f081a987ee37ea0d3c09d02f700040804099807216ac04c411fae3e3f9a05fc09d000202fc080c481098102fe05f83fd1bf60f0c04e80012d023f842718fe302023f9c24284c082030d2401c84f12daa05b47be80ebaec63a2205fc4bb013b027405f8fe1267a120c45f8fdf0eb24c1c37386ef099e1c9c62390b3078237eca3f80eb22060402075c6e70e4e133c780811f01d63df20bcc34706d5047e87081019fce35f4051983a817f22fc21184e3007204047be811f1fbe1d6498383c7068a133cb6a80bf1fce12bc2d6819b037a07047a88f01022213d409d87830f161fd44158369014614f208fc1011efa138c01c845508823a247f18349023e42dc6fd83d502da5b5427789f51fcd05b61ea8104823f11047f181011efa108c27180011e02047c1e98fe907aa431c6fd411f89ea0d2401c96d52c4a45a47f388010a8212142d890f7037a046eb3f8f508203027499e8100820f13d4082d1d32cc9040601c8fdf0eb24c1c26790e12d9a582c7f38f511e0213cc87c9628817f48b47f083c716c213d42788f011fce0704ab1409d8e6e138c000809d1efa02fc85b837b088237ec7f18101315e3f82080c03900020f541a496d5219a3f9a05fc58700723f7cafd8759260e1b9c37586ef099e04640a28f01017e03ac6fd804108020fdc5fa8fe90e523f8432384f501ff28ac07dcadd145d03ae1e1842309c600dcb98875d0ebe1e043fa836b0026223427985ab1fcd02fe01c96f9188e3f84029965e813b2bd492780392616438404cca251fcd00e601c8f7d013237ec8fd8ff6813300e404bd1411ef9024e000970680d701e46fd406580820062025c47308e23fac9a78fe6807300040a78023a11637ea00cc00121ad001e03c80018196012c0008e8901f631140008e8901f637ec02a80ff1fb6001c7f3804b1efa068c04b8fe50b82008c2388019020e039406580651fb200e412791b10f961d743b187671fba1e9440e82fb03b61e247a882ad21e9019602a81a308e25fac3b091b08073000474480fb1bf6015407f8fdb000e3f9c0258f7d0346025c7f285c108e2006437686e90dde03940668205049a552417c8f511fba020419a96708003001c7f3804b1efa025c7f285c108e2041c072807f00ca129440b881510361dac3d2806b24aa025400080390066344c7e38dfb22223f6c155809880d7012c7be8023019605cc0ba863a80cb025c7f2842d1fbe008c04b8fe5019e108c21393e31fc5012e01180071fce0064b668f5103520b6406580cd019e4554744807f020637ec01981091fb6025c7f280071fce11c40838fc72d1e3ac412c875f05120a0c3b58feb1fb222040bd4023800e006437780971fca1504011804b1ea2156c39d857d00ca3a240ba8f7d02123f6c035804d009e3f1c13f8fdf04b210b4584406b80321504011804b000e41d40b986ed0dd25702032c00700321bbc2a0804b0ac2031c023841f25b1012e00c802302e62ba2011c0971fca001c7f385bd00ca3df408180231d12001c7f3804b017e01ac1988fe101d63f8a025c0971fca041c0038fe708e2008c74480651efa040c6fd809300321674277804b1e020474a20409398d220da032c0971fca001c7f384710032039406585c10346634c780804b0b3a20f43d3814b03ad012e00384f31fcd011621695672465008e00c80cb31a6025c7f280071fce03f47be85c101f6039478097852ee61e8c3b0811a800f006408380971fca039402281011efa08940038fdf004637ec0bc864b006e1d743af87630f1a1dac3d2804b1ea20194919961503ae3a242db80ff29fe3f6c2a0833502b23f7408881fa80cb0114abc80651d1204040238019000e3f7c011817902da041c04b8dfb0c961d743f88fe5018e15047fc8fe306a64b62025c0071fbe041c04b8101004605e46fd864b0eba1fc402580191fca032c090816b2886024a032c0071fbe041c04b8101004605e46fd864b0eba1fc40258f7d00323f94065817512c23d447f1812102d615047fc4023809604047be8019019603ec7448065000e3f7c04b8fe501f63a240258019008a04047be822524661da43c6809d23c25fccabc8f0100463d4204ec0971fca03ec74480071fbe48cc3b787a5020a3f6c0258019008a04047be82250dda1ba407280cb1fba0cd455581d5023e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfcc2478fe91bf60c2407980e30502076a03acfe5000e0f0c01c90fb00261d7403a988f1bf501d68a08005808a3f7c7f28007078600e40008f7d000a0fcc1ff88611fc23fa478084f508de118c0cf828100262054b8b93691fb5004e3fd87810742004c09d40059fca3df40228fdf009e001c1e18dfb000a08ac03a8e88845703dc01c80012ec2078e211844d1fc611b407f84a4800b37ec7f28f7d006a3f9c0228fdf000e0f0c01c817302f23a240c58f51033a48ac0028be51e0105e607b8039006659943af87630ed61e9404a932d1c0a108c22d400582e637ec01a8fe71fca001c1e1803903163d440ce922b0f461e843d287610f1e5cc400281590a82440c7f08ea3027b13bc0ea40359fca000401a8173027a3c044308dfb02f23df40d1923682f3000409e92971e0104f601a81731fca11c42de8007078600e40d684f303c637ec09e878102f204ec7be8005280d078e27981331fca16f42c680451fbe001c01c81e2806b3f9423885bd0b1a01147ef804f000e024c01c80351efa435478084f302f204f46fd81e387e61434513413d878600e409e417989e606b401c8781106a5fd42ce8f510a825b3209ec0f30eba46ba01acfe50b7a16340228fdf009e001c1e18093007203dc01a8f0109e6289c55f850d1ea20fcc0bc97f480eb024c01c8abf11fe269201ac1a31fca03dc23885bd008a3f7c00383c3007200044308dfb00aa04f43c484a508463db4744807f0066599401a875d00ea344a09ec0f7007203fe8d38818808b3f9400383c3007200040f18fe70b7a11c407f8f7d008a3c044308dfb25a65db43b38173103a069c44d4045834603dc23885bd007213cc115859d0a8201147a881112fea38ec3c58173103a069c25240458072045402281a702d612940dd881929363f743c28325027901160b9818b008a3a22115c0f7007220e441e881b0f4e1294115977281ff00040d581e31fce3f9407f8f0109e616f41af80070786024c01c97f503ce1e2c87b8fe110561d8c29f92d31bf60fe45138fe92ad249a450f40ff800206cc43080fe83c708f47be9141000208f47be81b71fca03fe6fd80ff03c5094e28085b2849b01946fd423d9fca171c01c89c0845705cc0d341fb9bf600e48d341e7a1f25cb20d3c001084610b4bb08e8882f337ec01c972a81ff00e40b9819124ea3a2203ac281055a0b0c7ed40098cea4c947f440078126356c0498a1b00ea1c5c0048fdf0072000427790cd1fca0f640038dfb25a61d743b187fb0f0220a4b96853f1fc2171c2808f7d1e0206dcb3f81e7030a3d4203ac717000201d490287370e7201ac2778fe700123f7c01c8001006e0f8404e8f7d01fe16f47f28a6d2fe2011c0c891fc81ff00e40048fdf07c2280a04ec5bf1e825cc203ac093143500260498a1b09de02747f08039000201d46fd83d503f6108c07f90f7040a3f94237822b01e63df40049179100a20643b384a52cca16f47448fe7032205e2004c423013a3f84027809300720004b1283a11fc6002497e80691d121d7c0d3876b1ea20254b3f817304734354780422b88de0f54926881922f21d8444383a0840b00e422a84411d1205b47f141fb813a3f841ea809300720004b01834d1fc605b4b128e8910025d8c7b6818b0f4a3df40b98f512c4606747f3922b097a3f9203ac04f000201d20ecd1632c4903fe3b1803907aa3a8cb328fe508aa3a2204ec04f012645c404e8099022e03fc2f288952b4a1c3ca2540ff869662fa04cd397009e02648b8409d8126013c1a5839122e2162c6d98093009e45c41a58ab081330d2c96c909505b9024e01c809d1fca024c1028099140502fe27784f30772123c7f3409981fe3f8405f834b09d202747f2822b1bf6024c04c8f01040a00e400085c70b7a3df47f3848f036e572c1dc90fd09de07647a8967f21ee1d8cb328e890322078a0ecc04f0112061408a901920dd02fe1158dfb013a3f9404980ff1fc20264780820509c600e47ef930725a61d743c080bf0b8e07647be84ef03f502fe01c92d30ece20743b188290a7621d427780be8457024c003420580020812112c07b1bf50266049809d1fca000404c820587ce01aa04cc09d1fca024c07f8fe1040a3f9c2de8098840b4a749839102839300e475181c921ee3df40fdd67f2d9a3d420edd35f03573d440d3c185288903fe04e8fe5000203fc2e385bd1efa3f9c0db81e881ff02747f283cd0126026601c8a02812702747f284e30786024c04c81a71fbe4c1c0ed8fe103aa03fc0d58e8883b700e41fc8dfb25a61d9c40e81d910ea3f8c4f690bf0c66108c7f58473113506ae0d393071fbe026404983c3013a3f94271803903563f841fc8dfb25a61d8c414853b03b3171c2de8f7d1fce123c86f41ab834e3f7c1e1809d1fca138c01c839b2e5a101440088290a76171c2de8f7d1fce06dc0c896aa834f026404983c3013a3f94271803906f60dc41ff83f11bf63f840938e892ec63df42e381d5144d049e01c96650ec61d9c3d2881d024e13c427a8fe71e02582c7be85c71c0a49347a8842717f63f8a093c0392cca1d8c414875d0f0205b429d8fe30b8e16f47be8fe72c162fec08d8f008133024c1e1809d1fca138c01c800109de02647f081a7024e5e548638dfb1d4643dc414853b0b8e16f47be8fe7036e06147a8967f02823c020d3c09d0126) (ReplayFast.packedGroup 6 0x3f841e3803b085a10a47f28fe310c237ecbb696651fce1d743b190bb0ff61e940eb867901822b3c2778146807700ec01c8001012600d64308dfa802b06147be80071e0200ec0b980050b6e00e400a8423012a1dbc3d281d7034606847f38fdd0a02592200ac1851efa00ec0b980050b6e00e400a80950ed21dbc3f887a503ae03040d18fe727ae04fc7f14015885a10a47f280351fc5001e01d8173000a16dc01c800709de13d42798fe11fce00540c28f7d2ee61e843b58095084610a49eb8fe2802b123c01d8173000a16dc01c8f51034a044400a8423008900567a88111034a123c002803b02e616dc01c8015008b02543b4876f0f1a1e940ac97730a8247c47be4015811e10b42148fe51fc6173c2e690bf27264fea003c005007605cc01c801510021dbc0039233012a3f847f2842308523f8c85f8541006a3d440d28790806b120c0b9800127ae06147f38f7d2eda06a425f401582e600142db803921ee1e94b3f97731ea206147be4007868a0f1c01d85b70072589cb1483a12c4a3f947f380c108fa3f8c2e78feb1efa491c127926718e23f6a002c0390002001c1e18005006a3f7c022801502e601d421184471d1200ec0498dfb07ee21847f08f0109ea02d404a876d0ed21e1423d967f18be3f9a05ac007000a00e41e1801502e601d42118045088e3a2401a8fdf0076024c6fd83f71fc200044308f0109ea02d407493ef1efa20040c290f70235024eb3280e724e101d6002817b008900560228005000200542239760802b00040118007000a00541e18e89007259943af876b008a12040008075006a3f7c003800507ea3f841a283c3007259943ae87fb2c5201142408001098201347f38007078600e4b32875f0ed61d740738055006a3f7c01d807f008a001424a809305e236842119371012a505c12783150bee1a6cba88223288607b48898f510e9605d40a9883f167d00560038e89000a0114240801501d600740158007078600e401a8005008a120400084c108464dc41279269044500567f480151d1103ae1e18e89007259943af876b000201d67e384c108464dc4312824f04aa3f6c8dc87fe802b001c1e180392cca1d7c3d480e7006a3f7c01d8093026201347e389950bf2084c1088091002a505a022c0351fbe000402288611bf600dc00383c300da03ac7448001008a21846fd80351fbe3f8c1a3875d0ec61fc43d28075038206cc0dc8fe71efa3d44b11932b02e6108cbb0407581d63a24049804501e201d40008005008a218401a8007080e120c0758e891bf63f7c0b981911efa5db41298fe681e3011c86a40eb80ea3fa40008093008a218401a80071bf63f7c7f18347078600e493980e7085205cca0b85f920a23f1a03ac001008a21846fd80351fbe3f8c1a38005000e0f0c01c83f51fc211d403a8e892cca10a4082875d09de13c43f88fe7081e12140e0897c80eb3f8c003800507ea3f8423a80351fbe000402288611bf600dc02a80850786021c03a81730322062c7be8f5101de5cc4bb6819d0eba3f9c421848503820a040714075808e024c86a80459fc600d47ef8005000e0f0c01c80011e0201d41fa84011fc237ec27a8037008a0414b128e8910022014bb090f70ece108cb3f973122d23d447be854103623f3a03acfe3006a3f7c00383c31fd201d40238041009a3a246fd8fc70bf2505203acf01000a001c049807509de13cc27a8fe71fc212141fb80eb3072288c86e83c081d737ec7f180351fbe0014049803902e649cc74481970316288c88295270e5101d67808fe3006a3f7c0028007078600e403a83f71fc258943fe88010ed643dcb3f8f5101d605cc0c2818b1efa3a2401d80e9114d03ae01c8007078600141fb8fe12c4a200487b967f1ea2024c55f40759e023f8c01a8fdf000e0f0c04980391bf600dc022806d0eba1e04b3f8abf1ea101b66fd803900d9011601a8fdf006e001c1e1803902e649cc744819103163df47a8884d2e6100d60028007078600e41fe83ef1bf63f8401a8f0109ea01147f181052c4a3a24400960721ee062c08d40459bf63f8478084f5040a05ea01ac005000200d42208100806b00040038005252e3df41f78fe107fa37ec1e180391fc601140dc807502e6062c01a8e891fce0414242942080eb06e401c96071d12041427784f12bbe3f9a022c0930226013c0988001000e00141fd8fe906124a5c7be8f51033a0fbc7f08fe308ea0ff46fd80ef078600e40b980351fce12140e080e3050250843ba403589e20764b1140059fca00142e38f7d23f601147ef8007078600e47808035010e02341848e891fc63fa41ff83f11bf6041c7f040359e023f9400285c71efa00d47f380451fbe001c1e1803900ea3f8427a80f107fe37ec0e48ea30a8243dcb3f8f510aaa3f8c8b48105084603aa078cf0100ea001c7f280050b8e64447be40c38926038a03ac0071fca01147ef80050b8e3df403a80351fce123c0ed84ef2b4501d61e18039018602d4239846f08da125c24d804b1fd63f847f18fdb07e637ec07887650f9a31fc15a91f31d1100160228fdf1fca001c00291fb1e0201d4237846d1fc23f8c1f8808d1fd2012c7ed86cb174d01d601a8fe7000a01d427784f51fc2123cad14075800a00040ed8fe100ea06940d5422b884e3a220edc0351fce06dc0228fdf1fca001c01c800107e2)) (q (ReplayFast.packedGroup 6 0x1534bee8fe51fce176456a8feb01da13c4b6690d51ea2113c780959d0222004cb9388150d5e12aa02bc0451fc20f341ea80971fc9011600280190b0613ac39d804f069601141cb960307e24ed489b8fe8806b00040118475000e000400c97fd1d12001401c966502da1d9c278881d1fce024c2e58fe48033001c01c80571fc200647f296071d12016c7f180351bf604f40b64035803200d202dc0191fca015c7f090b71bf60f5400c8fe5216e37ec1a68441011a001cb038e8900ae3f8402780392cca1d743b187810f4a20a402d84e32c060e5c1fd93f5212a044c08a8f011ea213d4b3f405b800e00142db80392cd214ec78084ef09e2044cb058fe72886026200cc0571fc2001c01c8001079a006440c876100de3f8c02d8e892cca008a02dc44d2ec1006602b8fe1003202541e6846f092a013c00380050b6e00e40328dfb01e6016c04984a51d123f8c21196652c060e5c3b184090f4a20a430581770a7e13bc27884f51fce3c045fd960b01333d447028f7c812b001cc1c4093800a16dc079805b04561292037c3cd22f204f4b1240199fc20f342378007000a16dc0008019005a0d3445f8fe31eda3a240768427009612946fd8819012645e411d401989c63f841e6806f012637ec079801901e60f3423780050b6e016c2528e890846049a049c4e31fc20f3423780050b6e00e40ea8b610a760ffc8868381104a3fa43fd80fb074901be2718fe1079a11bc24a80050b6e00e4277853b104a209c3fd88192c4a3f8c03a859f00dd01d6a4f85d880df122cb2193e508463a2407684a480af01bc02b8dfa80df0114003800500de3f947fd83ef2876026427480752d52002203ac3ef0906000425f406f80de3a2401980450696013c00380050b6e00e41f396650ece20740258423084e3f8c0468489264642fc03a970901263fac3618fe907e249fc04c922307725fb4c7540938b6e0004a8a8fe92e2e3f6c14c91ad01c501d6000847108e63f9c7f5859f0b4631f41e0404b80720f9cb328767103a1d8c3d280e7000e00142db84a508e211cc2368fe71fd63f8ca21808d18fe3d447ed8e0500963df2037c0070072581c7f280571bf603cc1f380ff00b5015e02780012e2101161a58007000a16dc01c8001021e044c08a8f011ea206940228e892ec2581c7f28057017e04ec3c5881d044a016e00396071fca0004bb080050b6e03cc1f3809280af00e41e183f31bf603cc0f1404582263c0408a8f51034a020402b8027069600142db8039000201141e183f307e20fbc6fd8fe91fca039cb3280750eba05d43c08f7d2fea59fc7f384ef036e123c94880e31fd60a0492e404582263c0408a8f51034a046408b810f000a16dc01c80bf02761e1487b87a30ec638147be80731bf659941f383eb007b3f947f48483210900660fd8818802f001c00285b70072069c96991b71135001e00285b7007205cc0038e89008e06440c58f7d1ea206740228fdf002e3f9407b81d70f461d8496980191bf5005e0228fdf000e3a240c88f7d03163d440ce800502e616dc01c80171bf600dc07781d70f461d841f08068802f001c7448047000249940038e89008e00140008fe1251201147ef834500b6001c74481911efa062c7a8819d0102011c0b98005000202b404a827304e24d5485d8fc71fb23f9c01e81f12c521ff400b886100dd025612785b7007200047ed80f503ae1e8c8bc87ab2c523f9c13a848521763f1c25f826f007a10047ec8fe903e2083a022c0071d1206447be818b1ea206740b980050002011422a80c1012a025e85b8dfa812b3f842db803901de075c3d187a50ec202547e383d52d0502568bb84550c6209ac13a8fdb1fb22b54b4f4045800e3a240c88f7d03163d440ce8173000a16dc01c8fe501ee075c3d18761008a02546fd989f236102567f280451fc211bc0038e8903223df400285b7007205cc07b8001079a02d2022c001008a5c546fd4045800e3a240c88f7d03163d440ce80050b6e00e40b98fe501ee075c3d18761008a46c2049c423089a096c252404587ce3f92003c00502e616dc0038fdf008a37ec0498f7d012a3f941f380e7007259940bc87631fce1e944c64095812e3d440498f7d008a37ec0038fdf000a022407381730b6e00e4000809501823f841ea96650ebe1d8c3b587a503ae588c0d08fe71fba12142a791251fb2466c7ed40c187de4d1204ac03301ce108c229809521761dbc7f387a52c45025e049808f000a1614a454093808a001c7ef8173000a06140ee8f51012647ec78040938072069404985cf1fce5fd43c1878f2cfa15042a190b51fc5024e08881a51bf6039c02a807f0b6e00e47f280751fd2025c3c08093027611bc23684ef1fc23f8c1f890e8812f3f946fd80390eba0f9cb324093834a00e43c0878d108645840ab828106420bb41938fdc80eb069401980e700720fa404996650846109c3ae87671fc61e3440e967d0a824f8cbee846b1fd61b0c2554045812e01d47f28005000e3f7c022800102e616dc01c97151fc20f3423780b5816a218478040b5833e5dcc27a80130f3d01d600390b71fbd01160768035a16e3f92003c00701ce03a404b8dfa802b120c89d40078002001c7808015006a00ee7a880050b6e00e41f096650ec61e9470280c4802b001c780835f02e600142db8039000206e40c28f7d002a) (q (ReplayFast.packedGroup 6 0x6fcc1e82a52c3e19d49928c131c3e3acc9dc806682af0af417590f304ca0a5a075c31501d5054e33296ac82935a844238869108a423c34986ad28b227f43a082c5229e1b3a09fc6cf2b36219a09ed2fb1249049e356865529dd04865e78ed8823f061c9a4411b9f723ec41e58dec821f0e0408740238cd6008a087c66724d1041e1b385e30c9e5a84423837e820b19944f54101abb249ea07fc6950aee0c4c21b40fb915a363a07bd5d50c2103ce7b38acd1f4103c681283d51c2503b62f4861481d715dc34e874e81d32b1c2908ae6818b22fc65d40c18bce1bbc37482cf31d102fe2f68e3e816b1bd4449904510464ea204ecd912976367a04cd30b0961025e097949d005e0854c3e40958bce54b410b821f05a6107c018409389961882037cae7073e2b1a036c58325e501ae71481491f51019617894c480b70abc188824f21e60af41058da304b9015e0a68dda80ab1a5c32a945480970c7ca004043a5465964aa0855a807b1b8c5b24039a20e143201ac0012c62410a011c711004600d40899638806b008cb23871123ea1cdc01a8039286228ecb83860e807347d439b80350072010c86b80cb028100e630b8611070a5c1c06392d6806b008cb23871123ea1cdc01a8407070a0df420484850982031c51d928b25ae13ec8758610806b008c203837323ea1cdca40850d0c224dbc84a4023a3ea1ce43888023006a5fbc9519310806b0ec48fa8737075a49a42f398073151008eb22871109f24fd49149268803330cc29489d6802f5cc48c39202802701541f080ef229600d2004ccb50b55001e1a9848921d243f400394432fde05aa003c39921d20234015801d02426312002c54121690006002800700263f7c00c8fe1002e3c0408980011fca069c00491511bf6012ca678e8880131604be184ed260e582c2ec81c12121000600c8fe100263f7c0028483000200242c097c309da1b9c37790b32ee237ec1e1803700d9002600b8f0100263f7c00391511bf60f8401a805b1ef9000600c8fe10906005c78080131fbe001c00285b700721d8c414800100460ee427797c322a237ec1f0853f001206bc9348b668013001c00b8f01000a00647f083b909fa50ec84282d917920022011c0191fc2004c003800506aa4c4cc1c40018ebe1fd400c8fe100263f7c003800500020f0c1fb84b507ea37ecbb08fe9221a00dc744802306860d4c1d58fe3085235141b6402380323f841fa8fe90612001488684b5002e3c0408980131fbe001c01186ef0dd21bb48998fc70c2605dc2fc8bae804700647f08001000e001425a97611d121d8c3d28761002e3c042db803900463df47028f510cf6005c780800520da0a0400392a9000200647f080231efa0fdc6fd84b52ec23a24073807f00aa3f9c0d1917b049211fc180983f1fd5008e0d985cf0ba61754bdf401780323f840098fdf000e00142db80390002008c01681151ea200f40328dfb006e005c7f2806d0eba1d8c3c087a52cfe5fd405f8fe7096a173cbb08f7d1c0a3a22022c48307ea421200bc0651bf6008c08a8f5100323f840098fdf0072005c96984730eba3fac3c0929109de59fa01ec119022e00b400c8fe100263f7c1e183d907be00f2011c0131fbe000401183c307c201aa011c0451ea2008c1268f7d00263f7c00380050b6e00e400080350ec61e947028e89010e011c9319761026222fcbef98f68047004c7ef8007000a00040118fe70ba2173c7f281a7228237ec02580571d11008e0228f5100720004bfa90f70ec6008c02dc0131fbe001c002803900024b4cb328fe51d12175402bd26321325d82022c013000e0114b66929f260e00ea022c0451fce13cc00c8fe100263f7c00380050b6e00e40008f7d0bb2015c6fd8037006a02743b188290a76138c01d813102de3bdc026817680af010493240458026001c00285dd20de4c4c01dc131009a43ca01ac0372e6100660098fdf000e00142db8039078e0064271858109da046401a8f0109ea59a441287fb0f0211ecb12967f1fce32147f14035800a00642c0801309da0464be184e31fbe0d141e380392c163df4b6a811e8033001c00c8e89008e08e401a8001000a004c7ef83c7073613d401d8b61096a422c202403b89ea04cc01a8001000e006474492630d520e6c0098fdf000a00e4286859f0b4e3f3c85d8f5103ce3f9200cc03500263f7c1e3839b000e00142db803900323f9425a803b1e0213d45b0850d0b3e169c2e797671efa01147a8403b806a0014009808f0b0600ec3508466806b004c7ef83c7000e00e400097611d1200d47f1842900ae3c048a88dfb24e659940b6875d09de13c43f8960b1fce506c7be81c10c79015e01a8fe30002001cbb08e8900263f7c1e3803909ea041401140358002001cbb08e8900323f941cd80050b6e00e401d8f0109ea00d456a85cf1efa0114b5c8f50808b5f1c702403b80263f7c1e38007007245446fd96650eba1fecb148fe72c4200ea01ac001000e5d8474480191fca004c7ef83c7000a16dc01c84f52496200440290f7105220e43b3967f0a7e59947a881771bf60454a2191731fce06b42ce854124d20aec0b7401980263f7c1e38007000a16dc000846f034e03b400b84a51bf6206443091792c4e3c02009c007000a16dc01c8001009e0064bfe84eb0b0615e474480451fc2015c01a8fe3216a) (ReplayFast.packedGroup 6 0x271c5d686f50b1a16445cf84d72fde4a8c2ad935d0afe2dec577905d14bd027689e96470155016e2f286a729b603dc4c98ca8807b03cc16d809d030226dc271803d027a03cc105805b16d62d9c5a48c012c6e21645b440f396d6027458f8b4900b62d9c0ec8693034a2c1c0d68b5d01e61a8cc279813166906b60d28b0705e602720d2c09d027a2c7c3838b49180207644788311055e246c626804b0ac62da4355870f0bda03cc5ae8f33264246ecba1952103fe1c84b9440f3834a027202dcb49027a2dac58f81ad16d2016c58380f301830c44626405b827a027402d80c101561c4458f88f116d662cc0968b5f1692076420c86a72e9a2d742b9869530264a1459a40c1813a04f402d8b1f16d604b45a481d921e62cd40608b07083222243538b5d05e21a54c0940c180b6027416e90f311e25484010802f049e030202dc13d013a04b45a481d911e2087410c8b07062222ac02d864d03ae18245b580f32b4e2d9417881c910da2d743558f3280b723c410c809d03b622ac5a4821d160e0c440968b5f03b2573c5ae85730d3a1cd43f78b6b01e6016ca3741db843a2c1c09e809d025a02ac0ed964705e22dac5a481d91802246a0edc13d035a2da458f821d160e2d2432681ab16d5076604e86f7030304b45af409d963e2d24527809d16ca074409e8707063e07645af81db16c21c4426781810e1252c4c83858d0fd21b5c4f441db949e02745b28b4931624ffa0eccb49149e02745b281d10ae21bdcc08818196920c7c527809d16ca0744189813d16d6060434981ad16cd02764db813d0e8e2d245278313013a07645af858103b62d8458f8c010e1a0b2405583b483b707645af8581027a293c5a481cb0e8e0c4cbbb97bf0b1a44bc58f41d9949e2d240e5813d0e8e0c4c37b85750a2e2d84c028b63163e52c4c0887e70d221e6440f873d030657cc2c1843516b9027604e81d716ce1a4c5b541d7843a2c1c34b8b6a813b293c04e864d03ae0b6c5a48b6b149e0c4c09e9645221a0a8c5b08b65111e41dc88095a30e0a62c42b88d791b52472a0ebc269169102765a48a4f04d2293c105809d043a2d9c37a8b49062604f435181d72966455c5b2856325e5075e5a4831706364b1459a409d96d62d245278313160e027446c88ef0d561ab43f38b690f7e17b42198862813b2c1c5278b5d012203cc15e809d17d904f65b6813d04162bacab295ba834b04b4acc413d96da04f4199415786361b7a09ecb6d0df62d240ab8b5d0de62a4457585e70d3e2c1c18881d70c9a3fcc58f835f034a293c9a680f3027a451402586ab0c8a4b9209ecb6d15221a7c2f3815715d604b409e41d796da2a4458386fb169206a45b5415796da075c52781d902ae4644441875710fe2c1c5a486f316d603ccbd386972c7a049c355856b16d25f6c5b1415783b22c1c0eb8b4916da1bcc47880a318022d9c7f991e316d64d341c381571576246a0eccb6d152262920ebcb6d03ae10640518b6683af2d24583831116da1bcc4788b6b01e6076434b812716ce2da40eb91e319e62c7c0ab8b5f298a159c5b141d796d61a5c5a483110df623c48c8933529de075c44284950d562cd43f794571e6608c418b96ae83b317dcc5241d79692464444287ef0dc203cc8cf41ad8cca06b414d873723ea199438781ad05361cdc52541ad963e1c1c0d6821d169203cc583831f2ba506b638785e50cca23c43558643281e07dc9e481ac83ab0af480441c989424e720dcc0f503e506ce2f186930d5a227444f88a1108e214c3ab96a109320f1436641ab8e161ab40d541ad8d3e17b433280f70e1e2a1cb0f8643204232a485041ab863e27320d4c71910fa220c3df8757034f218c46597a6834b0984172843c834328f469b417986161cd43f086db2b864bb42cb81f50f75025604a8a9c82eb19341848659156a4c9204cc37b249e12d498980990cc613449319149302d055e20d86a121e215f4bed822124b653f43158c230abd00d601a8157059637c40ba8efd042a086c12292e725de0454534803082eb05d401a8df103422bac175804d29fa08640d38179314606920bcc03503420bac0d3817515d637c4a7e93cd059649a47f980a90ce618dc0bc41a79be23fb455841a5a22a2afcb2641a1834200d40ab8675264a559416d804d04465b7c9dc92ef2eaa52ea0d0c175160e14dc4d7417596322d6cc07815702ea19d4992817b85d6403a0baca8b176a2724188980f02ea04b453081cb11621f9c3df9565025a082c10c8263154a64220bad8c329a1056635488a9299e09fa079cb6b11d22d2201ac2eb0069019e0968aa4806b4f3416590f3009a056403382a1037e05d401d8abf3072046498492b92bd2037c079817b0ce60eec90f803507462d5c52e81cb138903ce33a9325225a03cc609899482f70b2c89a8a4482eb019c879815903f201349e682cb1be22f9c0ba83192dbe087455298a321e60874734864d313a05e60298e4682eb37c4879815903f201345f393cd0ce639a4339837906964c9481a98a480cf43cc0ac81f91be201344558125025a05cc9e682cb2bd606fc0ba8675264a088c8968e1f1d66304c127806682eb0b2c15081bf02ea3c8c6f892d70d3e291418c8673290633d20bac157059605d418c8a4482eb19cc3a8816d8cb264120acd3cd02ae0b2c9619703060e62147e796cd02e6)))) (q (q (ReplayFast.packedGroup 6 0x26bc383831f06790466115821f01e608444e0821300aa270c34980b503ee1bd410586a1112617fc87788330bc21b641af8851137e2b0408c422b8422089405a421f842202d410f8225825a0bc210fc21f135e03cc02a89c30c9e27144da865d007a193410889c1016a1bd411289bd0a220462112c5ed2a32246cb5982a12365087e02a89c301e6193c4e282130cba00f410889c1016a0bcc0968215043626ecacf99150c59084610f89bb042603cc05a86a12b4e27241088567137e4bc428a89bc843f04b405a42139372084c4e0856f01e626d402a89c30d2607dc37a981d1361084e07989b51372087c02a89c30d2602d40fb86f515e62ab410994c51361084e10980b4843f01544e180f30d2602d40fb86f51392196c8c8887d10ba084e2b98118816b02d4b7e89b501e601544e18693040a2f0c4ca86f5302226c205ac9b500aa270c0798693040a2f0c4dd81f70422272410f870f227a00f41b282130169087e1028bc301e601544e1869303ee1bd44e288991361084e326911c842301544e1869303ee196ca2a420580aa270c0d789c9042208144da8995136203cc02a89c30d2607dc37a831f0e0e084c3a389c10ae2504c2b6917f137e423c2c68acb2aed084e02a803d240a26f428c89c12a624432108c9b1040a02ac4da899503ee01544e186f501e61a4c18f8707320e27042c087473062281a102c205042227244d880f300aa270c34989b5132a07dc37a98e53022271489e96fc842301540d789c2841f1a4c0794205932a15dc484930b137107ee32d80f283ef26d41898311061626544d789b302eb0b2c4ba4119825a26ea02ac11900aa07dc4da831306220c2c4ca89af1366161435392f30069046602a811913922a444d78311136904663358055136a0c4c1888995190226ba02ac1fb00aa26f40ba89c903ee22bc28a89bb07024c4c08c84d3212a2baa0fdc175139203cc01e866100aa26f437f8aeb1522082c4d781a9136905d60ba89b903ee1d1c1de81f682eb07dc0798055137a1a540ba89bb0dee144c2b9803d10ba44f444e89c50d5a26c495f89b482eb07dc079869508461c143a39117007a127c0ba877b138a07d63878665223905d60fb85810b1a1654bc7952f137e120496a405583ee03cc457805530a6133cba797c32d3200f44dc8379093e1a540ba89c90e22591c32686650c062714a7c89d724d905d60fb97c306f25d3c4dc9853007a03cc4578aeb0cc218148c888832a261d5c3898a8f138901564dd81f5137215cc07981fb13921bdc5488055155a00f40ba942e80ab07ec4dd81f5137215cc4e48aeb01e622bc5488221043226bcbac8055318a27120fac1f7137607ec0fa86f725e226fc2b3885d10fa27248c8852b0c9a40c401e41f5939203cc34b81f483f726ec37b81f701e61d1c10281fb0d2a1a5c4dc9099135d08160fb8747137615cc5e185671372110c4df41fb83ee591c33289c5004600f407981fb092a127c4dc85832f3e16343818a6283f707dcb238665138a19344a041f7938207ec4dd862d138207dc011803d0a4a07ee0fb9117007a270428c89bd2e9e26e407986950ade27ec25d812d136226544da96fd03ca0c4c18f8d9b22ad07de4e081f7321662dc01e89691a321cec4df960d138a16440fd889d0e8203ca0fdc1f7138227243798aeb152208644d7812d132a4aec0fd8067137107ee4d788af257626e461a8be683ef57344e441f5952226ba06cc569099a1654b488741113a211c41780d92d41046e270811a8013124c00441f383a6254204ad3a10129047e0d8811e83e31a941c541ed8c6a1d0a0f3c6a308b1078ea05827683bb0f0c50241db87020e320ecc573295d05fe188817e83af04740a241c98082643a0d2c4d931a906061898a7682ff1a5c96741658bda19da07bc2d92f2503ce5978b59138e03dc0798b8881ef076407b413d8a5a00f2079c0f303960592079c0f3174e06040eb8b89168a072418595ff0b222e7a079c1a5172a04f45cf80f30b1a169ca1f912f113a1ccc1858313105e2d1452f82cb025a4c245c48151267d03ce0bf80f3025a2e22079c17f027a2e7c0d28b950dee159c079852f176903ce2c2831f0e221d1cbcf85db2d1203cc4f1848325e61a44b879209162d05fe09e81a5172a0c7c52f94b10fce1f943cc908f257e1aac0bf8b8903b314bc5da852d01e600f20bfca5f06262e7c2b5950d0e8e34f40bf8bb505d62d140a88d57059657a415d864d0745075e2db8181171207242c68591173e507c83a8a5f02a20c4ca5885710fce1e64a6f41c9a7fe05920d2c1a50a3a2e9a0d2c13d173e1654897851706262e240b2c12d14bd04f618f813d172a04dc0b281ad168a06942c685a310ee0b1cc2841adab8e44a4bcd41a582ca04f45ca941f0a2e2e220b2c13d172a15e418f8a5f062652c489787e90b1a1f5428b85232f162e245da8b4520ea1d1c0b297be827b2454af392a10b3e054409e87d9300a2d145da82eb295606bc879841f212a2eb20c0c529174d04f62bf92df262230645a240f78a2e2e5204ec09d0e4903ce0118bad0dea1c4418f89c701e62e9c88e8d53227a19345c48bb101ee50fc2c6946916f62bbc82e85730c92297c1888af3162d03de89e8bb10e224474326874700462eb444e88472efa0ef45bd40f3938e0c7c07993ff14be04b42948b8881e7) (ReplayFast.packedGroup 6 0x65c17782e5035d065e17c8699022e024c051819717822fa4380865f0e32220c3ab8c11093a549436942f9822e028c58481af05de1c5c172c58905c90bbe0cb8b83012617dc2958332832f14c404985f70665024e049819703be333a0cbc1af025a065a169d08710f2583a0cbc093032e196c646419781260bc40cb8ad30146146a0cbc2f1014606bc08b830b0df61c6443e887b211e065c1698b8305de05d4619918b193d0bbe5de94dd17fd065e185819717ee05d459f41978616065c0ba8c910a22324a0cbcbf10a222fca049c1af022e1c5c0498699032e077c178874903f64644a2a887d10f6423c1698b8306162c2c351817527f630cc60f95fd19410b4e34c9152832f06bc0968b4d032e06bc38b811702ea5c320cbc0930d320d9c6e585271872338c59f8af70762339432d875b26f21634a3c40938146045c0498cc917a6009c2938cc4812706bc0968197022e024c0d780a31612149c6908c510ca252a418f887d0eb61f6c2c685911a3615fc461931119220544ae242c78eaa013422e40938146045c0498b0883430b2c15040938146268404982f103f65152049c197014606bc0fd86a30bda464443d908f03421644049952a83430c2c0d08c1d1186314a0d0c31f22564afc2c686ab0a0e586c64a41978146045c2fb8bf718aa009c18f82f1032e068469d865b2ea65154355830b2c362cfa0cbc0a318aa0c7c08b8bf712d625b469c865129521d6c8e8888508fe1ab435a87ef032e1cc419c919701ea068c8a641978ca206bca2a91890616082cc278b3e822f045c0d74183854a4cc208bc12d01e6045c18898d8822f196c178869b28a903c60d784230e2e2f6ca6380f114e62f644f38a4308461bcc1a087e717f22172078c69d0846531c5ed86f311261e7452d809117b6065c0c14087804e04b4be19699010e1a9cba783790bce027c1698117112a61dca2e98a8813f4e843538a2131ce00c2043c087011a017445f93392f8601740438441004e023445f812d25e25a641cc866d1a2201d42d397672a0e60a41758c0f2059021e02e86a92d3203c4043809f05de16942d380e3058e5ffa177c05d2f8611540968027099e176479d8eaf05f103c602e86a90b02119485d858100ba1aa42329699099e5ef408986a902ca4dbc3468243018901760968027099e017403991fb01e205aca66850d2892142c0db925f0dd20bbc95096cd0cda4c24c4b42ef80ba070e09681e481e3017409697c303c9017617582ef025a009c02e82fb2caa532c275816b299a0d4418a831903860c7407895ba863b4a8418e41c39e46563c0e184bf24024ca479a431d863a5984538431d80ea169c53840f1865230fc0784319835e54b45b38329184e03c681280f1079a5be48144315825a065a17dc05d025a5f0c0cb405d825a009c6cc805d299a5f0c17d8b6715720c540d78699189d0bee01394cd2f8612ec17d8f9c80bb0bbc73b812d004e3e6c02e8f9d084e0c5417dc2fb079a3e6217dcf9d02d60f647cb416b8696532a02ec02700ba3e6462484ba80bb009c17d84bb025a009cbe196552cc205acb7c8ddf07aa0174add431596ce06bc67742fba54212ea17cc50d318e1422177c12d22ea5d8cbb080cb05d61ecc11542e58e92486a0cbc2bb035e269a013c19707060e04267812d05de0854c7e82f9004e031c06890d702820b9406380d103c2009c0a082eb1b8623440d788c685f30bbc10a985b032d0bbebdd812d032e0e0c1b8924f17ce1a8cc7342e58e22354caa54197af86483c98398370e761ce40cb82d905de151c17282eb13e663dc1d480390cde341a01cd21123ee00e2177d20f0e72065c1729111306e5f0c92789f3321a19bc20542e585b648120cbd20f0e724c1cbe184cf032e0b949028129235a050417742e5a41e1cecc4882eb025e5d6416e4197a41e1cecc489795249e4c1c13f9175032e10141d482e517cd0bbe17587112a950b9601786a30bea090c17242e9811a17f2172c6892fa21a32167c3dd00790b1e0948164857727e44d642ad939e0ab215cc7132e01030e0db80c2856f0fe470542b3856648d215ac66b25f10a560ff829504f10ace24792810cd24392156cdcd029e3bca0eccdf70dba0762155c6950d3231e2151d2a32f1a143214cc4d71ab10a3626d8d2e850f182c99d411d823a2252141c86f2b1a258a140c071242209fa13bc35f0ac613b4178427595fa2bea139c0f32dfa2b22131c1e504c600f201dc115253e061401d4271843a0b72134cb09055e2d2a02bc0571dc909966f1814d1dd909866f7814d1de9096e12d826084c75bf44fb4261932e272c0e889d084b727545eb8a6680c7179c0318a852e3a310a12bc71105ae491408c910f0ce1047e08f81871d5d095637a91ce84a719ac640424d8ae650ba11ed85b30b108ee34c93aa847319740d994588457370c02a421f836a498419741f78e8e04649898581223a1c9c05598d70c06541208cc6e7099e02ac39340b580aa07dc2bb80b5007a04b4c2098050a42295205ac119222e04b4c209833308e4c1c1af80f313fa02d4108c4950b1a5e820fbc1190e6601545bc8b21025a29445a581cb063e442c07941198e8e1c3c9038727025a02acc029840816b1d1c2c089912d22352c1af8495073607242024055936a02d408c89b10456087c10889c1042603cc02a89c305e6)) (q (ReplayFast.packedGroup 6 0x1fc05393031cb616fc05040a780061204981947b0cd20bea04dc08100fe026c73580a10b7e06447a740a18006003a04dc0110d0a000c007809b064e164c2bf93111305026e2e084a10142026c4a68591284a2552050c923284a1644494409b80fe020c17740118102020c7ab965700064c0c7aa85bd001f020403f808312b22cfc49592ed0fba1f040bf898e8007043404d81210aa201fc04280831d36003c0018eb7228e153a001c085024201fc04d8003016e3b3a001c10d0006003c04d81210aa205c4053808500fe36c475b80a10a1a13bc042807f0aa205c472980831d3633c405980bd010a01fc30c863f00223a32050c09b00fe0214090800f0aa236c475b800302e2394c0538ecb09e6028205bc0a7016d0436001800f01360484053807f010a020c74d80e10aa2037c89f8123263a05c47298ecb291e3adc08684910d023b0437884f70e220282086c08500fe0432090c0a7001e000c04d807f02c2038406f848d09120cb4090814302e24c7479e84150d0a1bc409a870f02f2243411a81e906290586053800f0006026c0b081212cae01fc0418db11d2e091c9e191ad045d091e041807f2cae05c47258e9d217e04d474c84f7014108be08a913e8243026cb2b800f0242468c8f541218136029c0904143814e026c040807f1cda050c73841618d0601f4b9b81611e6622aa0b0c0a7001e000c04d90bf084200b40b081712ba204d40bc822f184a2562117c26b064d07a6050807f0e7e3b1c27b8e5882f301fc75d8eb51c9e13dc4bf859112f50586053800f0136020403f8e6d1ce21cfc1948e62814f000c04d90e7014e037c0de81b703821544b0997c50b55029e001800f01360a2c8738551227e4c74955802b0de216c403f808501c2124c24785ed014e24320a1c73f1cc5048603f80831d423a7439f8e96821b3b3c05bc73f1d95029e956822f1d19003e04d807f01065b2c12282db1d29000e46180030d52026c007815d04f6021403f841b23663ada007c07d2c2615440a1841730190026053895c800704b42bf809b010201fc041800f0012000c0cc8e5f2bde398c05383330aa2020403f84a1083a4bdc73540a78636252a001c085014e026c03f815d01063a6c96d8eb700064a7c73d400985e20204041896d167e2e0c4c7869506164bb437b92268007003c19a81c702c2026c05380030011029e79c80a68007135c2bf808500fe1564752918d000636ea007c95d048e2562001c08500fe39ec03e80831d36090c3518003115600842f9835d14f5000e277800f000602f403e808500fe013c0b28031121e0d2c30c8ec1074e20143b39738814f0024adb841f01361a8c03e80b7048656dc20f807d02c204ac01840098d46026c03e80091982029c37585f32b421a1405b40a78012330406780cd0d46058404d807d014e568420f80b704861a0c018804d0082013c1639741021a048438793dd28d5048635189ed26ce04842028670816f603413e40a781360574351827b010a01fc2ab8eb71d9602840a3808500fe13cc72940a192a60c6c4a3400981360574351807d010a01fc04180090dd6154c2ab8e9b1d96508c343823f1d8230145718ec90f3607a47298e7b09ee1ed2004c6a302c215fc04d807d01420134c068215120233fc20f800881431a8c13f81e70585026e053824f016602dc05c80bb01020214041809b0142099c135895912da261c59f86950ad24bb40bc87df0daa4b22135c081010a01fc0418321101a0c92133c18b25d102860408085131e25744c585490b2220cc451943f127d026e0c580a1014e15fc17b809b025a0cc204dc09b014e020404188c3048e09bc19e8f551ed609ac133829d2be21d5219ec07d0102020c25184a112be251497687e1114a5dd4a2c8965121a16a4334891684df029c13784a106670c6c4a2426f810202140418f711eaa09bc133868327f63d6c7bb86c51ec61c847ba42f7a60654f48f642478102020c4a68943258220348c182f7126902860c580a1014e25b44c78695118625640408083167e0c2c976831b0fc22294acb890d048e35442c697a91275091e35180810106090c1238d971ea657c439a907505e10cc64bb852911990c9621d894d128a0c944b3432781020214041895d1296262c192d11f25d90c86040808323060c844aa92ed12910c864168081010a152209ac171217e1c4409a850f179a037c79e401795e6005a18cc6c701e50c567478ed70c463b0a00bd5a70e8e005c18c8315064a4ebc22581850aa10c6600b812d2b4e0c64350838e86331d1c303860d2c8e02acb798724802f04b418c8017007a084c29688f4802f0c649e695a70e8e16142db8173010a01fc1928321030a177c22280171d7e0f846dd43258b0a06441ce4321810201fc7328dad063b0f8401e4319ab4e1a8418ac7470b0a551c1e1812b024a569c2db817306320c540c285df0bb640e400b81bd17f615541ad944723920b2c9dd4319aec656aa18ac08100fe020c72f867d0aa1005e00180b9010a01fc73d80171b750bee486808100fe020c72f855121421a0c72e8e710c46187473383f51cdd0be648e87072b610bbe0bf937511610486486807f0106048417c8e871d161a0c30d8e9282432434177807f01063a7c341812085f301fc30e861f1d8e1a0c74c42ef810a01fc7668e8c85cb14bc02a41978e2e) (q (ReplayFast.packedGroup 6 0xc5632b866117650c361ec803c85fb1b1436493ec85f705448c742f9af725284a2641ad839606b217bd38f1b890bd63569528844f178c356872f0e664d448858e8524da227444f88a101ea089c2e2884710a61edca088499103a10acb6842ef8c9e06aa174c7230e561c4405542a185960a84b6f90f32b4a277c9618d09009a038435d846926e64cc2160c69520fd0a56168982a8517082c3aa427bb17600f2137c56b10b909b624391e8834f179c42d981f041619340d3426ba1b61d12130c2611189099e53f934084c3350c5e242278e061ab432785e31096215498b82270c4d091e2c89690846b17945538642845f419c2df8fa884530de4076401380ee575c30a40038006004a0f4c00313010736001877c831f000c3bc418b80061dfa0c4c1650de1061eb8e8ae3090e256cbff417f854a2b8a030cdc100c105f62c285d682f363042f2822282e3502c14a4161ad822eca0aec4d9075251da0a4cf232525050e3a38119262504ee54f87370535048e4df85331731048609081cd03963362090c9ef03a228c2087c653173904365b98367170102f66bf913d1aed02eea998b0e8173179c1cc98bf07664d1a05bc69703a25b7403e40b39aca2c9a050c353011a0fbc22080a1009e05ac682951327e902862209602813704ac0f04085a43e0a946149180810709b489c408186e22f5201cd3a1070204a401c84d311b900e61c08129260e04bc96b83812626020492798b9212a0ea4a9b8039080a54f424087b30b621432040c12f25ae043cc8b82d90e2a1bc203fc003029101f63f388b0801b1bdc921400b84c2052c0a78dce800723ac470807d0006003403f889d257e1aacbf388da80070034005800311d6238403e887d0e021c6432a890d0cb601fc44e892d2972586a006c8eb062201f43f388e12716002e470807d113a21f400188eb0e2e1c0438c831f257e50fc355800b0c321874040961f046a0bac000400b80fa23ac3f387d30166003400580bd017202ec35b885f0fc61e143d887cf04520b8c279813b029622ec19f4081800601f443e94a9120d01fe03e887d000623948c8807f0102020c47580030df64fdc03e87e7233e1b1449f407f8102020c47580030df64fdc03e887d0fa6003405e80bb2c1e44c405b919080fb23ac04080830fb601f497688e480fb01f40ba800300fa2a440d7890680fb1efc475807f010603cc0bf88da80c709145448062800723ac001807d039622b203ec0030626020403f817d0f3a1fb447094b10007000c469401783960152007c6f51985002637a94508007246400b80090006056c165809b001e04acaf58fcf014201f448181d3115901f603e808500fe020c7398e7b04960bf49ed934a8143021403f808321ce240c45681d31ce639f473d82fd0d0639e439f8e8080070024165800f00060204042807f256e57a4183958f0496049409588ad01423d3472d82e9015902860e9890281370024008c2cb1215003e4ac88b9025a14a44a740098012000c042807f01060ca40078011123e24c418f90071d6e252c1579509202100460018009001e0ca4040808500fe0c6c7b4818b1d6d003e04080851242250c4ac8935061a0c8c8ae87df0fc220cc452854922565eac4aa858d2b6e254a004c003010200242c6800f1242250c49a830d22ba4674bd4400f80121634001808100fe020c00788e525da56c43ee87070f8205fc49f400f8102020c17c891e8013020c0078009002201fc0c58e9c801f000c0408083001e24ac490891f25da1f6c3f397b71165003e03f8083001e2cfc4a185911292252c0bf87c310264b0420d8944801f000c007809b0b220204041830d05ea1f7440880a112aa257420d92c1129902860408083061a0bd43ee87c100fe05fc079409b81360c7c8d5409b926a0c6c49840098022524400186830cfa1a1404d80a1001e04340c38939024241940048d791592171c84041218cfa063c39e81870e423e7c2e39048821b000c341809b01420044a48807f1d763b5c76880090d8e0af475340a181361a1433e868300221204981807f1dae524475d80032142050c00482c11d4e1b1476a80a10976043426140a180fe04d41fa83151219026e34280030d06428400880a10242048c04d81438006003c0ae97f1064e04d4356890c826b1c3ca32409b89021a1434190a11e7a026c38786430cd263ccb3d409b9e7a1a14a488683013650940b8931d0de21c4439f89ed02f1026e4868f3d001e1a1484d95490e221ab404d4123824202840088003001e52442de807f0e7e3ae2090c18b0021029e35680f28143000c3418011001e028400880a70e22000c00786850d0601fc0908ed30b823a040d894751e7a5522090c01100fe000c00786830b7e3a04a3a916c821b0334a129000814f01fc001800f0d06029c6c9810d092a048474085bb0136164c493937d12a50486001800f014e043424086850d06428403f818922da57bc84d8ebd2eae5094a35817113da07a2086c68300fe16f476940a78006003c34180a1830e4c0c2df85bd1f7d026e2c989828023004434180110006020403f80830cfa1a1404d8e6d1ef202849818f7312723d74363832712ba252c2bf93112b621c144c1409b8022000c850809b014e0a4c56d40a7814e4c0c00680bd0176020403f8e5d1ce239bc73080b7a47a187492440a78102) (ReplayFast.packedGroup 6 0x108c007824f0e0e04b408681cd00fe07760ee81751679077637a830b10ba222c3e9918305a507365c0806d0c9a591c5cc81a78a5201520b5ccf9016a2e020b0c69b0d263032093c6570079048e299803c80db2e84593870116a203cc09186f315222bac04f8b0f04160c7c0d496af1236198403687e70fd600f45c087bf0eae069c67c412381e62e6c091809f2a662e8432d86fb0e3221f443d87db211e1f445a88b27257e0b1435582d302d5048e5d08b9b0cb62e845cd86fb0d264cdc38c86ab110a1fbc091812702c2467c0b5cb3d2c362e720b0c00f174233742f696c303fe5b1c66a812d0a2a2d32091cb51164e2e8437d8719110a1fbc18f96af161d04862978b4c821f04b45c0408fa32221f43ed9395011e5a5205fc6ab0d5a058205ec49f007902ee1b2803c816f1bd4c7240b38d5a5b12047c6ab017d01b633093330079003e036808f064a295c05980b70dea44f40078b2716a22c3c5cc831f0d36641a05bc0bd18d502ce0368b9b0166073466880b6816702cc04786e70fae003c03681cd013e02ec66d8d811afe313463540b3864a003c03680b30e46193408780f316a22c9c5ce82ef161d043e6048cdb1b0235fc0d58c6a81670c943a3806d039a2e6c54980b6801f0c94047816b227a19a400786a9271202cc5768c6d19be35ecbdc979927fe1f940878d6681670c94047816b227a003c0908abd310e5bf40918693064a05ac047913d02461bd40e68b51152602cc8ab412182461a4c192816b011e44f437a82f114ae04845a89811164d05ae1928123001e073405b83951525048e0368b9a801f01b40078b9a817b186433480bd19b65ee4bcc93ff0fca358c087c58d211e52e4a43400f801e02ee0e69841016f1bd40798b51164e63945ce400f864a023c89e88f316e60c94047913d039a003c3f78b5114ae2e64bdc8b26811f0a245d0808f007a2e042968054811f02dc326808f007a01b452b8b0f17362d4459380550d361bd408781cb2aae1c3c88e8a92816f023c03681cd057a015404f80bb1b46295c58780f317362d445048b27016e072c438940304222e6205dc0bb00da00f409181198156095cbe140bb811e0af404f803d201e02acb238122813f02ec5cf408f80aa023c036809f061200f40ee870f0e526324055409fa79a023c036809f0232079475783950e8e1604b2391f12b79046615682e90e721d1c08c80ab0e3a133c9078113306a5dec09787b306ea617cadc4119807a59140a390dd2fe20a0a04fc0c701a236d46f8936f1482255c0f088e700d5023e47e806d011e1cdc39d86a92a0a19c405588de811f01b4047821505b60b6404f807702321ce438d8ce6823300f403681cd240a1c9c39e964b0e1e158c2c081e51b8628cc50890ed1469027e10a8abc811f023c16e82cd17ce22fc16e86e9279a07dc04f82dd059a5e0439c9858813f00f40b58802811f04a4055871f0e420464aca9809025e0b5ca388913250e4faa036c2c1043a1a9c03692eb025208a4097809e80db03cc160821d011e2f44160821d270a023c0f882dd00da054c175406d8582023c353824d00da048c01e424d8ce60ac2047c2c105c60bf401e824d064e023c5c043278d2a2dca126c64d0cae5ab45ce408f8dee073442e889d05820c940a9808f1a62314c1628cc6811f1bdc24f8361049a10fc154808f24810c961448ba085fb0a2417e802317410bf614482c1043a0c9417e8b80864b1a5469a866b27e90bf616098ff05c60a240e686f710ba1d3c44e882105fa19ac5d98d690e82145c51b42fd8d4e594c1af958909c90b8e9ef8d1b0aee2b62160c289039a012e5d080f3164e2d4405d8c4d0e0e012c5ce86ab0cca1c3c11a428985120c9c17181cd14ae03cc587869728aa06bc05982fd17360c941604289865a0c9c0798a9319a202641448b26865b610419881cd035e0cb4a2a82e31736295c07980b305fa0c92198c32729c10cb616080f2864f2a440d78b9a85c706bc171432595222c3c34b8aeb04161bcc5f6812716e651fc5ce42e381e60b0437d86f3039a2c9c0c58aeb1522082c05d8b51161e06a412e933319a10b0637d803d0cc20a246358c3715d62a4410581a9177d0a2601e86610df6062c5758a9104162d440d48b0e839b2d441898a5681e303c4c3841a38bea00ac12582d1052a49f4a51418b835e2d5419281af0e021c5c0c581a306260a240e6943f225e4ffc44e889f038e1f6c3ea968514862e8c2f6824f0d460b8cb6086bb058250f43d782d316810b8e11b8245210e2d020e6c327035e062c14481a3039a52c40e397b90b1a0c4c38b9685148617b4b61823f05c50c9e0d7818b03460734a5881c72f72163414483130e2e5a1452185ed0d760b8e5d182c18e2e4c94b4283090c9a0c7c0d785d9096a05dca079519042a52746ae8ad105f9073618f87010fca54d40e6428983460c4c380955f2806012c35581cd834606bc2c681cd0b1a193438b9685264a521c5f541cd8fde1f9c18986f3126e0b040e641a3835e296a0c5c325063e06bc38086f30e3247443ad887d10f6221443f86ab0fa21fbc0c583391a1a3224189961b15f1062e52d82890b1a11fc355831f062652c40d180f503161adc3608ea9039b09bc5bb94971735062e3f1883b0316073402c82e2864b0c7c07983238caa5a9a12bc0ab0e42095a190c1ff2d81))))) (q (q (q (ReplayFast.packedGroup 6 0x36c0d780110146093c08b86fb18b225c46658719063e21f443d888523a21d6c3ed87d10fde11fc0ba8c9b2b8a583cae39087233e06740dc411781b6028c5a581af002205d48c888850fde21ec3e8908f10fa1f6c34980db035e004405186f318625d1c3ad86ab0b1a5cdc08b8c1d0616467c42e82a9058e317208bc0db014630c419186fb0022093c1698b3681b706bc008817501b607ec37d8719047621f206dc117186607ec5a6830b0de6464443e887b110a21fc3ed908f0fde036c19c800f055206bc00886a30df6055ca0e8dc70b1a0a2a08bc2e5167104368c6807104fd03c62ac800e81af41d400740118022045c05180f0802300442db819680232c1400881fb01ae464418d88850fde0ce4092810d01e10496a928c10821b035c008831b03f6464444287ef0672014c0478b0b0a5e2ab2008c011160503c60d781fb025a514c10780d70de6217400883290bee03c40928177057a1c5c175810d201240b4337875b3092051409c84f31e3105de7758c3281e3028c62e870101e100460fd81af03be1bec00880f18e3221fc2fb80a317f2035c379800f2c0a46542b38b6e81af17dc38b81af05d6035c165801121e65b7c684804d044607f4c1e8af101c2060a06bc0a301ae2794297821281af17dc029808f01ae04b407840d78df6014c04787310bee062c0fd81790e324c1c096887d06be035c0bb418b80a6023ca4e801b025a088c0bb417980a6023c2fb801f025a05dc89c9903189505ae1b993a125b90586047803482ab0c7c500415389d250aa01dc2cb007657a207fd0372066150c7b040eb9baa150c71740c99c5a101401e409f97262e445b88a6516fd026689e8b928127610c8a0806c811f493c1bd8093222e4c2c3eb800f098e134c096964b013251a40f280eb240e19a439b90dd011e0b6c1948c4102c21bd407f8153167e2bdc04f81e501923e9cb7f89a482a7493c0499117261604b404c946906f61f5c26980eb240e1cdc047816102aa054a0b0c32903ca60ec4d38c271f4d055654b851d1331054e985800f0b22024c04c94692616003c2b286f5249e0dec09680eb0cd2437416d80ff112621043eb92070e6e161c26390a7081a117c24a96fd0b9103fe0f286930be226ac2fd40eb81260264a34837b249e592c096930b0fae134c88b80eb0d42023a075c00f188203ac2c8832901fe275c09ac51d184103fe0f290651f4e12544d389ab048e26a2075c32903ca2cfc57b809f2dfa3e9a04fc00f144a099c6e28155041a3d2204cc093025a4c2c2c3924f0b5655e43a384b5297d024e04c809f0126493c4b79854813f0264096809f2616003c927805501d6147463340998d42161c1bd95fb26261bbc45f812d18560262075cb3f18ea58046b8409f825a1a841bd88bf011f161cafd81a317cd019e3a4980880a7043404f805301d604b454887170ce603cc07f86fb0e3221fc09a8bb914ce019c01a8c4a80cf2a4457582190d3e1bcc754808f17a6019c5e341358df61c6443e887f152204b42f386f30d2e2acc5268ea904de2d2c535800e81ff043404f80f315d6082c07f86fb035103fe086809f00a603ac38b8673025a1a7c5488ab31602023c01a8b0281d7027c029810d15d61a7c2f393a1007a49a4ab695f506be5fa484a8a9115d64e8411082190df61c6443f820b0de603cc06080ff160a2d2c0758125149903fe07986fb0e3221ec3e8908f10fa1f6c105869f0bce1bcc0d48153287e0b1458482d301fe003c2c68b03283e291a060cb1d03522c0204fc03d0cc203ca029c161026a04345758717013e014c339409f844200f493493cd244a0302029c10d013e04d4575821904424e8401e860b02d605e4869805282f304349d08aeb0442086404f816b0c1604d401e80771c8905ae34f989d0c6661820b0c10d152204d415e816102d6529c807416b8e2e043454893a1026a2bac110925b0432058401e860b0ce605e4c4e8035065230cc81183c720490586295803c82a7464443d908f041606a4580943f058a165458a8179161904d638b82ea821b04340d7812d007a043405187170cea0e3c09a852b16dd04d632f919110fa211c38b869906c614ac300820b2b060b2c1948c3320b10436087812d0219043e0c58b2a821b5a1c01e40c1a06a0f4c1f58e16812b241404a409f8d3e07b4190409d92f24fe2036c20d1f2901960d98740801f2d44032800f1735012e38787470139003e036800f02a61c5c58783110095003e593810d173a03cc16286ad11421d5c007809f01822c3a007c06d001e1064640825316e619349d9803c821b2e6c032cb27021e0c44086809f00ca058403686f5298a05acaac410f821a2c3a032c00f0b1604340b0806d0dea1a84ad390a9013e043c188812d00c9043e036800f2b4e043c355810d013e17dc60686ad18161c3c2f696c1256a08dc0ff91312e5204d45e587210541043e086800f161e4afc44e82252c550436079810d00da003c0e68585021d073618f81f7007a08e40e68693001e093c38381dc83ef043418f81f716e623f400782f306de082c10d82152c6e4b64c628b9c83ef07dc5cc8b810a222e320fbc12d001d0736007812d0ac6043403682f1021f1d1c8688b72821b003c0868573021d04360868b8d0d3201b437a800f039a2cf418595ad15e62e620e6c175001d043647d80f30d32) (ReplayFast.packedGroup 6 0x54f484d832f16aa2b8c1198bab0c9a0c7c13040b1847e0e0413a80f301622d540968bab040a2f7452d40b18dea193c3498b57011e04b41028b790162297213ac23f07020936596824781e6193c595423f8c9a05b4b2380ab221908ee2e7810b0373230406b40a1a16e08e402a8581037207f470b848306963fec87e84cf0476370c2808113014203c470c92a313b508ee2e785d52a1908e602a8239216e387c10c94932082173c2ea950d1ff508e682593cd039a387a114c21b2095089e2408024844b008400e804f11b901a61e1806884470f0c11142218786088201ec3cf0079087e1e6803c84370f4401e421987aa00f210ac3e90079084e1eb803c84230f9401e41fd87a600f20fdc3db007907b61e4803c83d70f8c01e41db894600f20eac3c7007907361f3803c83730fac01e41b3873e00f20d6c65d007906a62a085b0833b150489f416f8a8205ba007c55b001d060e2ae800e82ff157c007416b8ac2003a0b4c41b001d059e20e800e82c7107c00741618b42003a0abc555001d054e2cf800e81d3059c00740db82c6003a062c4dd001d02a626f800e813b15fc00740958af6003a040c579001d01fe26b800e80eb0d3c0a94039a22e00e2037c5650b1d01962dc981c80c71bd442440438b0e0312016c063005a07dc2bb82130552158c02a8215008604dc10882eb03960c7c78c821f1dd1018e03f802d00aa065c0fb818302ee06b40b9402d81b608ec03192f1001e15ac11288bf267200b2031c063005a1c4c06d823b2f86133cb4c82a922466124950841f0bda569480c816880c7036c11d97c3099e00b41c38aa106f20aa4c3b91232fd900b606d823b0ac6018c154912309a201bcb4c95e72542167c0168cb700ca2a843c38399257a092c03a809d02fe587a037c0630316018c11d806502ae036c15484d1154200f418a82c10d5a1c0c397857702d601bc24f8a8f22322864434886b0b1a16642cd880f100e214c96a8629081a0a3c040835f07da10e4074942c81031344550909680cb0b0400885e300c60aa406d823b0ac6055c3568065010200f49c081cc810313440ce831722464c4cb4b8371257a0272032c06302ae004406d82a909a20b0411d931306be26444fe858d092a58bc83a406381b6023c01e8063058208ec032974f2f864bc4040801080cb036c047803d05820254008865301520584007856b058a01920b0c0db00fe2eea054c07f01b61cbc39681b903da086ca0c8bbb001d02560ea80da81030d7c007856b03be07b439786532822211c43482f5035101fe0b080da80c703cc03180db011e08ec03f8087007a0b040548315002208e40328317187a003c2b582c480c708ec2b1807f0582036c154815700c6020401e8a8f10d2211cb4580948103134489181db26260044b4b837131120672031c23b0ac601fc0ab80db0552134416081b3062e018c0e693132d2e02020e6cd4700220b0401e80650b1a55da031c0db00fe0aa489186a700c506ce268819d012b0254008419db1b628320abc1ed0aee07f203fc24f0582036c11d81570552448c268819d03660f0c0ed931300220d7c0e68577045207b40d4827500fd073616081fd03f63514108807f863601fc11341b382ae09340d9419d839a15dc0ce41b3855205a406d415783d6003c2b5819d03da003c2b580db011e00f416080a91b1200440d9989302ad07ae06d808f007a0b0438181eb043206e40548d890d5a00440d9824683d71a2c0b940db83ee15d40a240a98476075413c86a501520df425a979d03d653cc20980db078201c420240a983aa09e433980a927ea18144ce41d5ae9e0e1c047803513e602ac194826f04ae075211dc23f04761d2446442ef89ea3cba172c32905c616d461042e3a0223d642a190128237046c01e42d9880641c401e4283850600f2163d06100a900460088bae817f004405f4275802209d215dc011057503a600880e880df004403742c580226062160c01117650ac60088a8a8553004456b42a780225b82150c01117bd0a2e008893c851300445fe427f8022320a13cc01115c109be008980e84cf004460a4257802230fa129c0111265091e0088c2c847f0044a6c423b8022170a114c01111a9089600888d68447004429c4221802214f210dc0111ae908660088c8e842b004462d4213802234aa108c011199907f60088d4883f700444b941f7802229820f6c01115fd077e0088a7883bb00445d441cd802232720dcc011196506be0088c7a8353004455b419d80222a8a0cbc011168d062e0088b7c830700445cb417980222c620bbc01116b505ce0088b3082d70044573415780222a320a2c01117150486352837701d9045e7b790670a86418a087d5db001d00be268800e805b00bc016890082031a8c2f6823f2bb21aec15340db8b3e579c08f85d88023004429a805481831a5c0794053aef2003a008c0c116a600445d18a9116222bac10586fb00aa014c594831f01e606a41919333021d030602a805301b62bac54882210432082c07993a131c2040408b86fd0caa030418f8322822f03cc087c69f15d62a4402986f30a5e61345858b8716460c4434b947f276e53140b593b08203036c0298aeb043208849d098e10242015206dc0110202296c06d8054820300440b9810e81b704b45f7401183be0042051c6a304f2040413e401183f6)) (q (ReplayFast.packedGroup 6 0x5c37b891b02f1005e18b92b702a2002401680970dee262402a400f812e2b0c3f382570626005c19d40098012003c0cb400982ee05cc00480bf031615cc0a240bf85920c2c176832904ae025c02a82eb1b4e21748ab87d3038e0834383938f11f10026176832904ae025c05f800904de0af461d40098616025c12784190022357c38380f304aa002444c87d301a31f8416940bf85da0ca412b82f1017e1aa420c938905d660bc6f08675264a40b205fc26f01e60c2ca749131046e1a8405f40a98da2015204bc0f3012e1a540c540978d22094c34980110562025c05440538b1a164402940a9843a179ca2f81f12fb2048442d987d318202aa04bc5e709aa085c12180d0810f021c109803d1c35021e1148e1e80cf0794139404980ce4b14ac78175048a1a8c9c180871dfa353402481a31a824af4018811525cd021e122829680cf4b14ac792592fed0176c6981be80530b2c05440278052025c008802700ba06b4079405d80ba025c01380290cea09bc15e817a80bb025c014805d010e019a071c7b311f1034613e844d0d1903060d89672812f5d3c096802900aa030401380ed06f20b6c071809701ee084406840f78612347a076c029004e5f0c25d828b01d9038e30582db047212ec145904a818300a40608027006a038a076c2eb03ca0aec7ce40e38052015401382eb0652095c78c984300e6052c7ca40d19e3e05340a58e1b00e63e72060c02905d60b74060936f2fd1030690784cf0e7613ac06080d1317203b42f5936f17cd0346060811309d61cec02680d10c1e4dbc96b40d1b0f6009c01486728183009c68784eb0e7618542c4858105b64f340f2822a805700ac168911303f25c0cb39402780520304c29983705820044be1835f004e023c1449685025a00b415090728183133c42b8029004e023c14484cf058200e4b42812d005a0a8438180110dea41cc1af84ed012a029c09591ca81535c0cb39830680531c44c1a80a9099e00a40978129004e0af491080c1241e1ce490282d70de21cec0b240c18e220fc4b228251015b0b5c47b40a981521c44c1a84cf01820d2c0569212818302a4014920f0e7219c48fa40a98e2260d4267885705720edc054920f0e7248148fa82d7210902a63889835076e133c42b8129025e00a4275985f01120234068936f0a1247bc88e8119287500a605491170e22133c0978129306a341437882cd01ee00a49f540ad81be1eccafc40a9ae9e445c3888ac5020a19942f2873731ae183a007c00f0d3e02b2007c0a901c605dc05480c102be06bc0ba826f001e04b40a285670dee056c054415f82ea09bc007812d2ac205120adc2cb2b06082c12e412b8b220772087c08d02fd02b602a80ad025a07742948144815b01541659583015a16140af82cb02561cdc0ba9121030a0b6c0e485db0e9a370a056c58502be0b2c095815b021e1cdc0c280ad0bb5057e0ba816702be056c0b181612b05058e376816302ce0bfc346416382c6059e165812a82c7103408780a900221a6c37a8151025a05140718567214905860269139312a4234180412b82ea0c1cc3f9582821f1614062c0db018a0a54165948d1155038e1888176815b40e494640a982ea05e204ec2af060e0c0c11b831729cd003e06d8df1013a1cf4071810f052a031400786ef01520c0c1838031053a3262007c09d018a0a540ba800f02fe17440b481992ed6058c056410f82c2059c11f40e3813a043c0718167047e05fc24998fa821f092418383050dda5b6a071c09d018a0a54071976b269600c4893810e81c70274071823f036e47ba071c09d018a0a54071812b02c7563c9a540e381c634540da9619001d0316062816302fd08fe06d809d030507fe06f80cf01aa2a0a074c08102a64f42058c0a11f6a3ef41098de88143028410d803d1bd902866f282151f71001632680b1012e1c3c88e823f025a193404b80b10e1e4474074808f07de481c84d873701421bac01786410c8e00140ff848724a502860748097016202843878371061217b4a2740e984c21214050864d012e02c4387911d06121c8cbf884bb182e1ce42d981a906ea47bc26780e9261d0986326809701621c3c88e82611ff6133c85c97f10f650986326809701621c3c88e81e504c2193404b80b10e1e44741004261812e538c13090b701ae001413a828f04263ecc2a18f4a851f37442a18de684c3193404b80b10e1e4474bf8826104f30454b3942759bd6084c7db42618c9a025c058870f223a5fc4c128c172bbe05b2074c0e9203108064d381ad13550286326809701621c3c88e83830711025e04b83810402193417580a0812f004437a849506be03cc0d6808f012e062c0bc93c7025a07da04bc201002203cc0d6830905d6025a100c23f264a02c41c1837107de642c184864d099e1c4ca2481131ffa00c4100951882db025407840b1816205b41c09684848f563c79184c2847f0e04aaa40b181e608fc058864f165902c611f80b10702091c63b40b18162098211fc0b1047e098625d83871b1908fe05885af07fa0e0411f864f011e54f484d832f061209843628b57063e09d4a1f88a50fde09e419f814f00a909e671390af1c0d09d62c694e31726051c31742618e0e1a4c327953d21360cbc571849516ae0c7c2628e2b04c20cdca9f8faa84c34afc847856d00aa053cabe423f811e) (q (ReplayFast.packedGroup 6 0x304c0108f1b03da07ac70b402180120b2c16e801f0e2204b46f890ff15624cea00fc055279a0b2c0df812d015600ec6e1401b8a1a142caf18044800f002401582cb003602ac38892870026591c01393cd037e37c400f9501052e5d948d68be1057a090445593090776016c003924508c2015415682010041007e004801305d21cdc00d80ab0e2200ac00f82cb250e591c9e681bf01e6015403082ad0d8a06b400593e92866048c5d1402b8012004c00d80ab2c8e0b2caf48025830a079200fc2db00370024009964500120b2c16e804d002606846f8801b0e1e0efcac6968d019e4774167401ba50e5d7cbb894eb01be5da4b314013859606fc00481a1059637c400980ab0e3e0694012801b0ce25f3401a95a5004e0894098401b80120094165801301561c7c0d280270e424f340d086653226491444a801b008604c4023804501be578c00f91ad02b233b4a9781e500aa5bfc010cf0b04c9007e00482cb002602ac38f81a50e420094c89801b0342010c02295e30a1a3fd40cd8895004e04c40238619279a007caf4802b0bb6008402a402b8012007c95b8317059657a400980ab322622543908025003601fc0d0871f034a010c01380452bc614347fa819b0262011c26386650c324f3439d856300564ad40c6840d004228744cd8aad13a6429c85889f080430af4030800b2dfe37646d780f300ae1ac40f4401f80120b2c00980ab322622543908025003601fc0d0871f034a010c01382bd008a578c2868ff50262011c01484c70cca49149e681510182007c39d8563256a10342a5882d0042018452180f3156615b2010ca1d1336274c445401f857a0b2caf193cd0e7a46ec2ed867d2cc2007c675831d039a39447568020808b0a6498440439be200d649788aa8057002439d82cb002602ac38f81a50e4200ac01a8583048e5fc495b82a30532011201ac4bb2cc242ec98482990a1100ae00495a7215212ea012c2db002500865569016803f0cac6754013803e004c004807505960b746f8867121921c3c2f7828680274f34009401f85960b749e6860b002708ac004803b025a050c0f2401180121ce401385870b02162404a80130e461b9c37486f90e1e2b7c0f28011003e1254010909b015e2b8c9b08bf9004a00ac01a85951f823e3c3628fc2806b07944328595006a36740378ce4806b16546ce912f00de31ca015cb4f172600ac6b78c65063e09aa015c6ad1f8a3e4c3278c06804b158c4d389ab1352096c01286f50c9e1ab44368b4e803f002439c80130e461c3c37280270e76007c01a840903fe5e4200fc0090e72004c39186e70e5616240088581004e1c3c15e80ab1972007c86b4025935626a43568563134e26a412d86f50bc61a6c2ca802500560c448e5402b8b2a2b7c28e84cd19922abc61c8091026e20c472b81bf167d00964cd91ca8027002439c80430e4e1b9c00880090e72010c01380950b0216240f28013222e481c2c382bd2c965e040948d09224200ac0b7809704562b7c1fc921105ca033c0124043804e010cc05805509ce0024009804307f210042c3858922ea13ac2c081e5222e1ce49038095004e004415e8545012f2fe409c8a430dea025c432987101b229d204bc0f32dfa09a4a9284a100dd010e27585890b0207942c3802709ce004415e8043019254f40a3805500c203cc09c851d2a49010e004871f0e72004c90380270086075c0a380df2a99010e0048587012a41a42c4801309ce0044b5882bd0e3e0b6c2c081e50e72481c01382d7025204bc56f954d1e52037c79182072ce60c0c5db89d7155a0b8a009c1210012025c2c087390b120794013873b0e4e1b940098042812f002439c81212a6100462758010803f5c74033401189da1cec989875927a6004400f94ad012e6434467409780121ce4013872b21a60794021d64b0455008600491170975007e00484ed012a1ce4989875927a6007c395802715be093c0f2964b004203248ba81e52dfa22d2010d64b056e08aa00fc2db001213b439c873b004e007c391870f004204342054021a79a0a0a00fc00909da1ce4013801f01565e0200fc00909da1d649e98739004e481c00f976122ea033c06483c106ae006e00d8008803f00242768739240e1cec3ac93d3002235540138ced05264da45f080c907820d5c00dd78105ae1c7c37840118012009c01096970e761ce4008920707060104026804719da09f4149928317c20f040644011ad2e160439d801f003600740218021004e01040268047002233b413e83b90526471a01ac0090e461c3c1414011809e12ec06440098012009c0088035270a00e44f997e9015609c201ac009002200e413782bd006a0bac12b9782805b02240874011812e02a40168010815303b404b80a8805b03b413f40118542004437a802d0e6a1fbc07b81df020a05da07bc0ed02ee004408c80f681db051409580490012023c0138257264a19d4076414582560124194412b8012023c01380ab04de4c9433a95428243009c05540a982ee01240fb8197054e09fc00886f5005a1cd43f780a88233099c150801104de07dc18b86f50636065c0c592c3046e097a082c26f058d03de079802d0dea246c0bb40ed815640b205fc02f02d9025e0968008802f15cc448874f109620840ec400fa97a5eb48ef400981e6051400481f702ee0024016800f0092) (ReplayFast.packedGroup 6 0x12dca4e4081801201d41899117011e009c0e885710102021c59285b70b2620fc28e89dc810f0aacc7c8c5681031bd44f0851d18c501d603a8313010244bc041c1cb04090206004858d063e004488b808f004e02042ca80830dea021c5138d250d324172043c0090ad61c1c18f83130022445c04780270e8e5a242ed9585142a00ec6938797194d020e0048a291ad61e5c3a39689194a00ec2ed40818012163488b808f01ae05440408083298e28e44d38181294252c2041c6f529922dd434c96fd3021020600480110e8e5e3c11d85da80eb4ffc2c6859101ae054417c406d969a01b403a8b832f322c8a03acb23001201d437a8b4d063e01b42778313000202ac02a81cb041e44bc8ab858d28d24ec203ac00900da13bc5a68313170a03cc0fa806f309a31345c3406f80121a9c3a380010156087415a406d80da0bc42b5805d16fd01b6591805500da2e140798b7f00122d340e58313063e52c488587e5170e423c33292bf2c8e1aac5c1951f024501b65a686f500aa2c8c0e5820f3021017600487110e8e020403f81532f950166585869b1709015e71e8e390a86375a028d16f017d01360ed80bd16e900d606d8302803f27fc5c2400396ae58dc5aa40018002000c00f8ba5006a01540138529170d00d600f8001000601545c9851d17490006004955b0002016c01a805d204600d49e68e13009a3fec03a404d806a4f3402c8e128003016c01a93cd1c2601640048057009a009c01a805b00ba408c03680010006007c94184bb08aa01bc5628051006a009c9e68e1322e201d610c902480df00d4755900903de3f42036c009281e08b409d937680bb016c01a93cd063a384a026c05b006a4f34709804d063a408a026c03500b64f34709804d204a16bc02cc1cd2051013602d8035279a086470940038006016c02b86190466000401a804d205e585c30e8399205a4b94338404d8c32013424886bc809b00d49e68e130c32409410d8ae32051000e00480570c3208cc0008035003e000c27792052c8a1ce4026912700b24c14817961705220eb41fc927f07ea14040d48fcd1c26610c81190291e320394969847326be1d747af87f102ae3fe481340598c3200d406f819b037a07040db91ad0d7a3d7c78c8f95201240bcb0b8111029603d414283f5031e11cc814404d8012000c388805702ba01647828db5065e0ca487181bb21e6444c02693c080b3002430c800300b25914011802700ae08cc0008035003e40bcb0b902b075a0fe493f83f508fe384c8119029006e16f45c18ba306ce244202cc009240a1cdc011871109de015c119800100b200d486086bd15c6037c79183ad091a40a4813902b20125204282868d0b7a03e4142828d00fe5b7c23b819d1ebd000e30c8057006a01b400186bd1e46124c2488c02800701b402b86190466000401a801f00ba27b40378149091e16ccad1902f204e48740cd8f950522187423c9023000640b41fc8e1280df002430c806d00ba27b402b803500de1e6c7828f5f204e40ac2a1816b03061b9cc39406f80da017402b86190466000401a806f0c3a01d478c84f3205501d602b823300020a444f6801f1e460cbc1e0921d033606ec0da835502d603fc009904d208e3e7c1fc84790006276a037cf2509e6413a02ec0570c3208cc0008035003e585c782814900b901b630c806d00ae00d400f86bd171e2b8c7918493010d01b6b25806d00ae18641198001006a007c0a48b8f205e585c30e848f205a568c1fa950e80db015c30c82330002007c03689ed171e01bc03a861d0b7e41342e383f5209101d62df904e80df015c01a8075205e01bc7d1407580ae18641198001006a187403a83f907ea41f40418087af4640aa041c0572b1e0cbc161819b036a402c7748ddf1b8603ea03ac057006a40b47d0806f836a0cba036c0570c3208cc0008035003e40fc5c79617000216fc19781b51f32188c7d1405d800240fc2798f1c80b7001c194405780aa007ca3a80dd019a015c19490f3242201746e14057806a01b40714035a3660024879804d062e4b0c0fc92b7022a001c6f88035251619ac96b950b0e5500d618b96df2585007e004801f006a0c5c02b910d0cd6016c95b92c31be204540fc804d31c200c404195a73071016e8d9803480af00d400391b2808b01140ea831d1c450116710821920a500d6004801f287600d4b2483292b1e484401d822a808700241658747031a177a01dc2cb117900d600480552876592c049402180121d1c0e4401f80121d1cbc0401b857a18bc09c82e2802716542c88b8e800f4f34165801b000e57a408588c0800f004c003401b8036010a009c009003602ac009910d003e5bf2003c0090036008400f800700260b2c6f8811b016200d422084510e8e5fc498495df022a4a64b39807501e1006e004801f000e0b2c38881bf003500d622984510e7900860048013006a591c010801f000e4f341314035804202ac01a803a808702ac00380130086021c82040438156004c02180870156001c70b40438156001c1098215207900ee00f800700260b2c0df93cd00aa0794b7e8c13014237a41098fb4806b0024009910c8043002400980210156443425d40218012004cb2384ba803f0024165801f004217cc6c54021804206846f882db006900ae0e98b28804301549e682cb037e04b400380130076)))) (q (q (ReplayFast.packedGroup 6 0x9c989964b0dce03b404584011b8a0152045d6f9008901ee00980271ff604842699312809700542e781450c5e120c025407580ea01ec041c0150b02004c2eb812b004e0244096804f297e040c064407b80ea0ca400a8027028a022c02780830c5e04ec660807a8117004400a802709da00bc9f38adf009618ba03ac0670652009c048964b01163304096908b00ea37144d2408b8026009c048964b167e0ca43178097025a2f8c52c4067acba004e04980d90026019c20382d9025e48ba033c7370252024c1c18053015a13a40c4401381260364009804b090632e401380df028e3c8c06780d501ca02b407193e721ae102c27482072586039a009c093011e03640728737075e004c045808d018e034c09693870982494c0334013802a039405680270bde038c16686f1005e04b404d80f90342004a07cc01527e2092c009c32915be46ccb7e80131f4d039e194868f00a9038e0498739047903860e98c6e80db01b454a40c381160054b8e829f19e212cc0618ae31d5e03940be40ab96aa55fc5a0404f86e2009c00a804f078216bc940811b27cd013e8a0804e800302ac00040c5b1ae000202fc05f000103060718000815b0384000408185aa0002029c2d70001013e049808f06e200e4274804f00a602049ea810b24ee06e2040c00101c600440168073800204a4056405381260dc40478073044e014c20440738126023c1b8803900a64f54002810b118249dc054803b2366045a029c3fb025a009c0f280810235005602980b30126030400a8053016601cc05a838f019218e406280f901ce38240e6901681f3031402980b300e6005405a80c1071e058407c8e31063238da07cc053016600540e6801881cf0af4862938717c2476408040c580a602d40598f0b018303040f285830d4203e2060c00100a6039c93540158216014c05990cf0182031400a89e301210316000805301660314241947b01ce0ef2062c0530166433c06089e300a602cc04840538002014c06080ed01ca1cdc0f28aa90322233a029c053018203b407281c280a7049402981a71699014e06080ed01ca046417881c700a601665858b2300b22b94aab4053818203b407281e5024a050c1788739038e014c188957516024adc062831f05f5014e06080ed01ca046402981530dee455c18f8b0082a714a44e940538dee055c1a087e710ba530c34b815317f2014cbfc411980021cdc16d8118824b030407680e528ea0afc0a182f1038e2e0c37b816502ce058c09280c101da03949df95570d5608d4537412598220494a74831f298a1afc80a416786222c420b2c0c101da03945a9416398e62f0434b951682c302cc319826d01910556072815482bf37d418e8fd280fb1a5c0e58ac300f905765a781c513462a020adcb1516ae055e15780f282a7290c63c940319d104c609d807b0261054607285da8293283413b80b6828b009cb054143ab1e4a5209dc13b039a087c711413b9c4a086482d41318262416c0ea905482630c3410f905281b3039c00040ab81b202aa095c48f0097004401383c1243a3852004c04b0011048e0ae800882430acc00440238046002208fc3950011017e02f800882375e84004411985360022088caf30011043e88e8008821b591c0044109aaf60022082d5a7001103fe89e800881f753d400440f9a5e6002207bd3a5001103d68fa800881e3481c00440ed8e460022073c721001103963a3800881c71c7c00440e18e3a002206cc711001103063878008816b199400440b38cd20022057c66b0011026e16d8000813300240119647174501760049647013101065c783b1174900ce0368a52803300cc00082d700ba16dc0578019037e068495b80250166422c8c9918d0082033c55f80db0b2206a47a28fff1f76407c0a5809a816716dc02e80af00324adc012800105ae06fc0598055029a053c77840b38b6e01740578019256e009400082d7037e37246f4814b00a902be00082d700ba02cc0df80af00a9017602a85b72b1e4a5419482cb037e02d402e8ef0816b01540e98529169902a6194958f0075026e170833513b100ce054805501660b2c0df80332b1e017401d8ef1029e422c6e4405d859605340a588bd211637a2019c1a100aa4adc0578033029601747bf82e100862ca202ec055029a06c404d8e0305c2061408a8b23165259cc28b805d164900ce02a80af256e06840008f07016a06c408f8e550136372407380332f820b6c460875f1dfe04243d48f1304b24d6204dd0d90206026a05ac0551de2053c6e4918d00863c4c19a8b52815f02bc79540b380aa0ca48d980b31f4a053c1068e24816702bc8fd8f2a815f05340a58e2522823e92054d3cd00b6001c02a91b31c4a05340a78f2b23f63e92034c069265e0882050c13d02462e0a028c0df019e03842428050812f002404a802f09da0dc40139207056627b405f4093804e02460558000810f0004048986681070044013958d2e45020675781b7251901d603a8009163a000488b808f0106021c37a88ed16ae2d2c0798aef010252742bb80b31666024616d81a1125d021e004911716a9020e004913d0103009c5a782050a3a2d4a03ac009222e01d404080830dea2caa041c08701060242043c009222e023c043409180120c4c0478091016a52da048d15710ba1f9c07983171162238c8d98b291602) (q (ReplayFast.packedGroup 6 0x5e0008009001a001c0578ae501e60044001831f0166007c02a80d90c9a06aca2c9637114a2c4c3f780170676074c0e58ba314b6161484c92cd2d26055200bc0f30022000c18f80090c9a06ac0068007015e58dc589831302ea296a006c05500220ca4001831f0e0e03cc004800d0036005c05394592c6e227c0558b410faa071c10682c905ed005e000831f0166007c5728bab16861a4c18580b301b219340328ba5002e0ef45bc401b800200249e680910ce20ae400a942b1b8a057c0228081076e4862006c00100aa0024057800d027a00ca006c0010022000c18f8009016a1c1c07980d9236a006c5c38b4316f21bdc18585730d2a003448d820301a1006e00480d9236a01540088003063e03cc00d87310d221a54885810503a62dd200dc0a7001202bc0088003063e03cc326926d027e09ec05e811104d1000e00880f3001203643268023149a009cada801b000602bc05a8b5724da46d405e8b4a8007000402a8b4d000602cc09e402780022d34383864d000e0b2c05980af16ae2d54001884f0d260c5c16f8873099600d2011c001169a15d40118007016602bc5ab8b550006018c18b92c52dcd008e0008b4d0aea015437b8707018256d4599830f0592006c39a917f308a145c101858d169e0b9c03f81330a11006e0008055169a1a4c00d8b548023000400882f1004615d42b98a4916421a84082402380022c8a008c001164603cc00886f7163a2c04188891b055e09748d940118002002406c80110ac62c8c2b990d11641004600080f30012015459180111656006e057813c80232c74008830b06262c6c0ba8a4880230004591864d00c643bc59680b30175003e596831f16ad002602a80110092006c00080f30022003c086800900de047c8d98023005e145c00f8b87170a17e45064023800204340118517169e027c1858b3a804700040888032801f00040148023167e2bdc00880f3001e00045c18517171d003e0008b830dee0c2c17884ef01ea1cdc5948099059202dc3498041174a604c6a7800e8047000417880f303a614a40138023000200ac18595c70fce09545c2402b80022ce2013c001004e147464f4027800207cc5bf401181e6004400d82bd004e043407f802b005a093401781370a2e00045a680ff049a039415e964b1b2a00dc084806117f2422c0e484b90ac6161402196b700d900de054831f1e1900be086805d0c9e2e42016d64b1e2e052c0a68f9122823842015c0010036009c07f810d01ca0044a538a430272056c08383bd04d1009e013800100532d342948b52804f00041788011004e1bdc0148693005a0abc18894e5298a00aa016c0270a522c42014c6f714862c4c00082f10d2e0c44a6280e129c9009e00082f100222e0c0e9805880370004048810d0141004e1578da51235004604d93f4800b1bdc165825d013a159c06d40018026000401380f10121000600d8011021e000400880290036043c00280f7010d0046008802f2df24dec017801100ee00fc0138037077e04b400d802d02ba26a401c81b31fae3b1480e82592e7a096a016c011004e00dc1df802f005a012c01e81fd1f6900f601681fb007a575c7d6404b805a006c7de821f1f7100e609389aa806f004401780cf00f1004600880290026006c076809b09da0dc400280f7034224bc5f3402f804e0244017802900360014013801109da5a5c1b8803700725e4201bc029002213b41b89697005e001401b803981aa037c791823104f23c8c95b8004806f00dc009801b01da1ba404780052a7a4c2201bc029002213b41b89697011e00140448115006e00c2017c029003600140138095005e035c05f89ed0126023c65b840900a200de260958f130900be096802d0036009c017848f00a2124c01b80b102ba26a40d980a720f641e410a8e40806f006c0138cfa805f001401382cb2d9100b60168589005200ba016c029005a00be276804f012500b62c081e48053004c07d801b803613a40088029005a0304049838300e500a6049801b018204b42748371000a37c45f38129040e00a200dc011000a026c0d08df1125e6162002c01b0b6e070c8d98027003616dc0028adf2c9633041948055002200bc27697071b890016049801100360ca401b803920ca00140e78591005d00e601b801b004e164c61040378126006c1948027006e592c025906500723712025c027006e04d400d40378126006c19489d70b6e009c27190651f4e00e471380ef000a0fec82b964b006e01ec0344005a0ca004400980ed045e1b9c00284ec80730044009840107fa5644076401ba366009c048802700962d3c009803901e2023c5c9801b00ae019c59f8d6b18c2349418586f50d321c1c053937f0ad200bc0a48d2880af009c0418b8e80370044013804b002603c45c9808f0652138c03583fb07ea10040e78b8f005e134cb2584b9044e01546e288c10b9e5d8c096801b24c2078c5718fef044620943fd8edf029a03ac6fe80572a8a38aa035c0110026009c27180ed0dce13b4b25804f000a0ff40358f2f1c523ea411180ef033e209403487812c21012e194802700ea012c049964b00f7023c013807b07ea4d94317407b8022004c07686e709da0fbc00282ef20bd012e19480270b02012c0a8807b0116001404683fb01210236013905f2c960bba045c5810652012c0a8807b0026) (ReplayFast.packedGroup 4 0xaf40798b5702b62e1c58a8f0d0a52004c0a68ba50ac600847034017800a0af402a800900b6563c05480170166422c03080a702b50066004801900b63c8c15280b30d79006600d80551b8a030c9618018803700249e6908b01665c7200cc6ab000a0af4001820b038e030c8a48fc9160a2c0458187072afd005eac780a92116002a008cf31029605347d591411c55003602a92a324164adc8d987b3232647ec715814f1f550016000800900be0014089800c800b000400480d92436006400280b30d4605c402a804923660ca4001820b2f7603046e2801700a6064cc1c8011036e082400e94848033000c1058071142d005e00480d92436005cb9e81e72189005e07e819503c100460008055009246cc19486a30006082c06591ad05025cf46e281592ec5003635180050006082cbdd926f0282048c06e91ad2ae65cf4121804700610016000800304165eec02a80f300120364003805b279a02448d98005002a0ae46e2921b0bda028c08e824324de050401880cb01be46b4b9f973d00321764052804c800b001c8d9800304160024338800501b24ac406085e72e824b9422480c4800b1a9c00480b5015e5c7405c80850bce5d040c38130800700040088003063e03cc004800d00aa001c05980af003e005c024815b162a01f452e83110009))) (q (ReplayFast.packedGroup 2 0x2cc08a800f014e004c005803b0362061401280cd2ce603a2005c001256e045400480070166017c02980c1034a4b0c6f881a1001653ec678892f00fe037c45596728027000402f8007018245ac1fc91412116010c51d401180aa002400c80170022005405993cd1b89004600080550032005c00880a7000a) (q (ReplayFast.packedGroup 1 0x600080030f66037c06e800500aa0024a53813d01661af40ad80a70019001e8fd800380020154001820b0012036400883172366001c6f892b700be) (ReplayFast.packedGroup 0 0x191f700aa000c90592a3256e46cc0038005057a00047c3814f1c0d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34538 : (runProg 6 (evenMask 217) (s34538,get4 s34538 0) p34538).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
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
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4157 := (m.poolC true [19, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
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
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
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
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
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
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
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
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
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
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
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
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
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
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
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
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6189 := (m.poolC false [10, 23] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h44 h63 h64 h74 h76 h84 h90 h91 h94 h96 h108 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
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
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34538 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3647,Z7634,(R u1 Z3 1)⟩,⟨(R u65 Z851 65),(R Z4841 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1863,Z5269,Z1863,Z1863⟩,⟨Z2586,Z6811,Z2586,Z2586⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3861,Z7847,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,(R Z4955 u91 91),Z1129,Z1129⟩,⟨(R u71 Z2007 71),(R Z5511 u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u117 Z2758 117),Z6945,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4162 u20 20) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R (R Z5058 u20 20) u84 84) u91 91),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2233,Z5675,Z2233,Z2233⟩,⟨(R u57 Z3022 57),(R Z7217 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z677 u10 10),(R Z4610 u120 120),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨Z1752,(R (R Z5149 u20 20) u84 84),Z1752,Z1752⟩,⟨(R u126 Z2386 126),(R Z5825 u120 120),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3422,Z7421,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3710,Z7730,(R u65 Z23 65)⟩,⟨(R u90 Z910 90),(R (R Z4865 u76 76) u120 120),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1919,(R Z5422 u91 91),Z1919,Z1919⟩,⟨Z2629,Z6848,Z2629,Z2629⟩⟩,⟨⟨Z290,Z3884,Z290,Z290⟩,⟨(R u71 Z1172 71),(R Z4976 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2044,Z5543,Z2044,Z2044⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6981,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4203 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1564,(R (R (R Z5091 u20 20) u84 84) u91 91),Z1564,Z1564⟩,⟨(R u44 Z2251 44),Z5712,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3115,(R Z7254 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u7 Z713 7),(R Z4741 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1787,(R (R Z5170 u20 20) u84 84),Z1787,Z1787⟩,⟨Z2429,(R Z6409 u28 28),Z2429,Z2429⟩,⟨Z3470,(R Z7451 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3762,(R Z7752 u28 28),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1054,(R (R Z4891 u76 76) u120 120),Z1054,Z1054⟩,⟨Z1951,(R Z5443 u91 91),Z1951,Z1951⟩,⟨Z2660,Z6868,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z315 7),(R Z4014 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1232 u96 96) u120 120),Z4996,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R Z2080 u120 120),(R (R Z5595 u96 96) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z2882,Z7016,Z2882,Z2882⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4369 u96 96),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5109 u20 20) u84 84),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2295,(R Z5740 u120 120),Z2295,Z2295⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7277,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1817,(R Z5215 u91 91),Z1817,Z1817⟩,⟨Z2463,Z6753,Z2463,Z2463⟩,⟨Z3531,Z7486,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3823,Z7781,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1101,(R (R Z4919 u20 20) u84 84),Z1101,Z1101⟩,⟨Z1972,(R Z5474 u91 91),Z1972,Z1972⟩,⟨Z2683,Z6921,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4131 u20 20) u84 84) u91 91),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1358,Z5019,Z1358,Z1358⟩,⟨Z2131,(R Z5632 u96 96),Z2131,Z2131⟩,⟨(R u57 Z2947 57),Z7185,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z632,Z4478,Z632,Z632⟩,⟨Z1723,(R (R Z5129 u20 20) u84 84),Z1723,Z1723⟩,⟨(R Z2347 u125 125),(R Z5786 u120 120),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3353,(R Z7354 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R Z4807 u76 76) u91 91),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u44 Z1833 44),Z5247,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2507,Z6784,Z2507,Z2507⟩,⟨Z3596,(R Z7590 u28 28),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3661,(R Z7688 u28 28),(R u1 Z7 1)⟩,⟨Z859,(R (R Z4846 u76 76) u120 120),Z859,Z859⟩,⟨(R Z1869 u108 108),Z5286,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2599,Z6831,Z2599,Z2599⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3868,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1139 7),(R Z4960 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2016 71),(R Z5515 u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z6961 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4168 u20 20) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1499 u125 125),(R (R Z5062 u20 20) u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2238 u108 108),(R Z5684 u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u57 Z3032 57),Z7225,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z682,Z4624,Z682,Z682⟩,⟨Z1756,(R (R (R Z5154 u20 20) u84 84) u120 120),Z1756,Z1756⟩,⟨(R u126 Z2393 126),Z5855,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3428,Z7436,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3729,(R Z7736 u28 28),(R u65 Z30 65)⟩,⟨(R Z940 u20 20),(R Z4870 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1931,(R Z5426 u91 91),Z1931,Z1931⟩,⟨Z2638,Z6854,Z2638,Z2638⟩⟩,⟨⟨Z294,(R Z3974 u76 76),Z294,Z294⟩,⟨Z1182,(R Z4981 u96 96),Z1182,Z1182⟩,⟨Z2054,Z5557,Z2054,Z2054⟩,⟨(R u126 Z2818 126),Z6990,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4223,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z5095 u20 20) u84 84) u91 91),(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,⟨(R u44 Z2255 44),(R Z5722 u120 120),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R (R Z3121 u108 108) u122 122),Z7259,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4746 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1793,(R (R Z5176 u20 20) u84 84),Z1793,Z1793⟩,⟨Z2440,(R Z6557 u28 28),Z2440,Z2440⟩,⟨Z3489,Z7459,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3778,(R Z7760 u28 28),(R u65 Z67 65)⟩,⟨(R u117 Z1064 117),(R (R (R Z4906 u20 20) u84 84) u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1955,(R Z5448 u91 91),Z1955,Z1955⟩,⟨Z2664,Z6903,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z319 71),(R Z4030 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1248 57),Z5002,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2086 57),(R Z5601 u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2891,Z7022,Z2891,Z2891⟩⟩,⟨⟨Z551,Z4391,Z551,Z551⟩,⟨(R u1 Z1672 1),(R (R (R Z5115 u20 20) u84 84) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2319 u61 61),(R Z5750 u120 120),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),Z7298,(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨Z761,(R (R (R Z4766 u20 20) u76 76) u84 84),Z761,Z761⟩,⟨Z1821,Z5225,Z1821,Z1821⟩,⟨(R Z2478 u64 64),Z6759,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3547,Z7503,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z163,Z3827,Z7795,Z163⟩,⟨Z1106,Z4925,Z1106,Z1106⟩,⟨Z1976,(R Z5481 u91 91),Z1976,Z1976⟩,⟨Z2700,Z6926,Z2700,Z2700⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4138 u20 20) u84 84) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1366 u28 28),Z5029,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u74 Z2171 74),(R (R Z5640 u96 96) u120 120),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u121 Z2957 121),(R Z7192 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z646,Z4524,Z646,Z646⟩,⟨Z1733,(R (R Z5133 u20 20) u84 84),Z1733,Z1733⟩,⟨(R u62 Z2356 62),Z5794,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3372,Z7364,Z3372,Z3372⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R (R Z4823 u76 76) u120 120),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1837,Z5251,Z1837,Z1837⟩,⟨(R u121 Z2541 121),Z6788,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3616,(R Z7595 u28 28),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3675,Z7699,(R u1 Z15 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4851 u76 76),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R Z1894 u53 53),(R Z5295 u120 120),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R Z2608 u122 122),Z6837,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨Z267,Z3876,Z267,Z267⟩,⟨(R u7 Z1148 7),Z4967,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2022 71),Z5532,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2772,Z6969,Z2772,Z2772⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4178 u20 20) u84 84) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u62 Z1515 62),(R (R Z5066 u20 20) u84 84),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u44 Z2243 44),Z5696,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u121 Z3047 121),Z7241,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u74 Z689 74),Z4686,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1760,(R (R Z5159 u20 20) u84 84),Z1760,Z1760⟩,⟨(R u63 Z2404 63),Z6057,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3445,Z7442,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3737,(R Z7741 u28 28),(R u65 Z34 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z4876 u76 76),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1940,(R (R Z5432 u91 91) u96 96),Z1940,Z1940⟩,⟨Z2644,Z6858,Z2644,Z2644⟩⟩,⟨⟨Z298,(R Z3982 u76 76),Z298,Z298⟩,⟨Z1202,(R Z4985 u96 96),Z1202,Z1202⟩,⟨Z2058,(R Z5574 u120 120),Z2058,Z2058⟩,⟨(R u63 Z2833 63),(R Z6996 u28 28),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R Z4315 u91 91),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R (R Z5100 u20 20) u84 84) u91 91),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u44 Z2259 44),Z5727,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u62 Z3192 62),Z7264,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R (R Z4753 u20 20) u76 76) u84 84) u91 91),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1799,(R (R (R Z5184 u20 20) u84 84) u120 120),Z1799,Z1799⟩,⟨(R Z2451 u127 127),Z6717,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3501,Z7466,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3786,(R Z7768 u28 28),(R u65 Z71 65)⟩,⟨Z1077,(R (R Z4910 u20 20) u84 84),Z1077,Z1077⟩,⟨Z1961,(R Z5454 u91 91),Z1961,Z1961⟩,⟨Z2668,Z6909,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z324 71),(R Z4044 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1279 121),Z5006,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2115 121),(R Z5609 u96 96),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2902 u64 64),Z7028,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z599,(R Z4434 u96 96),Z599,Z599⟩,⟨(R u65 Z1695 65),(R (R (R Z5119 u20 20) u84 84) u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2332,Z5759,Z2332,Z2332⟩,⟨Z3326,(R Z7322 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z774,(R Z4777 u76 76),Z774,Z774⟩,⟨Z1825,(R Z5235 u96 96),Z1825,Z1825⟩,⟨Z2490,Z6764,Z2490,Z2490⟩,⟨Z3572,(R Z7522 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3832,Z7801,(R (R Z188 u76 76) u84 84)⟩,⟨Z1114,Z4930,Z1114,Z1114⟩,⟨(R u7 Z1986 7),(R Z5489 u91 91),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6931,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4144 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1469 u61 61),Z5036,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u44 Z2194 44),Z5663,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7197,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z651,(R Z4541 u120 120),Z651,Z651⟩,⟨Z1740,(R (R Z5139 u20 20) u84 84),Z1740,Z1740⟩,⟨(R u62 Z2364 62),Z5800,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3378,Z7383,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4831 u76 76) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1847,Z5258,Z1847,Z1847⟩,⟨(R u121 Z2548 121),Z6794,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3620,Z7603,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3691,Z7713,(R u65 Z19 65)⟩,⟨(R u90 Z899 90),(R Z4859 u76 76),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u117 Z1903 117),(R (R Z5418 u91 91) u96 96),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2613,(R Z6842 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z271,Z3880,Z271,Z271⟩,⟨(R u71 Z1165 71),Z4971,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2036,Z5536,Z2036,Z2036⟩,⟨(R u62 Z2789 62),Z6975,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z4183 u20 20) u84 84),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1554,(R (R Z5071 u20 20) u84 84),Z1554,Z1554⟩,⟨(R u44 Z2247 44),Z5708,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7248 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z702 u94 94),(R Z4737 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1764,(R (R Z5165 u20 20) u84 84),Z1764,Z1764⟩,⟨(R u63 Z2418 63),(R Z6309 u28 28),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3452,(R Z7446 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3754,(R Z7746 u28 28),(R u1 Z41 1)⟩,⟨Z1044,(R Z4883 u76 76),Z1044,Z1044⟩,⟨Z1947,(R (R Z5436 u91 91) u96 96),Z1947,Z1947⟩,⟨Z2649,Z6863,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z3999 u76 76) u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1207 u20 20),Z4991,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2074,(R Z5590 u96 96),Z2074,Z2074⟩,⟨(R u117 Z2863 117),Z7004,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z514,(R Z4334 u91 91),Z514,Z514⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5105 u20 20) u84 84),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u44 Z2263 44),Z5733,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨(R u126 Z3202 126),Z7272,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1813,(R (R Z5209 u91 91) u96 96),Z1813,Z1813⟩,⟨(R u44 Z2455 44),Z6724,(R u44 Z2455 44),(R u44 Z2455 44)⟩,⟨Z3517,Z7472,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3795,Z7774,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,(R (R Z4914 u20 20) u84 84),Z1088,Z1088⟩,⟨Z1966,(R (R Z5461 u91 91) u120 120),Z1966,Z1966⟩,⟨Z2674,Z6916,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4122 u20 20) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u90 (R u74 Z1322 74) 90),Z5013,(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨(R u121 Z2123 121),(R Z5625 u96 96),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2939 57),Z7036,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z621,(R Z4443 u96 96),Z621,Z621⟩,⟨(R u65 Z1703 65),(R (R (R (R Z5124 u20 20) u84 84) u96 96) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2342 u125 125),(R Z5771 u120 120),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3339,Z7344,Z3339,Z3339⟩⟩,⟨⟨Z782,(R (R (R Z4800 u76 76) u91 91) u96 96),Z782,Z782⟩,⟨(R u44 Z1829 44),(R Z5241 u96 96),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2502 u108 108),Z6779,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3589,(R Z7568 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3854,Z7826,(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1124 u94 94),Z4935,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1993 7),(R (R Z5496 u91 91) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u117 Z2748 117),Z6937,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4156 u20 20) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1484,Z5042,Z1484,Z1484⟩,⟨Z2226,(R Z5669 u120 120),Z2226,Z2226⟩,⟨Z3018,Z7204,Z3018,Z3018⟩⟩,⟨⟨Z660,Z4582,Z660,Z660⟩,⟨Z1746,(R (R Z5143 u20 20) u84 84),Z1746,Z1746⟩,⟨(R u126 Z2377 126),Z5818,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3385,Z7396,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4836 u76 76) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1854,Z5262,Z1854,Z1854⟩,⟨Z2576,Z6804,Z2576,Z2576⟩,⟨Z3641,Z7613,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3649,Z7641,(R u1 Z4 1)⟩,⟨(R u65 Z853 65),(R Z4842 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1865 u108 108),Z5270,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2589,Z6813,Z2589,Z2589⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3862,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),(R Z4956 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2010 71),(R Z5512 u96 96),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u117 Z2761 117),Z6950,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4163 u20 20) u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5059 u20 20) u84 84),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2234,Z5678,Z2234,Z2234⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7218,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R Z678 u10 10),(R Z4611 u120 120),(R Z678 u10 10),(R Z678 u10 10)⟩,⟨Z1753,(R (R Z5150 u20 20) u84 84),Z1753,Z1753⟩,⟨(R u126 Z2388 126),(R Z5840 u120 120),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3424,Z7425,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3713,(R Z7733 u28 28),(R u65 Z25 65)⟩,⟨(R Z913 u84 84),(R Z4866 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1924,(R Z5423 u91 91),Z1924,Z1924⟩,⟨Z2632,Z6849,Z2632,Z2632⟩⟩,⟨⟨Z291,Z3885,Z291,Z291⟩,⟨(R u71 Z1174 71),Z4977,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2047,(R Z5548 u120 120),Z2047,Z2047⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6983,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4211,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u63 Z1566 63),(R (R (R Z5092 u20 20) u84 84) u91 91),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u44 Z2252 44),(R Z5714 u120 120),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z7255 u28 28),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4742 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1788,(R (R Z5172 u20 20) u84 84),Z1788,Z1788⟩,⟨Z2431,(R Z6493 u28 28),Z2431,Z2431⟩,⟨Z3471,(R Z7452 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,(R Z7753 u28 28),(R u65 Z64 65)⟩,⟨(R u117 Z1056 117),(R (R Z4895 u76 76) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1952,(R Z5444 u91 91),Z1952,Z1952⟩,⟨Z2661,Z6869,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z316 7),(R Z4022 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),Z4997,(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R Z2081 u120 120),(R Z5596 u96 96),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z2884,Z7019,Z2884,Z2884⟩⟩,⟨⟨(R Z541 u76 76),(R Z4371 u96 96),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1659,(R (R Z5110 u20 20) u84 84),Z1659,Z1659⟩,⟨Z2310,Z5741,Z2310,Z2310⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7278,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1818,(R Z5217 u91 91),Z1818,Z1818⟩,⟨(R u44 Z2467 44),(R Z6754 u28 28),(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨Z3533,Z7487,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3824,Z7785,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1102,(R Z4922 u91 91),Z1102,Z1102⟩,⟨Z1973,(R Z5475 u91 91),Z1973,Z1973⟩,⟨(R Z2689 u20 20),Z6923,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4132 u20 20) u84 84) u91 91),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1362 u28 28),Z5021,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2136,(R Z5633 u96 96),Z2136,Z2136⟩,⟨(R (R u57 Z2948 57) u61 61),Z7188,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z635,Z4486,Z635,Z635⟩,⟨Z1724,(R (R Z5130 u20 20) u84 84),Z1724,Z1724⟩,⟨Z2348,Z5790,Z2348,Z2348⟩,⟨Z3355,(R Z7357 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R Z806 u76 76),(R (R (R Z4810 u76 76) u91 91) u120 120),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1834,Z5248,Z1834,Z1834⟩,⟨(R u57 Z2509 57),Z6785,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3613,(R Z7591 u28 28),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3663,(R Z7692 u28 28),(R u1 Z12 1)⟩,⟨Z864,(R Z4847 u76 76),Z864,Z864⟩,⟨(R Z1870 u108 108),Z5287,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2602,Z6832,Z2602,Z2602⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3873,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z4963 u91 91) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),(R Z5516 u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6964,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4170 u20 20) u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u62 Z1504 62),(R (R Z5063 u20 20) u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2239 u108 108),Z5691,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u57 Z3033 57),Z7227,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u74 Z683 74),(R Z4639 u120 120),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1757,(R (R Z5155 u20 20) u84 84),Z1757,Z1757⟩,⟨(R u126 Z2394 126),(R Z5860 u120 120),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3430,Z7437,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3732,(R Z7738 u28 28),(R u65 Z31 65)⟩,⟨Z943,(R Z4871 u76 76),Z943,Z943⟩,⟨Z1935,(R (R Z5428 u91 91) u120 120),Z1935,Z1935⟩,⟨Z2640,Z6855,Z2640,Z2640⟩⟩,⟨⟨Z295,(R (R (R Z3978 u20 20) u76 76) u84 84),Z295,Z295⟩,⟨Z1184,(R Z4982 u96 96),Z1184,Z1184⟩,⟨Z2055,Z5559,Z2055,Z2055⟩,⟨Z2825,(R Z6992 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4227,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R Z5096 u20 20) u84 84) u91 91),(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127)⟩,⟨(R u44 Z2256 44),Z5723,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R (R Z3123 u108 108) u122 122),Z7260,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4748 u76 76) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1794,(R (R Z5178 u20 20) u84 84),Z1794,Z1794⟩,⟨(R Z2448 u127 127),Z6714,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3491,Z7460,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3780,(R Z7761 u28 28),(R u65 Z68 65)⟩,⟨(R u117 Z1067 117),(R (R Z4907 u20 20) u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1956,(R Z5449 u91 91),Z1956,Z1956⟩,⟨Z2665,Z6905,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4038 u76 76) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5003,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u57 Z2089 57),(R (R Z5605 u96 96) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2897,Z7024,Z2897,Z2897⟩⟩,⟨⟨(R u44 Z553 44),(R Z4411 u120 120),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u65 Z1689 65),(R (R (R Z5116 u20 20) u84 84) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2320 u61 61),Z5754,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3317,Z7300,Z3317,Z3317⟩⟩,⟨⟨Z770,(R (R Z4771 u76 76) u96 96),Z770,Z770⟩,⟨Z1822,Z5227,Z1822,Z1822⟩,⟨Z2482,Z6761,Z2482,Z2482⟩,⟨Z3548,Z7510,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3828,Z7796,(R Z164 u20 20)⟩,⟨Z1108,Z4926,Z1108,Z1108⟩,⟨Z1977,(R Z5482 u91 91),Z1977,Z1977⟩,⟨Z2706,Z6927,Z2706,Z2706⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4139 u20 20) u84 84) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96),Z5030,(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96),(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96)⟩,⟨(R u74 Z2180 74),Z5653,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u121 Z2961 121),Z7193,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z647,Z4525,Z647,Z647⟩,⟨Z1734,(R (R (R Z5135 u20 20) u84 84) u120 120),Z1734,Z1734⟩,⟨(R u62 Z2358 62),Z5796,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3373,Z7365,Z3373,Z3373⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z4826 u76 76) u96 96),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u44 Z1838 44),Z5252,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u121 Z2542 121),Z6790,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3617,(R Z7596 u28 28),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3677,Z7702,(R u1 Z16 1)⟩,⟨(R (R Z890 u20 20) u26 26),(R Z4852 u76 76),(R (R Z890 u20 20) u26 26),(R (R Z890 u20 20) u26 26)⟩,⟨Z1899,(R Z5300 u120 120),Z1899,Z1899⟩,⟨(R Z2610 u122 122),(R Z6839 u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨Z268,Z3877,Z268,Z268⟩,⟨(R u71 Z1158 71),Z4968,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2023 71),Z5533,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2783 62),Z6970,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R (R Z4179 u20 20) u84 84) u120 120),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u62 Z1516 62),(R (R Z5067 u20 20) u84 84),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u44 Z2244 44),(R Z5699 u120 120),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u121 Z3058 121),Z7243,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u74 Z691 74),Z4688,(R u74 Z691 74),(R u74 Z691 74)⟩,⟨Z1761,(R (R Z5160 u20 20) u84 84),Z1761,Z1761⟩,⟨(R u63 Z2407 63),Z6097,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3446,Z7443,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3739,(R Z7742 u28 28),(R u1 Z36 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4877 u76 76),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1942,(R (R Z5433 u91 91) u96 96),Z1942,Z1942⟩,⟨Z2645,Z6860,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z302 7),(R Z3983 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1203 u20 20),(R Z4986 u96 96),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2061,(R Z5584 u120 120),Z2061,Z2061⟩,⟨(R u63 Z2834 63),(R Z6999 u28 28),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z493,(R Z4316 u91 91),Z493,Z493⟩,⟨Z1608,(R (R (R Z5102 u20 20) u84 84) u96 96),Z1608,Z1608⟩,⟨(R u44 Z2260 44),(R Z5729 u120 120),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u62 Z3193 62),Z7265,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4754 u20 20) u76 76) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1802,(R (R Z5185 u20 20) u84 84),Z1802,Z1802⟩,⟨(R Z2452 u127 127),Z6719,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3503,Z7468,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z88,Z3787,Z7769,Z88⟩,⟨Z1079,(R (R Z4911 u20 20) u84 84),Z1079,Z1079⟩,⟨Z1962,(R Z5456 u91 91),Z1962,Z1962⟩,⟨Z2669,Z6911,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4051 u20 20) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1280 121),Z5007,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2117 121),(R Z5610 u96 96),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2904 u64 64),Z7030,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z605,(R Z4435 u96 96),Z605,Z605⟩,⟨(R u65 Z1698 65),(R (R (R Z5120 u20 20) u84 84) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2334,(R Z5765 u120 120),Z2334,Z2334⟩,⟨Z3328,Z7334,Z3328,Z3328⟩⟩,⟨⟨Z777,(R Z4778 u76 76),Z777,Z777⟩,⟨(R u44 Z1826 44),(R Z5236 u96 96),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2495,(R Z6769 u28 28),Z2495,Z2495⟩,⟨Z3574,Z7531,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3833,Z7810,(R Z189 u76 76)⟩,⟨Z1118,Z4931,Z1118,Z1118⟩,⟨(R u7 Z1987 7),(R (R Z5491 u91 91) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6934,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4150 u20 20) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1470 u61 61),Z5037,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u44 Z2196 44),Z5664,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7200,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z652,Z4545,Z652,Z652⟩,⟨Z1741,(R (R Z5140 u20 20) u84 84),Z1741,Z1741⟩,⟨(R u62 Z2365 62),(R Z5804 u120 120),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3380,Z7389,Z3380,Z3380⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4832 u76 76) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1848,Z5259,Z1848,Z1848⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6795,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3632,Z7604,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3692,Z7715,(R u65 Z20 65)⟩,⟨(R u90 Z907 90),(R Z4861 u76 76),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u117 Z1905 117),(R Z5419 u91 91),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2619,(R Z6843 u28 28),Z2619,Z2619⟩⟩,⟨⟨Z287,Z3881,Z287,Z287⟩,⟨(R u71 Z1167 71),Z4972,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2038,(R Z5539 u120 120),Z2038,Z2038⟩,⟨(R u62 Z2790 62),Z6976,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4184 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u63 Z1557 63),(R (R (R Z5088 u20 20) u84 84) u91 91),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u44 Z2248 44),Z5709,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3102,(R Z7249 u28 28),Z3102,Z3102⟩⟩,⟨⟨Z705,(R (R Z4738 u76 76) u96 96),Z705,Z705⟩,⟨Z1765,(R (R Z5166 u20 20) u84 84),Z1765,Z1765⟩,⟨(R u63 Z2420 63),Z6329,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3455,(R Z7447 u28 28),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,(R Z7747 u28 28),(R u1 Z42 1)⟩,⟨(R Z1046 u53 53),(R Z4884 u76 76),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1948,(R (R Z5437 u91 91) u96 96),Z1948,Z1948⟩,⟨Z2651,Z6864,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z309 7),(R Z4002 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1229 u84 84) u96 96),Z4992,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R Z2077 u120 120),(R Z5591 u96 96),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u117 Z2864 117),Z7006,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z515,(R Z4343 u91 91),Z515,Z515⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z5106 u20 20) u84 84),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u44 Z2264 44),(R Z5735 u120 120),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨(R u126 Z3207 126),Z7273,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4758 u20 20) u76 76) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1814,(R Z5210 u91 91),Z1814,Z1814⟩,⟨Z2458,Z6725,Z2458,Z2458⟩,⟨Z3519,Z7480,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3800,Z7777,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1090,(R (R Z4915 u20 20) u84 84),Z1090,Z1090⟩,⟨Z1968,(R Z5462 u91 91),Z1968,Z1968⟩,⟨Z2677,Z6917,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4123 u20 20) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u90 (R u74 Z1328 74) 90),Z5014,(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨(R u121 Z2125 121),(R Z5626 u96 96),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2941 57),Z7173,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z628,(R (R Z4458 u96 96) u120 120),Z628,Z628⟩,⟨(R u65 Z1704 65),(R (R (R Z5125 u20 20) u84 84) u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2344 u125 125),Z5772,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3341,Z7348,Z3341,Z3341⟩⟩,⟨⟨Z783,(R (R Z4801 u76 76) u91 91),Z783,Z783⟩,⟨Z1830,(R Z5242 u96 96),Z1830,Z1830⟩,⟨(R Z2503 u108 108),Z6780,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3591,(R Z7578 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3858,Z7832,(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1126 u94 94),(R Z4952 u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1995 7),(R (R Z5506 u91 91) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u117 Z2749 117),Z6940,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4157 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1485,Z5045,Z1485,Z1485⟩,⟨Z2228,Z5670,Z2228,Z2228⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7206,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z666,Z4591,Z666,Z666⟩,⟨Z1749,(R (R (R Z5145 u20 20) u84 84) u120 120),Z1749,Z1749⟩,⟨(R u126 Z2380 126),(R Z5820 u120 120),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3386,Z7408,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z845 65),(R Z4838 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1856,(R Z5265 u120 120),Z1856,Z1856⟩,⟨Z2579,(R Z6808 u28 28),Z2579,Z2579⟩,⟨Z3642,Z7615,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,(R Z7650 u28 28),(R u1 Z5 1)⟩,⟨(R u65 Z854 65),(R Z4843 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1866 u108 108),Z5278,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2596,Z6818,Z2596,Z2596⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3864,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),(R Z4958 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2012 71),(R Z5513 u96 96),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u117 Z2764 117),Z6957,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4166 u20 20) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R (R Z5060 u20 20) u84 84) u96 96),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2236 u108 108),Z5680,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7220,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u74 Z679 74),Z4614,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1754,(R (R Z5151 u20 20) u84 84),Z1754,Z1754⟩,⟨(R u126 Z2390 126),(R Z5850 u120 120),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3425,(R Z7434 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3725,(R Z7734 u28 28),(R u65 Z27 65)⟩,⟨Z917,(R Z4868 u76 76),Z917,Z917⟩,⟨Z1925,(R Z5424 u91 91),Z1925,Z1925⟩,⟨Z2634,Z6851,Z2634,Z2634⟩⟩,⟨⟨Z292,Z3886,Z292,Z292⟩,⟨(R u71 Z1175 71),(R Z4979 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2052,Z5553,Z2052,Z2052⟩,⟨(R u126 Z2815 126),Z6986,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4218,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨(R u63 Z1571 63),(R (R (R Z5093 u20 20) u84 84) u91 91),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u44 Z2253 44),Z5718,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R Z3119 u122 122),(R Z7256 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4744 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1790,(R (R Z5173 u20 20) u84 84),Z1790,Z1790⟩,⟨Z2432,Z6497,Z2432,Z2432⟩,⟨Z3472,Z7456,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3775,(R Z7754 u28 28),(R u65 Z65 65)⟩,⟨(R u117 Z1058 117),(R (R Z4901 u76 76) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1953,(R Z5446 u91 91),Z1953,Z1953⟩,⟨Z2662,Z6875,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z317 7),(R Z4026 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R Z4999 u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R Z2082 u120 120),(R Z5598 u96 96),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z2885,Z7020,Z2885,Z2885⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),Z4379,(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨(R u1 Z1663 1),(R (R (R Z5112 u20 20) u84 84) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2316 u61 61),(R Z5744 u120 120),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7284,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z754,(R (R (R Z4763 u20 20) u76 76) u84 84),Z754,Z754⟩,⟨Z1819,(R (R Z5219 u91 91) u120 120),Z1819,Z1819⟩,⟨Z2469,Z6755,Z2469,Z2469⟩,⟨Z3545,Z7488,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z141,Z3825,Z7788,Z141⟩,⟨Z1103,Z4923,Z1103,Z1103⟩,⟨Z1974,(R (R Z5478 u91 91) u120 120),Z1974,Z1974⟩,⟨Z2694,Z6924,Z2694,Z2694⟩⟩,⟨⟨Z334,(R (R Z4135 u20 20) u84 84),Z334,Z334⟩,⟨(R Z1363 u28 28),Z5022,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2161 u10 10),(R (R Z5635 u96 96) u120 120),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R u121 Z2955 121),Z7189,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z641,Z4519,Z641,Z641⟩,⟨Z1726,(R (R Z5131 u20 20) u84 84),Z1726,Z1726⟩,⟨(R u62 Z2351 62),Z5791,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3357,(R Z7359 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R (R Z4813 u76 76) u96 96),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u44 Z1835 44),Z5249,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u121 Z2535 121),Z6786,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3614,(R Z7592 u28 28),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3671,(R Z7694 u28 28),(R u1 Z13 1)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z4849 u76 76),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1871,(R Z5289 u120 120),Z1871,Z1871⟩,⟨Z2605,Z6834,Z2605,Z2605⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3874,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1143 7),(R Z4964 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),(R (R Z5518 u96 96) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u117 Z2770 117) u125 125),Z6965,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4171 u20 20) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u62 Z1509 62),(R (R Z5064 u20 20) u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2240 u108 108),Z5693,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u57 Z3034 57),Z7239,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u74 Z685 74),Z4642,(R u74 Z685 74),(R u74 Z685 74)⟩,⟨Z1758,(R (R Z5157 u20 20) u84 84),Z1758,Z1758⟩,⟨Z2401,(R Z5866 u120 120),Z2401,Z2401⟩,⟨Z3441,Z7439,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3733,(R Z7739 u28 28),(R u65 Z32 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z4873 u76 76) u120 120),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1937,(R Z5429 u91 91),Z1937,Z1937⟩,⟨Z2642,Z6856,Z2642,Z2642⟩⟩,⟨⟨Z296,(R (R (R Z3979 u20 20) u76 76) u84 84),Z296,Z296⟩,⟨Z1191,(R Z4983 u96 96),Z1191,Z1191⟩,⟨Z2056,(R Z5563 u120 120),Z2056,Z2056⟩,⟨(R u63 Z2830 63),(R Z6993 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4231,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R (R Z5097 u20 20) u84 84) u91 91),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u44 Z2257 44),Z5725,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u62 Z3189 62),Z7262,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4749 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1796,(R (R (R Z5180 u20 20) u84 84) u120 120),Z1796,Z1796⟩,⟨Z2449,Z6715,Z2449,Z2449⟩,⟨Z3498,Z7461,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3782,(R Z7766 u28 28),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1070,(R (R (R Z4908 u20 20) u84 84) u96 96),Z1070,Z1070⟩,⟨Z1957,(R (R Z5451 u91 91) u120 120),Z1957,Z1957⟩,⟨Z2666,Z6906,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4039 u76 76) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5004,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u57 Z2095 57),(R Z5606 u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2899 u64 64),Z7025,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u44 Z555 44),(R Z4427 u96 96),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u65 Z1692 65),(R (R (R Z5117 u20 20) u84 84) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2323,Z5755,Z2323,Z2323⟩,⟨Z3318,Z7301,Z3318,Z3318⟩⟩,⟨⟨Z771,(R Z4772 u76 76),Z771,Z771⟩,⟨(R u44 Z1823 44),Z5229,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2488,Z6762,Z2488,Z2488⟩,⟨Z3550,Z7513,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3829,Z7798,(R Z165 u20 20)⟩,⟨Z1109,Z4927,Z1109,Z1109⟩,⟨(R u7 Z1981 7),(R (R Z5485 u91 91) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2713 u120 120),Z6929,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4140 u20 20) u84 84) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1447,(R Z5033 u120 120),Z1447,Z1447⟩,⟨(R (R Z2183 u108 108) u122 122),Z5656,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u121 Z2962 121),Z7194,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z649,Z4527,Z649,Z649⟩,⟨Z1735,(R (R Z5136 u20 20) u84 84),Z1735,Z1735⟩,⟨(R u62 Z2360 62),Z5797,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3375,Z7367,Z3375,Z3375⟩⟩,⟨⟨Z811,(R (R Z4829 u76 76) u96 96),Z811,Z811⟩,⟨Z1841,Z5253,Z1841,Z1841⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6791,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3618,Z7598,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3689,Z7703,(R u1 Z17 1)⟩,⟨(R u90 Z895 90),(R Z4853 u76 76),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u117 Z1900 117),Z5301,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2611 u122 122),(R Z6840 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z269,Z3878,Z269,Z269⟩,⟨(R u71 Z1161 71),Z4969,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2030,Z5534,Z2030,Z2030⟩,⟨(R u62 Z2786 62),(R Z6972 u28 28),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R (R Z4180 u20 20) u84 84) u120 120),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u62 Z1520 62),(R (R Z5068 u20 20) u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u44 Z2245 44),Z5700,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R (R Z3069 u91 91) u127 127),Z7245,(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨Z693,(R (R (R Z4733 u20 20) u76 76) u84 84),Z693,Z693⟩,⟨Z1762,(R (R (R Z5162 u20 20) u84 84) u120 120),Z1762,Z1762⟩,⟨(R u63 Z2413 63),Z6189,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3449,(R Z7444 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3750,(R Z7743 u28 28),(R u1 Z38 1)⟩,⟨(R Z969 u91 91),(R Z4878 u76 76),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1943,(R (R Z5434 u91 91) u96 96),Z1943,Z1943⟩,⟨Z2646,Z6861,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z3990 u76 76) u91 91),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1205 u20 20),(R (R Z4988 u96 96) u120 120),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2067,(R Z5587 u96 96),Z2067,Z2067⟩,⟨(R u63 Z2843 63),Z7002,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z500,(R (R Z4319 u91 91) u96 96),Z500,Z500⟩,⟨Z1614,(R (R Z5103 u20 20) u84 84),Z1614,Z1614⟩,⟨(R u44 Z2261 44),Z5730,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7266,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R (R Z4755 u20 20) u76 76) u84 84) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1805,(R (R (R Z5190 u20 20) u84 84) u120 120),Z1805,Z1805⟩,⟨(R Z2453 u127 127),Z6720,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3505,Z7469,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3789,Z7771,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,(R (R Z4912 u20 20) u84 84),Z1082,Z1082⟩,⟨Z1963,(R Z5457 u91 91),Z1963,Z1963⟩,⟨Z2671,Z6912,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z326 71),Z4113,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u90 Z1316 90),(R Z5009 u120 120),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u121 Z2119 121),(R Z5617 u96 96),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2936 57),Z7034,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z609,(R Z4439 u96 96),Z609,Z609⟩,⟨(R u65 Z1700 65),(R (R (R Z5121 u20 20) u84 84) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2336,Z5766,Z2336,Z2336⟩,⟨Z3333,Z7338,Z3333,Z3333⟩⟩,⟨⟨Z779,(R (R Z4781 u76 76) u120 120),Z779,Z779⟩,⟨(R u44 Z1827 44),(R Z5237 u96 96),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2500,Z6771,Z2500,Z2500⟩,⟨Z3575,Z7536,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3835,Z7824,(R Z190 u84 84)⟩,⟨Z1121,Z4932,Z1121,Z1121⟩,⟨(R u7 Z1990 7),(R Z5492 u91 91),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6935,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4151 u20 20) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1471 u61 61),(R Z5039 u120 120),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u44 Z2198 44),Z5665,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7201,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z654,Z4554,Z654,Z654⟩,⟨Z1743,(R (R Z5141 u20 20) u84 84),Z1743,Z1743⟩,⟨(R u62 Z2367 62),(R Z5814 u120 120),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3382,Z7390,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4833 u76 76) u96 96),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1850,Z5260,Z1850,Z1850⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6797,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3633,Z7605,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3696,Z7716,(R u65 Z21 65)⟩,⟨(R u90 Z908 90),(R Z4862 u76 76),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u117 Z1911 117),(R Z5420 u91 91),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2620,(R Z6845 u28 28),Z2620,Z2620⟩⟩,⟨⟨Z288,Z3882,Z288,Z288⟩,⟨(R u71 Z1169 71),Z4973,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2041,Z5540,Z2041,Z2041⟩,⟨(R u62 Z2792 62),Z6979,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4195 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1558,(R (R (R (R Z5089 u20 20) u84 84) u91 91) u96 96),Z1558,Z1558⟩,⟨(R u44 Z2249 44),Z5710,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3104,(R Z7250 u28 28),Z3104,Z3104⟩⟩,⟨⟨(R u7 Z707 7),(R Z4739 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1771,(R (R Z5167 u20 20) u84 84),Z1771,Z1771⟩,⟨Z2423,Z6337,Z2423,Z2423⟩,⟨Z3456,(R Z7448 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3757,(R Z7749 u28 28),(R u1 Z45 1)⟩,⟨(R Z1047 u53 53),(R (R Z4886 u76 76) u120 120),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1949,(R (R (R Z5440 u91 91) u96 96) u120 120),Z1949,Z1949⟩,⟨Z2656,Z6866,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z310 7),(R Z4006 u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),Z4994,(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨Z2078,(R Z5592 u96 96),Z2078,Z2078⟩,⟨(R (R Z2876 u120 120) u127 127),Z7008,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z518,(R (R Z4357 u91 91) u120 120),Z518,Z518⟩,⟨(R Z1630 u64 64),(R (R Z5107 u20 20) u84 84),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u44 Z2266 44),Z5736,(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z7275,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4759 u20 20) u76 76) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1815,(R Z5212 u91 91),Z1815,Z1815⟩,⟨(R u44 Z2459 44),Z6726,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3524,Z7481,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3818,Z7779,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1098,(R (R Z4916 u20 20) u84 84),Z1098,Z1098⟩,⟨Z1969,(R Z5465 u91 91),Z1969,Z1969⟩,⟨Z2678,Z6919,Z2678,Z2678⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4124 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5015,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u121 Z2126 121),(R Z5627 u96 96),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2945 57),(R Z7178 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z629,(R (R Z4459 u96 96) u120 120),Z629,Z629⟩,⟨Z1706,(R (R Z5127 u20 20) u84 84),Z1706,Z1706⟩,⟨(R Z2345 u125 125),(R Z5776 u120 120),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3351,Z7350,Z3351,Z3351⟩⟩,⟨⟨Z788,(R (R Z4802 u76 76) u91 91),Z788,Z788⟩,⟨Z1831,(R (R Z5244 u96 96) u120 120),Z1831,Z1831⟩,⟨(R Z2505 u108 108),Z6782,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3594,(R Z7588 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z194,Z3859,Z7834,Z194⟩,⟨(R Z1127 u94 94),(R (R Z4953 u91 91) u96 96),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1996 7),(R Z5509 u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u117 Z2755 117),Z6943,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4160 u20 20) u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1487,Z5049,Z1487,Z1487⟩,⟨Z2230,Z5672,Z2230,Z2230⟩,⟨(R u57 Z3020 57),Z7208,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z673 u10 10),Z4594,(R Z673 u10 10),(R Z673 u10 10)⟩,⟨Z1750,(R (R Z5146 u20 20) u84 84),Z1750,Z1750⟩,⟨(R u126 Z2382 126),Z5821,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3388,(R Z7413 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z847 65),(R Z4839 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1857,Z5266,Z1857,Z1857⟩,⟨Z2581,Z6809,Z2581,Z2581⟩,⟨Z3644,Z7616,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3654,Z7654,(R u1 Z6 1)⟩,⟨(R u65 Z856 65),(R Z4844 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1868 u108 108),Z5279,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2598,Z6830,Z2598,Z2598⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3866,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1137 7),(R Z4959 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2013 71),(R Z5514 u96 96),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u117 Z2766 117) u125 125),Z6959,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4167 u20 20) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5061 u20 20) u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2237 u108 108),Z5682,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7222,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z680,Z4623,Z680,Z680⟩,⟨Z1755,(R (R Z5152 u20 20) u84 84),Z1755,Z1755⟩,⟨(R u126 Z2391 126),(R Z5854 u120 120),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3427,Z7435,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3727,(R Z7735 u28 28),(R u65 Z28 65)⟩,⟨(R Z938 u20 20),(R Z4869 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1928,(R Z5425 u91 91),Z1928,Z1928⟩,⟨Z2635,Z6853,Z2635,Z2635⟩⟩,⟨⟨Z293,(R Z3923 u96 96),Z293,Z293⟩,⟨Z1177,(R Z4980 u96 96),Z1177,Z1177⟩,⟨Z2053,(R Z5556 u120 120),Z2053,Z2053⟩,⟨(R u126 Z2816 126),Z6989,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u74 Z473 74),Z4219,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R (R Z5094 u20 20) u84 84) u91 91),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u44 Z2254 44),Z5719,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R (R Z3120 u108 108) u122 122),Z7258,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4745 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1791,(R (R (R Z5175 u20 20) u84 84) u120 120),Z1791,Z1791⟩,⟨Z2434,(R Z6533 u28 28),Z2434,Z2434⟩,⟨Z3475,Z7458,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3776,(R Z7756 u28 28),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u117 Z1062 117),(R (R Z4904 u20 20) u84 84),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1954,(R Z5447 u91 91),Z1954,Z1954⟩,⟨Z2663,Z6876,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z318 71),(R Z4028 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1235,Z5000,Z1235,Z1235⟩,⟨Z2083,(R Z5600 u96 96),Z2083,Z2083⟩,⟨Z2888,Z7021,Z2888,Z2888⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z4387,(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨(R u1 Z1666 1),(R (R Z5113 u20 20) u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2318 u61 61),Z5745,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u126 Z3302 126),Z7292,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z758,(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),Z758,Z758⟩,⟨(R u44 Z1820 44),(R Z5222 u96 96),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u44 Z2472 44),Z6757,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3546,(R Z7491 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3826,Z7794,(R Z162 u20 20)⟩,⟨Z1105,(R Z4924 u96 96),Z1105,Z1105⟩,⟨Z1975,(R Z5479 u91 91),Z1975,Z1975⟩,⟨Z2695,Z6925,Z2695,Z2695⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4136 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1364 u28 28),Z5027,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u74 Z2169 74),(R Z5636 u96 96),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u121 Z2956 121),Z7191,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z644,Z4523,Z644,Z644⟩,⟨Z1729,(R (R Z5132 u20 20) u84 84),Z1729,Z1729⟩,⟨(R u62 Z2354 62),(R Z5793 u120 120),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3359,(R Z7360 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R Z808 u96 96),(R Z4814 u76 76),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u44 Z1836 44),Z5250,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6787,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3615,(R Z7594 u28 28),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3672,(R Z7695 u28 28),(R u1 Z14 1)⟩,⟨(R Z887 u20 20),(R Z4850 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1893,Z5292,Z1893,Z1893⟩,⟨(R Z2607 u122 122),Z6836,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z247,Z3875,Z247,Z247⟩,⟨(R u7 Z1146 7),(R Z4966 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2021 71),(R Z5519 u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6968,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z387,(R (R (R Z4177 u20 20) u84 84) u120 120),Z387,Z387⟩,⟨(R u62 Z1510 62),(R (R Z5065 u20 20) u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2241,(R Z5695 u120 120),Z2241,Z2241⟩,⟨(R u121 Z3046 121),Z7240,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z687,(R Z4663 u120 120),Z687,Z687⟩,⟨Z1759,(R (R Z5158 u20 20) u84 84),Z1759,Z1759⟩,⟨Z2402,Z6001,Z2402,Z2402⟩,⟨Z3443,Z7441,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3735,(R Z7740 u28 28),(R u65 Z33 65)⟩,⟨(R Z966 u84 84),(R Z4874 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1939,(R (R Z5431 u91 91) u96 96),Z1939,Z1939⟩,⟨Z2643,Z6857,Z2643,Z2643⟩⟩,⟨⟨Z297,(R (R (R Z3980 u20 20) u76 76) u84 84),Z297,Z297⟩,⟨Z1197,(R Z4984 u96 96),Z1197,Z1197⟩,⟨Z2057,(R Z5569 u120 120),Z2057,Z2057⟩,⟨Z2832,(R Z6995 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z4232,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R (R Z5099 u20 20) u84 84) u91 91) u120 120),(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,⟨(R u44 Z2258 44),Z5726,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u62 Z3191 62),Z7263,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1797,(R (R Z5181 u20 20) u84 84),Z1797,Z1797⟩,⟨(R Z2450 u127 127),Z6716,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3500,Z7465,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3784,(R Z7767 u28 28),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1076,(R (R Z4909 u20 20) u84 84),Z1076,Z1076⟩,⟨Z1959,(R Z5452 u91 91),Z1959,Z1959⟩,⟨Z2667,Z6908,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z322 71),(R Z4042 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5005,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u121 Z2112 121),(R Z5608 u96 96),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2900 u64 64),Z7026,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u44 Z564 44),(R Z4431 u96 96),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u65 Z1694 65),(R (R (R Z5118 u20 20) u84 84) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2325,(R Z5758 u120 120),Z2325,Z2325⟩,⟨Z3319,Z7302,Z3319,Z3319⟩⟩,⟨⟨Z772,(R Z4774 u76 76),Z772,Z772⟩,⟨Z1824,(R Z5232 u120 120),Z1824,Z1824⟩,⟨Z2489,Z6763,Z2489,Z2489⟩,⟨Z3551,Z7520,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3830,Z7800,(R Z166 u20 20)⟩,⟨Z1112,Z4929,Z1112,Z1112⟩,⟨(R u7 Z1984 7),(R Z5488 u91 91),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6930,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4142 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1461,Z5034,Z1461,Z1461⟩,⟨Z2189,Z5661,Z2189,Z2189⟩,⟨(R u121 Z2963 121),Z7195,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z650,Z4528,Z650,Z650⟩,⟨Z1739,(R (R Z5138 u20 20) u84 84),Z1739,Z1739⟩,⟨(R u62 Z2362 62),(R Z5799 u120 120),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3376,Z7368,Z3376,Z3376⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4830 u76 76) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1845,(R Z5255 u120 120),Z1845,Z1845⟩,⟨(R u121 Z2547 121),Z6792,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3619,Z7602,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3690,Z7707,(R u1 Z18 1)⟩,⟨Z897,(R (R Z4856 u76 76) u120 120),Z897,Z897⟩,⟨Z1902,(R Z5310 u120 120),Z1902,Z1902⟩,⟨(R Z2612 u122 122),(R Z6841 u28 28),(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨Z270,Z3879,Z270,Z270⟩,⟨(R u71 Z1163 71),Z4970,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2032,Z5535,Z2032,Z2032⟩,⟨(R u62 Z2787 62),Z6973,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R Z4182 u20 20) u84 84),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1553,(R (R (R Z5070 u20 20) u84 84) u120 120),Z1553,Z1553⟩,⟨(R u44 Z2246 44),(R Z5705 u120 120),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3071,Z7246,Z3071,Z3071⟩⟩,⟨⟨(R u74 Z696 74),(R Z4734 u76 76),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1763,(R (R Z5163 u20 20) u84 84),Z1763,Z1763⟩,⟨(R u63 Z2415 63),Z6245,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3451,(R Z7445 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3753,(R Z7745 u28 28),(R u1 Z39 1)⟩,⟨Z1023,(R Z4881 u76 76),Z1023,Z1023⟩,⟨Z1945,(R (R Z5435 u91 91) u96 96),Z1945,Z1945⟩,⟨Z2647,Z6862,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z307 7),(R (R Z3997 u76 76) u96 96),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨Z1206,(R Z4989 u96 96),Z1206,Z1206⟩,⟨Z2071,(R Z5588 u96 96),Z2071,Z2071⟩,⟨(R Z2848 u53 53),Z7003,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z503,(R Z4324 u91 91),Z503,Z503⟩,⟨Z1620,(R (R Z5104 u20 20) u84 84),Z1620,Z1620⟩,⟨(R u44 Z2262 44),Z5732,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R u126 Z3201 126),Z7267,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1808,(R Z5208 u91 91),Z1808,Z1808⟩,⟨Z2454,Z6723,Z2454,Z2454⟩,⟨Z3506,Z7471,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3793,Z7773,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1084,(R (R Z4913 u20 20) u84 84),Z1084,Z1084⟩,⟨Z1965,(R Z5458 u91 91),Z1965,Z1965⟩,⟨Z2672,Z6914,Z2672,Z2672⟩⟩,⟨⟨(R u71 Z327 71),Z4116,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u90 (R u74 Z1317 74) 90),Z5010,(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨(R u121 Z2121 121),(R Z5618 u96 96),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2937 57),Z7035,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z620,(R Z4440 u96 96),Z620,Z620⟩,⟨(R u65 Z1701 65),(R (R (R Z5122 u20 20) u84 84) u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2339,Z5769,Z2339,Z2339⟩,⟨Z3335,Z7340,Z3335,Z3335⟩⟩,⟨⟨Z780,(R (R Z4799 u76 76) u91 91),Z780,Z780⟩,⟨Z1828,(R Z5240 u96 96),Z1828,Z1828⟩,⟨(R Z2501 u108 108),Z6772,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3579,Z7550,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3837,Z7825,(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1123 u94 94),(R Z4934 u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1992 7),(R Z5494 u91 91),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u117 Z2746 117),(R Z6936 u28 28),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4154 u20 20) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1473 u61 61),Z5040,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2207,Z5666,Z2207,Z2207⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7203,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z656,(R Z4579 u120 120),Z656,Z656⟩,⟨Z1744,(R (R Z5142 u20 20) u84 84),Z1744,Z1744⟩,⟨(R u62 Z2368 62),Z5817,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3384,Z7391,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4835 u76 76) u96 96) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1851,Z5261,Z1851,Z1851⟩,⟨Z2560,Z6799,Z2560,Z2560⟩,⟨Z3635,Z7607,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,Z7724,(R u65 Z22 65)⟩,⟨Z909,(R Z4863 u76 76),Z909,Z909⟩,⟨(R u117 Z1914 117),(R Z5421 u91 91),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2623,(R Z6846 u28 28),Z2623,Z2623⟩⟩,⟨⟨Z289,Z3883,Z289,Z289⟩,⟨(R u71 Z1171 71),Z4974,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2042,Z5542,Z2042,Z2042⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6980,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4199,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u63 Z1560 63),(R (R (R Z5090 u20 20) u84 84) u91 91),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u44 Z2250 44),Z5711,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3106,(R Z7252 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u7 Z710 7),(R Z4740 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1773,(R (R (R Z5169 u20 20) u84 84) u120 120),Z1773,Z1773⟩,⟨Z2428,Z6357,Z2428,Z2428⟩,⟨Z3469,(R Z7450 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3759,(R Z7751 u28 28),(R u65 Z62 65)⟩,⟨(R u117 Z1053 117),(R Z4887 u76 76),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1950,(R (R Z5441 u91 91) u96 96),Z1950,Z1950⟩,⟨Z2658,Z6867,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z314 7),(R Z4010 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z4995,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2079 u120 120),(R Z5593 u96 96),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z2879,Z7010,Z2879,Z2879⟩⟩,⟨⟨Z519,(R (R Z4359 u91 91) u120 120),Z519,Z519⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5108 u20 20) u84 84),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u44 Z2267 44),Z5738,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨(R u63 Z3231 63),Z7276,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4760 u20 20) u76 76) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1816,(R Z5214 u91 91),Z1816,Z1816⟩,⟨(R u44 Z2461 44),Z6750,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3528,Z7482,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3821,Z7780,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1100,(R (R (R Z4918 u20 20) u84 84) u120 120),Z1100,Z1100⟩,⟨Z1971,(R Z5468 u91 91),Z1971,Z1971⟩,⟨Z2680,Z6920,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4130 u20 20) u84 84) u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1352,(R Z5018 u120 120),Z1352,Z1352⟩,⟨(R u121 Z2128 121),(R (R Z5629 u96 96) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2946 57),Z7179,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z631,Z4471,Z631,Z631⟩,⟨Z1712,(R (R Z5128 u20 20) u84 84),Z1712,Z1712⟩,⟨(R Z2346 u125 125),Z5777,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3352,(R Z7353 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z799,(R (R Z4806 u76 76) u91 91),Z799,Z799⟩,⟨(R u44 Z1832 44),(R Z5245 u96 96),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2506 u108 108),(R Z6783 u28 28),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3595,(R Z7589 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3860,Z7846,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1128 u94 94),(R Z4954 u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1997 7),(R Z5510 u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u117 Z2757 117),Z6944,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4161 u20 20) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1490,(R Z5054 u120 120),Z1490,Z1490⟩,⟨Z2232,Z5673,Z2232,Z2232⟩,⟨(R u57 Z3021 57),Z7210,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z675 u10 10),Z4595,(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z1751,(R (R Z5148 u20 20) u84 84),Z1751,Z1751⟩,⟨(R u126 Z2384 126),Z5823,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3390,Z7418,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z849 65),(R Z4840 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1860,Z5268,Z1860,Z1860⟩,⟨Z2582,Z6810,Z2582,Z2582⟩,⟨Z3645,Z7624,Z3645,Z3645⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34538 ok34538)
