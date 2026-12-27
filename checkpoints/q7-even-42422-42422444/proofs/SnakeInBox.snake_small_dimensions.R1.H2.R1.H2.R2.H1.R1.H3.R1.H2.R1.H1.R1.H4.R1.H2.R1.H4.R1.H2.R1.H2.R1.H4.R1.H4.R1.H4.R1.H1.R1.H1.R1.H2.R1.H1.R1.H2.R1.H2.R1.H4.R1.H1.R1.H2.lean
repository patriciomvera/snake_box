import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s36197 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244369) (lf 8781541988576371720240) (lf 57349)) (node (lf 35736342732817) (lf 1116987273641295896) (lf 35736342732817) (lf 35736342732817)) (node (lf 15638143113) (lf 1026937269984591936) (lf 15638143113) (lf 15638143113)) (node (lf 108203214782563847118569510) (lf 7969903243938975268876) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1155085) (lf 3375485) (lf 1155085) (lf 1155085)) (node (lf 12550758563) (lf 1035913683047727132) (lf 12550758563) (lf 12550758563)) (node (lf 16040845519) (lf 1117012562409291866) (lf 16040845519) (lf 16040845519)) (node (lf 7584211023) (lf 6494001593950499291158) (lf 7584211023) (lf 7584211023))) (node (node (lf 7674638256168252833928) (lf 1008900880973791243) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1532083) (lf 837764096207568940) (lf 1532083) (lf 1532083)) (node (lf 1549291054346960920) (lf 7674566185375712411656) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 1121531562716496056) (lf 855771894291660832) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 120407194820755) (lf 954875276826345483) (lf 120407194820755) (lf 120407194820755)) (node (lf 13624713411) (lf 1026937269984591926) (lf 13624713411) (lf 13624713411)) (node (lf 14967070879) (lf 6272559594774731063308) (lf 14967070879) (lf 14967070879)) (node (lf 3473693) (lf 1044939574134423588) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1138823) (lf 3490139) (lf 936856486981271620) (lf 1138823)) (node (lf 2885984291) (lf 102262098051096) (lf 2885984291) (lf 2885984291)) (node (lf 14698537163) (lf 126451354222656) (lf 14698537163) (lf 14698537163)) (node (lf 9076843046387410583718) (lf 8559964871516177481748) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7527046280383705464964) (lf 126452897726475) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130303739125901) (lf 1026906483658850332) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728595) (lf 909815093511405600) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510992464) (lf 972878684648833046) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1220629) (lf 116557292929078) (lf 1220629) (lf 1220629)) (node (lf 2031801) (lf 9150503889449974857772) (lf 2031801) (lf 2031801)) (node (lf 12765570287955625000986) (lf 828753600028393480) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3162371) (lf 7969786161343779700768) (lf 3162371) (lf 3162371))) (node (node (lf 33537050976269) (lf 1117009265149542484) (lf 33537050976269) (lf 33537050976269)) (node (lf 11953940565911115702276) (lf 126451354222646) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 123710025212113) (lf 6493947545257412608012) (lf 123710025212113) (lf 123710025212113)) (node (lf 3260715) (lf 7969786164642314584102) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630618117) (lf 3424613) (lf 8560262132181328658494) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 1117009263874179096) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713566560397) (lf 1008918474234003532) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712016103) (lf 7969741118750436147220) (lf 16712016103) (lf 16712016103))) (node (node (lf 1695889) (lf 123154362794008) (lf 1695889) (lf 1695889)) (node (lf 7449468967) (lf 8265123215508996046876) (lf 7449468967) (lf 7449468967)) (node (lf 102762974726248130400632852) (lf 6124985639985762959368) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023603) (lf 828753601236353050) (lf 2023603) (lf 2023603))) (node (node (lf 954848892909928580) (lf 102258876825607) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 855786745484361882) (lf 8486529189186280128556) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510321755) (lf 7453277314084833198088) (lf 6510321755) (lf 6510321755)) (node (lf 3326217) (lf 8191291205416773091360) (lf 3326217) (lf 3326217))) (node (node (lf 121506572181645) (lf 1117015862219309152) (lf 121506572181645) (lf 121506572181645)) (node (lf 125908377182341) (lf 918836586081779770) (lf 125908377182341) (lf 125908377182341)) (node (lf 6778806339) (lf 855760899175383052) (lf 6778806339) (lf 6778806339)) (node (lf 3440955) (lf 7969876236634862157862) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1237127) (lf 3457393) (lf 1237127) (lf 1237127)) (node (lf 7046832137) (lf 774704902110019612) (lf 7046832137) (lf 7046832137)) (node (lf 7449747535) (lf 9150593983432754987092) (lf 7449747535) (lf 7449747535)) (node (lf 7584194661) (lf 8191048005539336503318) (lf 7584194661) (lf 7584194661))) (node (node (lf 2214731785) (lf 918820090991050763) (lf 2214731785) (lf 2214731785)) (node (lf 4362477613) (lf 94562295398444) (lf 4362477613) (lf 4362477613)) (node (lf 14564253847) (lf 7674521149379438624776) (lf 14564253847) (lf 14564253847)) (node (lf 2023655) (lf 936849887898239002) (lf 2023655) (lf 2023655))) (node (node (lf 48930482233365) (lf 116553870213131) (lf 48930482233365) (lf 48930482233365)) (node (lf 12819316910) (lf 116553870213174) (lf 12819316910) (lf 12819316910)) (node (lf 15101304989) (lf 8781505937789120135176) (lf 15101304989) (lf 15101304989)) (node (lf 3227927) (lf 1044928579017981988) (lf 3227927) (lf 3227927))) (node (node (lf 6375858207) (lf 85765531074584) (lf 6375858207) (lf 6375858207)) (node (lf 13356277897) (lf 9150593969139103825978) (lf 13356277897) (lf 13356277897)) (node (lf 107598678058756990325784612) (lf 8191147079233580695564) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3342661) (lf 855785096081817648) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 155659) (lf 3391829) (lf 8191327243009885143088) (lf 155659)) (node (lf 87046200935750735069642768) (lf 116553870131224) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1044953874094915720) (lf 1008926169741606976) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 135805726957799) (lf 8781587004781436207116) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 81000834017446539126980612) (lf 3473789) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 7527109337371195686940) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192721) (lf 1035951067114553440) (lf 62128917192721) (lf 62128917192721)) (node (lf 13503521126143398363182) (lf 7674593214670058078230) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1812127763) (lf 1035922479140667403) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 981879282807078956) (lf 12550824083) (lf 12550824083)) (node (lf 1777877) (lf 765686706262540296) (lf 1777877) (lf 1777877)) (node (lf 1711431637323710524) (lf 6494001599448057430048) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 8043492070650799079562) (lf 1026932871938015243) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14161600707) (lf 1008926169741606966) (lf 14161600707) (lf 14161600707)) (node (lf 53332690051153) (lf 7305577262904345001996) (lf 53332690051153) (lf 53332690051153)) (node (lf 3211553) (lf 1044949469739221028) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335435) (lf 3277151) (lf 936859785516154954) (lf 1335435)) (node (lf 12013854883) (lf 123151745286168) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921925) (lf 8265096220299510841420) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129454243941) (lf 7674539170375017906196) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 90119) (lf 94560952975371) (lf 90119) (lf 90119)) (node (lf 1062946280693907596) (lf 7822338307344378200092) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14698586323) (lf 104465953628222) (lf 14698586323) (lf 14698586323)) (node (lf 974965) (lf 8560145016600784257046) (lf 974965) (lf 974965))) (node (node (lf 46730922074117) (lf 119856096297014) (lf 46730922074117) (lf 46730922074117)) (node (lf 11584834534455804051498) (lf 8486457131592242069548) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 122610379350219) (lf 7674593206973476683784) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260675) (lf 891813892027105312) (lf 3260675) (lf 3260675))) (node (node (lf 85837127663781805736280076) (lf 119854284357643) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 117111747289283) (lf 954865381221597242) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025113761) (lf 7674539165976971395084) (lf 123710025113761) (lf 123710025113761)) (node (lf 3391789) (lf 882806693175001126) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9463472261) (lf 3359079) (lf 8560262142076933308496) (lf 9463472261)) (node (lf 126455045701766) (lf 1117012562409111576) (lf 126455045701766) (lf 126455045701766)) (node (lf 130306155323533) (lf 9150611993433217990732) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040960203) (lf 855785094202769428) (lf 16040960203) (lf 16040960203))) (node (node (lf 1302663) (lf 126452897726488) (lf 1302663) (lf 1302663)) (node (lf 12819243183) (lf 9150566931048665137180) (lf 12819243183) (lf 12819243183)) (node (lf 121510599237781) (lf 7231790284410349322248) (lf 121510599237781) (lf 121510599237781)) (node (lf 135255098540210) (lf 8191102050933888303130) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 84022336846697872777953286) (lf 918836587893719098) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4362575917) (lf 9150620983040286703660) (lf 4362575917) (lf 4362575917)) (node (lf 6510321749) (lf 8781442887394336833544) (lf 6510321749) (lf 6510321749)) (node (lf 3260685) (lf 8781623044573571514400) (lf 3260685) (lf 3260685))) (node (node (lf 990878240020267148) (lf 125351842578443) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12027736546106338197510) (lf 8412670162993851039802) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15369789635) (lf 7969741114352389636108) (lf 15369789635) (lf 15369789635)) (node (lf 3309887) (lf 8191327237512327004198) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1677860873) (lf 3391859) (lf 1677860873) (lf 1677860873)) (node (lf 1333122667527831560) (lf 8264916049926136627228) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 6375989319) (lf 1035944470044786772) (lf 6375989319) (lf 6375989319)) (node (lf 7315693613) (lf 828750302432985110) (lf 7315693613) (lf 7315693613))) (node (node (lf 5436088337) (lf 1035913683047514123) (lf 5436088337) (lf 5436088337)) (node (lf 7583834161) (lf 1008900880973873196) (lf 7583834161) (lf 7583834161)) (node (lf 16577716375) (lf 6125012661583527231496) (lf 16577716375) (lf 16577716375)) (node (lf 1693419988264583256) (lf 7453367395972985421850) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10330573015638421454856) (lf 123154362794048) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 105015844126878) (lf 126450682822710) (lf 105015844126878) (lf 105015844126878)) (node (lf 1826911) (lf 7969930263337716285448) (lf 1826911) (lf 1826911)) (node (lf 3424537) (lf 891809487940616228) (lf 3424537) (lf 3424537))) (node (node (lf 14966595743) (lf 1026906483658555416) (lf 14966595743) (lf 14966595743)) (node (lf 15638143175) (lf 1035930176393625658) (lf 15638143175) (lf 15638143175)) (node (lf 129757943210210) (lf 909828289194442764) (lf 129757943210210) (lf 129757943210210)) (node (lf 3260743) (lf 7231979457584931782704) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548883) (lf 3211609) (lf 8781695110963702595632) (lf 548883)) (node (lf 123705863938193) (lf 7516635160) (lf 123705863938193) (lf 123705863938193)) (node (lf 99739700883462732043010058) (lf 1117012562409111616) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135805324288167) (lf 5903633724897170210836) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 112710479126669) (lf 3383707) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941055082509) (lf 8412553052910864777244) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716473473078771728) (lf 1117018059967430756) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 62129856946281) (lf 7231916392896497319958) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013707411) (lf 1116987273641295883) (lf 12013707411) (lf 12013707411)) (node (lf 1458324) (lf 94565516705836) (lf 1458324) (lf 1458324)) (node (lf 2040025) (lf 891787497707962376) (lf 2040025) (lf 2040025)) (node (lf 17181802716) (lf 7969741125347505913888) (lf 17181802716) (lf 17181802716))) (node (node (lf 1286173) (lf 1117004865827602443) (lf 1286173) (lf 1286173)) (node (lf 8338874188302428700867) (lf 1117012562409111606) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332689952801) (lf 8191020978444014092300) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227943) (lf 828755801064947750) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597603) (lf 3408225) (lf 7969876249829001691198) (lf 1597603)) (node (lf 1017911383730471075) (lf 136347495432216) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 44535388872717) (lf 9150539935839179931724) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584161895) (lf 7674566191972782178324) (lf 7584161895) (lf 7584161895))) (node (node (lf 385055) (lf 102258473893899) (lf 385055) (lf 385055)) (node (lf 3288719403) (lf 8486421093999130017820) (lf 3288719403) (lf 3288719403)) (node (lf 1728707) (lf 630578717038575624) (lf 1728707) (lf 1728707)) (node (lf 974931) (lf 8560226081394077073430) (lf 974931) (lf 974931))) (node (node (lf 10182981046451145187332) (lf 126452897726518) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 11584834533905444192282) (lf 8412697176895033917484) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 122610245001371) (lf 8781397851398063046664) (lf 122610245001371) (lf 122610245001371)) (node (lf 3482023) (lf 7453340377673756033056) (lf 3482023) (lf 3482023))) (node (node (lf 88521223397517) (lf 1026943869403299936) (lf 88521223397517) (lf 88521223397517)) (node (lf 15369609413) (lf 1035930175722225722) (lf 15369609413) (lf 15369609413)) (node (lf 141302345375905) (lf 8781343810401557757964) (lf 141302345375905) (lf 141302345375905)) (node (lf 3522861) (lf 972878685722574886) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13221601413) (lf 3539303) (lf 8781695132953935151192) (lf 13221601413)) (node (lf 2617548809) (lf 1117015860944044056) (lf 2617548809) (lf 2617548809)) (node (lf 8707800064226900869260) (lf 8265123246295321624660) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040681643) (lf 7969849205141493235732) (lf 16040681643) (lf 16040681643))) (node (node (lf 1695903) (lf 136348502523928) (lf 1695903) (lf 1695903)) (node (lf 16040452267) (lf 9150593952646429409308) (lf 16040452267) (lf 16040452267)) (node (lf 990910679573217428) (lf 8781316786604770230280) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 991351) (lf 7453250302382673575962) (lf 991351) (lf 991351))) (node (node (lf 86871553228934) (lf 1008908580441292858) (lf 86871553228934) (lf 86871553228934)) (node (lf 35738356244535) (lf 954865381221548086) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241820701) (lf 972878683709308936) (lf 6241820701) (lf 6241820701)) (node (lf 3244303) (lf 101166210138148) (lf 3244303) (lf 3244303))) (node (node (lf 2214846487) (lf 126452897808486) (lf 2214846487) (lf 2214846487)) (node (lf 1630403) (lf 8265123232001670463546) (lf 1630403) (lf 1630403)) (node (lf 15504007331) (lf 7453250294686092181516) (lf 15504007331) (lf 15504007331)) (node (lf 3440961) (lf 7010555475006696325162) (lf 3440961) (lf 3440961)))) (node (node (node (lf 106507) (lf 3408249) (lf 106507) (lf 106507)) (node (lf 10994520702000933650442) (lf 9150359765465805717532) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14027448519) (lf 8486511200076538052698) (lf 14027448519) (lf 14027448519)) (node (lf 1941709) (lf 7969714098252183502870) (lf 1941709) (lf 1941709))) (node (node (lf 11879456909) (lf 94561624227851) (lf 11879456909) (lf 11879456909)) (node (lf 97318457409680) (lf 1116987273641377836) (lf 97318457409680) (lf 97318457409680)) (node (lf 1108004269683425430) (lf 7305604282303086018568) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 136905775456441) (lf 7969903251635556663322) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 85231410240267290920763402) (lf 125353654517824) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11806208975238779502624) (lf 981896874993221686) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 6510338079) (lf 8560262102494514708488) (lf 6510338079) (lf 6510338079)) (node (lf 3195163) (lf 1044931877552914468) (lf 3195163) (lf 3195163))) (node (node (lf 12819095703) (lf 94561624227864) (lf 12819095703) (lf 12819095703)) (node (lf 15638077637) (lf 981896874993221696) (lf 15638077637) (lf 15638077637)) (node (lf 1892455) (lf 7674701295563557027852) (lf 1892455) (lf 1892455)) (node (lf 3195211) (lf 8560145030894435418160) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 972881985465417790) (lf 1138821)) (node (lf 1008894837821505680) (lf 981886979388424216) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13893214411) (lf 1117015860944044096) (lf 13893214411) (lf 13893214411)) (node (lf 135805189808295) (lf 828744804740546580) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 112711552835717) (lf 3506559) (lf 112711552835717) (lf 112711552835717)) (node (lf 90673421238057828838834188) (lf 918820090991345692) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027432081) (lf 765696606900404250) (lf 14027432081) (lf 14027432081)) (node (lf 62129856716849) (lf 8781442895090918227990) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14161207443) (lf 9060220982) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578662) (lf 8265060173910305767468) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711950553) (lf 999873890375467016) (lf 16711950553) (lf 16711950553)) (node (lf 210014640521278) (lf 7010555469509138186272) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 51129505521691) (lf 1026937269984591883) (lf 51129505521691) (lf 51129505521691)) (node (lf 55531042021381) (lf 1117015860944044086) (lf 55531042021381) (lf 55531042021381)) (node (lf 53332287299617) (lf 7453160222693544607756) (lf 53332287299617) (lf 53332287299617)) (node (lf 3424553) (lf 828759099599880230) (lf 3424553) (lf 3424553)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 7969930293024530235454) (lf 2483101701)) (node (lf 1368103) (lf 1008922871206674456) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114947084) (lf 981896876469731404) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8121032805) (lf 936830091722522644) (lf 8121032805) (lf 8121032805))) (node (node (lf 1187979) (lf 112159246352408) (lf 1187979) (lf 1187979)) (node (lf 3154468903) (lf 8412670146501176623132) (lf 3154468903) (lf 3154468903)) (node (lf 1744981) (lf 7453115184498247565320) (lf 1744981) (lf 1744981)) (node (lf 679987) (lf 7010483408616565243930) (lf 679987) (lf 679987))) (node (node (lf 10537312389) (lf 7516635147) (lf 10537312389) (lf 10537312389)) (node (lf 104466155454634) (lf 8412724198492798189612) (lf 104466155454634) (lf 104466155454634)) (node (lf 999920078253801626) (lf 828759097586614280) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178761) (lf 8560145022098342395936) (lf 3178761) (lf 3178761))) (node (node (lf 121506572230797) (lf 123154362925152) (lf 121506572230797) (lf 121506572230797)) (node (lf 15369543813) (lf 8043699252721969889338) (lf 15369543813) (lf 15369543813)) (node (lf 9445746397715736690848) (lf 7674566187574735667212) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3473719) (lf 7674701309857208188966) (lf 3473719) (lf 3473719)))) (node (node (node (lf 188423) (lf 3342703) (lf 188423) (lf 188423)) (node (lf 7046750217) (lf 126451354222616) (lf 7046750217) (lf 7046750217)) (node (lf 1695823) (lf 9150566961834990714964) (lf 1695823) (lf 1695823)) (node (lf 130857723052202) (lf 7969930269934786052116) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1140957193) (lf 85765531074571) (lf 1140957193) (lf 1140957193)) (node (lf 1450033) (lf 1035913683719208988) (lf 1450033) (lf 1450033)) (node (lf 14564352199) (lf 6493929528659879837704) (lf 14564352199) (lf 14564352199)) (node (lf 974903) (lf 8560054946807259938842) (lf 974903) (lf 974903))) (node (node (lf 18143619768329) (lf 102262098051083) (lf 18143619768329) (lf 18143619768329)) (node (lf 4228341815) (lf 1035930175722176566) (lf 4228341815) (lf 4228341815)) (node (lf 14832853197) (lf 7674701293364533772296) (lf 14832853197) (lf 14832853197)) (node (lf 3195157) (lf 972868784883023908) (lf 3195157) (lf 3195157))) (node (node (lf 4228112411) (lf 1117019160754192486) (lf 4228112411) (lf 4228112411)) (node (lf 15503777987) (lf 9150566947541339553850) (lf 15503777987) (lf 15503777987)) (node (lf 57731139018789) (lf 8781415867995595816972) (lf 57731139018789) (lf 57731139018789)) (node (lf 3547567) (lf 7453340383171314171946) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1155211) (lf 3506553) (lf 1155211) (lf 1155211)) (node (lf 11611234467) (lf 954848888547098652) (lf 11611234467) (lf 11611234467)) (node (lf 14966972619) (lf 1026940569324912730) (lf 14966972619) (lf 14966972619)) (node (lf 15906480301) (lf 792716001010810902) (lf 15906480301) (lf 15906480301))) (node (node (lf 14026940553) (lf 918828887084204043) (lf 14026940553) (lf 14026940553)) (node (lf 1466419) (lf 8043618180232095678508) (lf 1466419) (lf 1466419)) (node (lf 66526963769429) (lf 6493974564656153624584) (lf 66526963769429) (lf 66526963769429)) (node (lf 141303956054201) (lf 8781587012478017601562) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 120407194837147) (lf 7516717067) (lf 120407194837147) (lf 120407194837147)) (node (lf 4765294659) (lf 112157702848566) (lf 4765294659) (lf 4765294659)) (node (lf 123710025195727) (lf 5682263784414951669772) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326235) (lf 882809985133166628) (lf 3326235) (lf 3326235))) (node (node (lf 35736342749213) (lf 1008900880973791256) (lf 35736342749213) (lf 35736342749213)) (node (lf 15637979273) (lf 112157702848576) (lf 15637979273) (lf 15637979273)) (node (lf 61029808136231) (lf 7453367388276404027404) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457357) (lf 8781532981377116962864) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 90117) (lf 3260753) (lf 7969930285327948841008) (lf 90117)) (node (lf 53330676293661) (lf 102258474139672) (lf 53330676293661) (lf 53330676293661)) (node (lf 1044953874766020804) (lf 1035944469373550656) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 131407277777123) (lf 8191264172823892541452) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 42334217805837) (lf 3391869) (lf 42334217805837) (lf 42334217805837)) (node (lf 6862972516324592599178) (lf 85769423601692) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1712209) (lf 8486529217773582450784) (lf 1712209) (lf 1712209)) (node (lf 7584210991) (lf 828753600967917590) (lf 7584210991) (lf 7584210991))) (node (node (lf 1204243) (lf 1008900883859898412) (lf 1204243) (lf 1204243)) (node (lf 1466531) (lf 9150422824656682041388) (lf 1466531) (lf 1466531)) (node (lf 1549304248956297240) (lf 7969714090555602108424) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 893021) (lf 936836688792289312) (lf 893021) (lf 893021))) (node (node (lf 120409073901723) (lf 981896874993221643) (lf 120409073901723) (lf 120409073901723)) (node (lf 14161584323) (lf 1035944469373550646) (lf 14161584323) (lf 14161584323)) (node (lf 1008928926708908190) (lf 6493920523659648335884) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3490077) (lf 1071961172301299748) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1204359) (lf 3539291) (lf 1071964475802632260) (lf 1204359)) (node (lf 2886000675) (lf 1116994970222805016) (lf 2886000675) (lf 2886000675)) (node (lf 14698504387) (lf 1117019159478976576) (lf 14698504387) (lf 14698504387)) (node (lf 9076870068535266164902) (lf 6272586620770541846548) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 139275) (lf 85770966892568) (lf 139275) (lf 139275)) (node (lf 130304007577741) (lf 1035913683047809052) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107603027) (lf 96764875374628) (lf 6107603027) (lf 6107603027)) (node (lf 13577312605488510992432) (lf 7674701301061115166742) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 46730922074131) (lf 116553870131211) (lf 46730922074131) (lf 46730922074131)) (node (lf 1531963) (lf 8043735273822407524396) (lf 1531963) (lf 1531963)) (node (lf 12765570287955624935450) (lf 7010510420318724866056) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3195139) (lf 8560081971703559094304) (lf 3195139) (lf 3195139))) (node (node (lf 85835946946058649289785356) (lf 1008926169741606923) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 13758931139) (lf 1117019159478976566) (lf 13758931139) (lf 13758931139)) (node (lf 123710025179345) (lf 7010456379322219577356) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309867) (lf 8560081975002093977638) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483200005) (lf 3457381) (lf 8560289153779092930622) (lf 2483200005)) (node (lf 127005338427555) (lf 1008926169741606936) (lf 127005338427555) (lf 127005338427555)) (node (lf 121509793849485) (lf 9150593979034708475980) (lf 121509793849485) (lf 121509793849485)) (node (lf 16712016101) (lf 7010555462912068419604) (lf 16712016101) (lf 16712016101))) (node (node (lf 1302667) (lf 123151744958475) (lf 1302667) (lf 1302667)) (node (lf 7449600047) (lf 8412697168098940895260) (lf 7449600047) (lf 7449600047)) (node (lf 102762974708232082422267924) (lf 6493920521460625080328) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1859795) (lf 7010510430214329516058) (lf 1859795) (lf 1859795))) (node (node (lf 1237015) (lf 102258876825611) (lf 1237015) (lf 1237015)) (node (lf 4362575931) (lf 1026915280557473836) (lf 4362575931) (lf 4362575931)) (node (lf 6241869909) (lf 7674638242969750470664) (lf 6241869909) (lf 6241869909)) (node (lf 3178765) (lf 8560226086891635212320) (lf 3178765) (lf 3178765))) (node (node (lf 720662262378037388) (lf 1035953265466703883) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8412670172895966150788) (lf 9150503897146556252218) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778806307) (lf 1044912086343516172) (lf 6778806307) (lf 6778806307)) (node (lf 3473723) (lf 7969930279830390702118) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1368199) (lf 3482023) (lf 1368199) (lf 1368199)) (node (lf 1333122667527847972) (lf 7527046286976412385308) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 5302214727) (lf 8486529211176512684116) (lf 5302214727) (lf 5302214727)) (node (lf 7584194637) (lf 720658406167543830) (lf 7584194637) (lf 7584194637))) (node (node (lf 3288473609) (lf 954848888546885643) (lf 3288473609) (lf 3288473609)) (node (lf 7583703085) (lf 918828887084285996) (lf 7583703085) (lf 7583703085)) (node (lf 14967005383) (lf 7969669054559328321544) (lf 14967005383) (lf 14967005383)) (node (lf 2039929) (lf 7453340374375221149722) (lf 2039929) (lf 2039929))) (node (node (lf 48929945329673) (lf 119852807749639) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819316894) (lf 119852807749686) (lf 12819316894) (lf 12819316894)) (node (lf 14832804045) (lf 7674728314962298044424) (lf 14832804045) (lf 14832804045)) (node (lf 3277079) (lf 101166881308708) (lf 3277079) (lf 3277079))) (node (node (lf 10805829787) (lf 837755296490422296) (lf 10805829787) (lf 10805829787)) (node (lf 14564335815) (lf 8486529196882861523002) (lf 14564335815) (lf 14564335815)) (node (lf 107598678076773038304034852) (lf 8560081960708442816524) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3162439) (lf 972878686393663536) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 286731) (lf 3424597) (lf 8560262124484747264048) (lf 286731)) (node (lf 87046201075363972919820304) (lf 123151745204248) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1044953874766020744) (lf 1026940568519524416) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 131407277777095) (lf 8781623033578455236620) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 81000834017453136196747268) (lf 3506557) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 24741897609229) (lf 7822257242551085383708) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396644407632502292496) (lf 9150621011627589025888) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16040911055) (lf 7969741119849947774998) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570224147) (lf 94567060602924) (lf 5570224147) (lf 5570224147)) (node (lf 12416606357) (lf 1008900880973955116) (lf 12416606357) (lf 12416606357)) (node (lf 16711885013) (lf 792708304429416456) (lf 16711885013) (lf 16711885013)) (node (lf 2105581) (lf 828753601639006240) (lf 2105581) (lf 2105581))) (node (node (lf 8043618172539944263818) (lf 1035940071326973963) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 15235342531) (lf 1026940568519524406) (lf 15235342531) (lf 15235342531)) (node (lf 53332690051105) (lf 7453151215494289850380) (lf 53332690051105) (lf 53332690051105)) (node (lf 3244321) (lf 999917870841004068) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597579) (lf 3318163) (lf 1071971072872398928) (lf 1597579)) (node (lf 15235080355) (lf 125351036977176) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921869) (lf 8412670172889455689804) (lf 44535388921869) (lf 44535388921869)) (node (lf 66527500755045) (lf 6493974571253223391252) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 253963) (lf 9060139032) (lf 253963) (lf 253963)) (node (lf 129753983303820) (lf 8043699236229295472668) (lf 129753983303820) (lf 129753983303820)) (node (lf 14295916739) (lf 909831586185822270) (lf 14295916739) (lf 14295916739)) (node (lf 958547) (lf 7674728322658879438870) (lf 958547) (lf 958547))) (node (node (lf 10182728842672787832836) (lf 123154362794038) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11584834534455804051482) (lf 954857686519414828) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 122610379350171) (lf 7969741112153366380552) (lf 122610379350171) (lf 122610379350171)) (node (lf 3318163) (lf 936849888300892192) (lf 3318163) (lf 3318163))) (node (node (lf 85837127663780156267462668) (lf 1117012562409111559) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 125907840311491) (lf 981886979388473402) (lf 125907840311491) (lf 125907840311491)) (node (lf 141302345490593) (lf 7969687071156861091852) (lf 141302345490593) (lf 141302345490593)) (node (lf 3440941) (lf 891813892429758502) (lf 3440941) (lf 3440941)))) (node (node (node (lf 10000343173) (lf 3408231) (lf 8781623070961850581072) (lf 10000343173)) (node (lf 126455515504774) (lf 1026943867054456856) (lf 126455515504774) (lf 126455515504774)) (node (lf 130305886822541) (lf 1035940071998275660) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906463915) (lf 972878684514615316) (lf 15906463915) (lf 15906463915))) (node (node (lf 1433735) (lf 126450682494987) (lf 1433735) (lf 1433735)) (node (lf 16040468655) (lf 8412724189696705167388) (lf 16040468655) (lf 16040468655)) (node (lf 119311307415701) (lf 7674512142180183867400) (lf 119311307415701) (lf 119311307415701)) (node (lf 991349) (lf 6494019610548032061466) (lf 991349) (lf 991349))) (node (node (lf 10256524826167014998022) (lf 954865381221548043) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 4362575901) (lf 1116987273641852972) (lf 4362575901) (lf 4362575901)) (node (lf 6510321741) (lf 855785093397463048) (lf 6510321741) (lf 6510321741)) (node (lf 3326221) (lf 8560289137286418513952) (lf 3326221) (lf 3326221))) (node (node (lf 990879889489035404) (lf 125353654616164) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1468229558850871302) (lf 8486457139288823463994) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 15369789603) (lf 8191102043237306908684) (lf 15369789603) (lf 15369789603)) (node (lf 3350935) (lf 8560262118987189125158) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9739988966106397196292) (lf 3473779) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1400875) (lf 8412490002516081475612) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 9150621005030519259220) (lf 7449731143) (lf 7449731143)) (node (lf 7315497005) (lf 7010483406417541988374) (lf 7315497005) (lf 7315497005))) (node (node (lf 5436219409) (lf 85769423388683) (lf 5436219409) (lf 5436219409)) (node (lf 7583703057) (lf 1026915279751790636) (lf 7583703057) (lf 7583703057)) (node (lf 1108007568621060294) (lf 6272586614173472079880) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 1693419988130267224) (lf 7674728324857902694426) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10330573015638421438472) (lf 123151745286155) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 35738356162593) (lf 7516717110) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690034767) (lf 8191291192222633558024) (lf 53332690034767) (lf 53332690034767)) (node (lf 3490073) (lf 909823886718533668) (lf 3490073) (lf 3490073))) (node (node (lf 10671579287) (lf 1035913683047514136) (lf 10671579287) (lf 10671579287)) (node (lf 14564253833) (lf 9150620990736868098106) (lf 14564253833) (lf 14564253833)) (node (lf 127558718603460) (lf 936849886958714892) (lf 127558718603460) (lf 127558718603460)) (node (lf 3293511) (lf 7453340386469849055280) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548899) (lf 3227993) (lf 882809992917844030) (lf 548899)) (node (lf 88521290514576) (lf 102258876825624) (lf 88521290514576) (lf 88521290514576)) (node (lf 12175202411205714526218) (lf 1026943867054456896) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 128108608413863) (lf 675621310382129172) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 112711552868493) (lf 3408255) (lf 112711552868493) (lf 112711552868493)) (node (lf 33538124849165) (lf 8486340029205837201436) (lf 33538124849165) (lf 33538124849165)) (node (lf 12396716473473078755344) (lf 1117019159479058534) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 62129856946225) (lf 7305703369191469744150) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14161191059) (lf 102263641554998) (lf 14161191059) (lf 14161191059)) (node (lf 1507476) (lf 1116987273641459756) (lf 1507476) (lf 1507476)) (node (lf 15101272277) (lf 909801896485879816) (lf 15101272277) (lf 15101272277)) (node (lf 7449862207) (lf 8560036935707285307424) (lf 7449862207) (lf 7449862207))) (node (node (lf 18143888236565) (lf 1117004867103031372) (lf 18143888236565) (lf 18143888236565)) (node (lf 1613893) (lf 1026943867054456886) (lf 1613893) (lf 1613893)) (node (lf 53332555800657) (lf 8559955859918876213260) (lf 53332555800657) (lf 53332555800657)) (node (lf 3260711) (lf 7010528451209908797478) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7158066364012550996100) (lf 3440993) (lf 8560172060188781084734) (lf 7158066364012550996100)) (node (lf 6778298403) (lf 1008918473160097816) (lf 6778298403) (lf 6778298403)) (node (lf 51132458639373) (lf 8265123241897275113548) (lf 51132458639373) (lf 51132458639373)) (node (lf 8121032807) (lf 7969714097152671875092) (lf 8121032807) (lf 8121032807))) (node (node (lf 647199) (lf 102263909990424) (lf 647199) (lf 647199)) (node (lf 3288719399) (lf 9150503880653881835548) (lf 3288719399) (lf 3288719399)) (node (lf 1728659) (lf 6124949611188743929864) (lf 1728659) (lf 1728659)) (node (lf 974899) (lf 8560262110191096102934) (lf 974899) (lf 974899))) (node (node (lf 10537312403) (lf 126450682740747) (lf 10537312403) (lf 10537312403)) (node (lf 105015911276699) (lf 8486484153190006341676) (lf 105015911276699) (lf 105015911276699)) (node (lf 120410684874907) (lf 6494019600652427411464) (lf 120410684874907) (lf 120410684874907)) (node (lf 3514795) (lf 7674701306558673305632) (lf 3514795) (lf 3514795))) (node (node (lf 121506840682651) (lf 1026943867054456843) (lf 121506840682651) (lf 121506840682651)) (node (lf 13758931077) (lf 102262098100282) (lf 13758931077) (lf 13758931077)) (node (lf 9445746397716005191888) (lf 6493974566855176880140) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3359031) (lf 999900283486847014) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221666949) (lf 3342701) (lf 13221666949) (lf 13221666949)) (node (lf 7046750245) (lf 1035953265466703896) (lf 7046750245) (lf 7046750245)) (node (lf 8707854109071898132620) (lf 8412697198885266473044) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15235375275) (lf 8560145015501272629268) (lf 15235375275) (lf 15235375275))) (node (node (lf 1695919) (lf 136347495104523) (lf 1695919) (lf 1695919)) (node (lf 12819226791) (lf 8486529180390187106332) (lf 12819226791) (lf 12819226791)) (node (lf 972894631594852500) (lf 5903633718300100444168) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8121147495) (lf 7674611231267590848538) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143619768341) (lf 1026922976333217803) (lf 18143619768341) (lf 18143619768341)) (node (lf 4362592315) (lf 981886979388424246) (lf 4362592315) (lf 4362592315)) (node (lf 6241755165) (lf 1044936277747367944) (lf 6241755165) (lf 6241755165)) (node (lf 3260687) (lf 855775192826560548) (lf 3260687) (lf 3260687))) (node (node (lf 4228128799) (lf 126451354222603) (lf 4228128799) (lf 4228128799)) (node (lf 15503777987) (lf 8412697184591615311930) (lf 15503777987) (lf 15503777987)) (node (lf 1859779) (lf 7969759128750899150860) (lf 1859779) (lf 1859779)) (node (lf 3473729) (lf 8560081977201117233194) (lf 3473729) (lf 3473729)))) (node (node (node (lf 221195) (lf 3424633) (lf 221195) (lf 221195)) (node (lf 102816082665643) (lf 837755296490635292) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966989007) (lf 1008926170815397978) (lf 14966989007) (lf 14966989007)) (node (lf 1941677) (lf 8191075027137100775446) (lf 1941677) (lf 1941677))) (node (node (lf 14026940557) (lf 837764092583575559) (lf 14026940557) (lf 14026940557)) (node (lf 97318457409680) (lf 837764092986343468) (lf 97318457409680) (lf 97318457409680)) (node (lf 1108007568620961942) (lf 7453178234893030866952) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 136905775325369) (lf 7969930273233320935450) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 85232590831888008332066826) (lf 126452897726528) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1441187619047604256) (lf 1008918473160097846) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6376087631) (lf 8781623031379431981064) (lf 6376087631) (lf 6376087631)) (node (lf 3244315) (lf 104465953177636) (lf 3244315) (lf 3244315))) (node (node (lf 14966579351) (lf 837764092583575576) (lf 14966579351) (lf 14966579351)) (node (lf 14027366537) (lf 1008918473160097856) (lf 14027366537) (lf 14027366537)) (node (lf 61029942616135) (lf 7969849200743446724620) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342667) (lf 8781505959779352690736) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 1044939579503476798) (lf 1204357)) (node (lf 123156108132496) (lf 1008908577555300376) (lf 123156108132496) (lf 123156108132496)) (node (lf 120410282221763) (lf 1035953265466703936) (lf 120410282221763) (lf 120410282221763)) (node (lf 9076870068535266394310) (lf 7010438369321756573716) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 112711552966797) (lf 3539327) (lf 112711552966797) (lf 112711552966797)) (node (lf 90673421238059478307602444) (lf 954848888547180572) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 123709085556881) (lf 909811794976522266) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129722695761) (lf 855785094336987158) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013756563) (lf 4295409675) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503578646) (lf 8412634126500250615852) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1794139) (lf 1044909887320260616) (lf 1794139) (lf 1794139)) (node (lf 210014103650366) (lf 7231916398394055458848) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 15944730714125) (lf 1035944469373550603) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953868503918561476612) (lf 1035953265466703926) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 12986944728738600517712) (lf 7969669056758351577100) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3457321) (lf 7010555472807673069606) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630585349) (lf 3539297) (lf 8191291221909447508030) (lf 4630585349)) (node (lf 3691307043) (lf 1026937269984591896) (lf 3691307043) (lf 3691307043)) (node (lf 100344827939107644646129676) (lf 9150566957436944203852) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8121098345) (lf 828753600833699860) (lf 8121098345) (lf 8121098345))) (node (node (lf 1187975) (lf 112155286503435) (lf 1187975) (lf 1187975)) (node (lf 4228243499) (lf 8486457122796149047324) (lf 4228243499) (lf 4228243499)) (node (lf 48933972254741) (lf 5534689829625983565832) (lf 48933972254741) (lf 48933972254741)) (node (lf 13651122103079349665842) (lf 7674566195271317061658) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 117108525670533) (lf 136348502523958) (lf 117108525670533) (lf 117108525670533)) (node (lf 104466155454618) (lf 8486511174787770613804) (lf 104466155454618) (lf 104466155454618)) (node (lf 990912328639266970) (lf 7010555456314998652936) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211529) (lf 8781505950983259668512) (lf 3211529) (lf 3211529))) (node (node (lf 88521223348365) (lf 123152819290123) (lf 88521223348365) (lf 88521223348365)) (node (lf 125908377247941) (lf 8265060181606887161914) (lf 125908377247941) (lf 125908377247941)) (node (lf 9445746396616225063072) (lf 7969714092754625363980) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3522871) (lf 7969849215037097885734) (lf 3522871) (lf 3522871)))) (node (node (node (lf 319495) (lf 3375473) (lf 319495) (lf 319495)) (node (lf 3288637449) (lf 136347495825432) (lf 3288637449) (lf 3288637449)) (node (lf 5436465227) (lf 8412724220483030745172) (lf 5436465227) (lf 5436465227)) (node (lf 129757540335786) (lf 8191327227616722354196) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 2214731789) (lf 837755296490422283) (lf 2214731789) (lf 2214731789)) (node (lf 4362477615) (lf 9150620974244193681436) (lf 4362477615) (lf 4362477615)) (node (lf 14564352151) (lf 828744803935240200) (lf 14564352151) (lf 14564352151)) (node (lf 7986798647) (lf 8781415875692177211418) (lf 7986798647) (lf 7986798647))) (node (node (lf 48930482233367) (lf 1116994970222805003) (lf 48930482233367) (lf 48930482233367)) (node (lf 4228309039) (lf 102262098051126) (lf 4228309039) (lf 4228309039)) (node (lf 14832853149) (lf 7969849198544423469064) (lf 14832853149) (lf 14832853149)) (node (lf 3326229) (lf 999890383049900068) (lf 3326229) (lf 3326229))) (node (node (lf 6375596059) (lf 136347495825419) (lf 6375596059) (lf 6375596059)) (node (lf 14027382981) (lf 8412724206189379584058) (lf 14027382981) (lf 14027382981)) (node (lf 59930162274341) (lf 7010555458514021908492) (lf 59930162274341) (lf 59930162274341)) (node (lf 3178821) (lf 7674701312056231444522) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1269899) (lf 3539321) (lf 1269899) (lf 1269899)) (node (lf 12550774955) (lf 981870486713974812) (lf 12550774955) (lf 12550774955)) (node (lf 16040714443) (lf 9150612001129799385178) (lf 16040714443) (lf 16040714443)) (node (lf 1957999) (lf 855766396733521942) (lf 1957999) (lf 1957999))) (node (node (lf 11879587985) (lf 954857684640038923) (lf 11879587985) (lf 11879587985)) (node (lf 3959873587) (lf 8264979109117012951084) (lf 3959873587) (lf 3959873587)) (node (lf 53332287332377) (lf 828750301493461000) (lf 53332287332377) (lf 53332287332377)) (node (lf 136904835801273) (lf 8781650062872800903194) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 102814874558611) (lf 136348502523968) (lf 102814874558611) (lf 102814874558611)) (node (lf 5033730115) (lf 1117004865827602486) (lf 5033730115) (lf 5033730115)) (node (lf 123710025195679) (lf 5903624713299868942348) (lf 123710025195679) (lf 123710025195679)) (node (lf 3375389) (lf 891817184522125348) (lf 3375389) (lf 3375389))) (node (node (lf 53330676293663) (lf 1026915279751708696) (lf 53330676293663) (lf 53330676293663)) (node (lf 15638143185) (lf 1117004865827602496) (lf 15638143185) (lf 15638143185)) (node (lf 108203214782563847118798918) (lf 7969876222341210996748) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490125) (lf 7674737344151785357360) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 155653) (lf 3342673) (lf 8191291214212866113584) (lf 155653)) (node (lf 53330676293657) (lf 4295409688) (lf 53330676293657) (lf 53330676293657)) (node (lf 972891882010476680) (lf 116555749425216) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 128108608643271) (lf 8781559983183671934988) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 80999653353768227677749252) (lf 3416479) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 1116978477548355612) (lf 1417261) (lf 1417261)) (node (lf 62128917192781) (lf 1026943867859796064) (lf 62128917192781) (lf 62128917192781)) (node (lf 7449927759) (lf 7010510428015306260502) (lf 7449927759) (lf 7449927759))) (node (node (lf 1543675923) (lf 1026915279751708683) (lf 1543675923) (lf 1543675923)) (node (lf 1466515) (lf 918828887084367916) (lf 1466515) (lf 1466515)) (node (lf 12691900407449987481624) (lf 8560009900915381501960) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 892989) (lf 972865486348124192) (lf 892989) (lf 892989))) (node (node (lf 120409073868947) (lf 1008918473160097803) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235326147) (lf 116555749425206) (lf 15235326147) (lf 15235326147)) (node (lf 1843297) (lf 7010429357724455305228) (lf 1843297) (lf 1843297)) (node (lf 3522845) (lf 972891874627551268) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597575) (lf 3162463) (lf 972886383511928902) (lf 1597575)) (node (lf 3422904355) (lf 116553870213144) (lf 3422904355) (lf 3422904355)) (node (lf 8043708269824413548682) (lf 136347495825472) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9076870067985174806694) (lf 7010456383720266088468) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 253969) (lf 85763786211339) (lf 253969) (lf 253969)) (node (lf 96768634470540) (lf 85769423683612) (lf 96768634470540) (lf 96768634470540)) (node (lf 5704933395) (lf 855780694075883568) (lf 5704933395) (lf 5704933395)) (node (lf 13577312605488242360368) (lf 7969849206241004863510) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 46731190509587) (lf 119855827861558) (lf 46731190509587) (lf 46731190509587)) (node (lf 34638710399003) (lf 8265096202707324796972) (lf 34638710399003) (lf 34638710399003)) (node (lf 12765561280206010400794) (lf 7231871349203642138632) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3227907) (lf 8781442900588476366880) (lf 3227907) (lf 3227907))) (node (node (lf 85837127537679366701088780) (lf 1026940568519524363) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 14295802051) (lf 136347495825462) (lf 14295802051) (lf 14295802051)) (node (lf 123710025179297) (lf 7305604284502109274124) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326251) (lf 8781442903887011250214) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630683653) (lf 3506533) (lf 7969903274725300846660) (lf 4630683653)) (node (lf 95668720124038) (lf 1026940568519524376) (lf 95668720124038) (lf 95668720124038)) (node (lf 114912724033677) (lf 8486529206778466173004) (lf 114912724033677) (lf 114912724033677)) (node (lf 136355080093924) (lf 7969786154746709934100) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1433739) (lf 125353386082328) (lf 1433739) (lf 1433739)) (node (lf 11879702699) (lf 8486484144393913319452) (lf 11879702699) (lf 11879702699)) (node (lf 102762974726246480931749908) (lf 828743704423596040) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1859763) (lf 7305658335394219212826) (lf 1859763) (lf 1859763))) (node (node (lf 30238247673875) (lf 102263910039610) (lf 30238247673875) (lf 30238247673875)) (node (lf 4094124077) (lf 9150611975841031946284) (lf 4094124077) (lf 4094124077)) (node (lf 6241869901) (lf 7969786148149640167432) (lf 6241869901) (lf 6241869901)) (node (lf 3195149) (lf 8781587015776552484896) (lf 3195149) (lf 3195149))) (node (node (lf 990879889489084564) (lf 1035953267949748324) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1630279) (lf 8043735281518988918842) (lf 1630279) (lf 1630279)) (node (lf 15504023779) (lf 828753600296828940) (lf 15504023779) (lf 15504023779)) (node (lf 3506491) (lf 8191291208715307974694) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1630343) (lf 3506545) (lf 1630343) (lf 1630343)) (node (lf 1333122666856742920) (lf 7822194192156302082076) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 6375989323) (lf 1026937270790029396) (lf 6375989323) (lf 6375989323)) (node (lf 7584194605) (lf 6125039690877872898070) (lf 7584194605) (lf 7584194605))) (node (node (lf 5435957257) (lf 981870486713761803) (lf 5435957257) (lf 5435957257)) (node (lf 62126769446957) (lf 954857684640120876) (lf 62126769446957) (lf 62126769446957)) (node (lf 16577716423) (lf 8559964864919107715080) (lf 16577716423) (lf 16577716423)) (node (lf 13872496543863466164312) (lf 7674701303260138422298) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 48930482233353) (lf 119852807749643) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015844126878) (lf 123151745286198) (lf 105015844126878) (lf 105015844126878)) (node (lf 14832803997) (lf 7969876220142187741192) (lf 14832803997) (lf 14832803997)) (node (lf 3293463) (lf 855780690384781348) (lf 3293463) (lf 3293463))) (node (node (lf 10805829783) (lf 85766202163224) (lf 10805829783) (lf 10805829783)) (node (lf 15638077639) (lf 1026922977138868282) (lf 15638077639) (lf 15638077639)) (node (lf 130307766132933) (lf 855785093665898508) (lf 130307766132933) (lf 130307766132933)) (node (lf 3211591) (lf 1044936280431722544) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548875) (lf 3490133) (lf 8781623053369664536624) (lf 548875)) (node (lf 87046201075363972919787536) (lf 125351036895256) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1044953874766004360) (lf 1035947767908483136) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 131407277777063) (lf 8560289126291302236172) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 95117487743109) (lf 3539325) (lf 95117487743109) (lf 95117487743109)) (node (lf 59926403964965) (lf 8043618171436002656284) (lf 59926403964965) (lf 59926403964965)) (node (lf 12396716465226540220432) (lf 1035953266137808996) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16040911023) (lf 8781397859094644441110) (lf 16040911023) (lf 16040911023))) (node (node (lf 10134659219) (lf 94565516541963) (lf 10134659219) (lf 10134659219)) (node (lf 1507506) (lf 1026915279751872556) (lf 1507506) (lf 1507506)) (node (lf 1843417) (lf 101164196855816) (lf 1843417) (lf 1843417)) (node (lf 2105565) (lf 7010510433512864399392) (lf 2105565) (lf 2105565))) (node (node (lf 8043618171440365453450) (lf 112157702848519) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14161633475) (lf 1035947767908483126) (lf 14161633475) (lf 14161633475)) (node (lf 53332690018385) (lf 7674512144379207122956) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277089) (lf 1044953867785797668) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1335443) (lf 3342687) (lf 1071975470918910040) (lf 1335443)) (node (lf 12013887651) (lf 126450682822680) (lf 12013887651) (lf 12013887651)) (node (lf 42336231399437) (lf 8486457149184428113996) (lf 42336231399437) (lf 42336231399437)) (node (lf 7047274597) (lf 828750302298767380) (lf 7047274597) (lf 7047274597))) (node (node (lf 385035) (lf 3624075275) (lf 385035) (lf 385035)) (node (lf 129754184654988) (lf 8265060165114212745244) (lf 129754184654988) (lf 129754184654988)) (node (lf 14295916691) (lf 936853183950094398) (lf 14295916691) (lf 14295916691)) (node (lf 958515) (lf 7969930271034297679894) (lf 958515) (lf 958515))) (node (node (lf 83418980732527781374738436) (lf 123151745204235) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11584834534455803985946) (lf 9150539918246993887276) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 122610245066955) (lf 8191102041038283653128) (lf 122610245066955) (lf 122610245066955)) (node (lf 3350935) (lf 972878685319921696) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663781805736230924) (lf 1117012562409111563) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 125908377182403) (lf 1008908577555349562) (lf 125908377182403) (lf 125908377182403)) (node (lf 123709622460577) (lf 8191048000041778364428) (lf 123709622460577) (lf 123709622460577)) (node (lf 3457325) (lf 909828290939273254) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221568645) (lf 3424615) (lf 8560289163674697580624) (lf 13221568645)) (node (lf 1035923583015338118) (lf 1035951066443415576) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854109071898132676) (lf 9150621000632472748108) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040878283) (lf 7453340371076686266388) (lf 16040878283) (lf 16040878283))) (node (node (lf 1695879) (lf 9060614168) (lf 1695879) (lf 1695879)) (node (lf 11745452199) (lf 8486511165991677591580) (lf 11745452199) (lf 11745452199)) (node (lf 121510330671253) (lf 7969660047360073564168) (lf 121510330671253) (lf 121510330671253)) (node (lf 958565) (lf 7010528444612839030810) (lf 958565) (lf 958565))) (node (node (lf 10256632915856673923078) (lf 981886979388424203) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 4094009373) (lf 102258876825654) (lf 4094009373) (lf 4094009373)) (node (lf 6510321693) (lf 891813890416492552) (lf 6510321693) (lf 6510321693)) (node (lf 3162383) (lf 8781695102167609573408) (lf 3162383) (lf 3162383))) (node (node (lf 1302559) (lf 1117018059967332363) (lf 1302559) (lf 1302559)) (node (lf 12027736546106338197510) (lf 954865383100809274) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1892579) (lf 7010528436916257636364) (lf 1892579) (lf 1892579)) (node (lf 3375425) (lf 8781623047872106397734) (lf 3375425) (lf 3375425)))) (node (node (node (lf 79174032212100) (lf 3252619) (lf 79174032212100) (lf 79174032212100)) (node (lf 90067113590792198824411146) (lf 8486276978811053899804) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449862223) (lf 1117009263874408532) (lf 7449862223) (lf 7449862223)) (node (lf 13429734148748914294828) (lf 7231844335302459260950) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 9731940489) (lf 1116978477548142603) (lf 9731940489) (lf 9731940489)) (node (lf 97318457409680) (lf 1035922479140749356) (lf 97318457409680) (lf 97318457409680)) (node (lf 999917878626533526) (lf 6493947543058389352456) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 141303956300009) (lf 7969876230037792391194) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1269787) (lf 125353386082368) (lf 1269787) (lf 1269787)) (node (lf 1441187619047702576) (lf 136347495432246) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6510338139) (lf 8560226073697495678984) (lf 6510338139) (lf 6510338139)) (node (lf 3522841) (lf 936845484885409828) (lf 3522841) (lf 3522841))) (node (node (lf 12819095707) (lf 85769423388696) (lf 12819095707) (lf 12819095707)) (node (lf 15637995657) (lf 1116994970223247418) (lf 15637995657) (lf 15637995657)) (node (lf 129757741859012) (lf 7231979437793722482700) (lf 129757741859012) (lf 129757741859012)) (node (lf 3342663) (lf 7674701315354766327856) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277145) (lf 891817192172601406) (lf 77978150488493595035746308)) (node (lf 1008894837821505680) (lf 918836583665713176) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12175256455500754599946) (lf 1035951066443415616) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 127008828350631) (lf 6124994653782087483412) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 95118293049477) (lf 3441023) (lf 95118293049477) (lf 95118293049477)) (node (lf 90673421238059478307651620) (lf 837755300114546716) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027448525) (lf 909808496441638932) (lf 14027448525) (lf 14027448525)) (node (lf 62129856913489) (lf 7674638250666331865110) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10403111059) (lf 102258474139659) (lf 10403111059) (lf 10403111059)) (node (lf 34638307581975) (lf 7822338316140471222316) (lf 34638307581975) (lf 34638307581975)) (node (lf 136904298930389) (lf 936823494652755976) (lf 136904298930389) (lf 136904298930389)) (node (lf 210014640652382) (lf 7969759139746015428640) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 18143888236557) (lf 981901273039798283) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042021443) (lf 1035951066443415606) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332555800609) (lf 8781316788803793485836) (lf 53332555800609) (lf 53332555800609)) (node (lf 3309863) (lf 7453250308979743342630) (lf 3309863) (lf 3309863)))) (node (node (node (lf 872488965) (lf 3473761) (lf 7969885257028256448574) (lf 872488965)) (node (lf 6778363941) (lf 1035940071326973976) (lf 6778363941) (lf 6778363941)) (node (lf 59928551661581) (lf 8412697194487219961932) (lf 59928551661581) (lf 59928551661581)) (node (lf 66528037642341) (lf 8560009907512451268628) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 647215) (lf 4295163911) (lf 647215) (lf 647215)) (node (lf 4228259887) (lf 8043735265026314502172) (lf 4228259887) (lf 4228259887)) (node (lf 14698569923) (lf 6272523563778688778248) (lf 14698569923) (lf 14698569923)) (node (lf 811091) (lf 8560289131788860375062) (lf 811091) (lf 811091))) (node (node (lf 117108525670547) (lf 7516635143) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015911211163) (lf 981879284283686956) (lf 105015911211163) (lf 105015911211163)) (node (lf 999920078253867210) (lf 7231889363602151653384) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3547567) (lf 7969849211738563002400) (lf 3547567) (lf 3547567))) (node (node (lf 86322065875085) (lf 1035951068658057312) (lf 86322065875085) (lf 86322065875085)) (node (lf 15369674949) (lf 1116994970222854202) (lf 15369674949) (lf 15369674949)) (node (lf 8302034753247350751392) (lf 7010483400919983849484) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3408183) (lf 1044936279760633894) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (node (lf 3288653833) (lf 125351842578456) (lf 3288653833) (lf 3288653833)) (node (lf 8707854107422429315212) (lf 8486484175180238897236) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130857723248842) (lf 7969876226739257507860) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 7600842271574581133446) (lf 136348770959384) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040452263) (lf 1026906484464451612) (lf 16040452263) (lf 16040452263)) (node (lf 990909030104334484) (lf 675614713312362504) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8121147447) (lf 7969759136447480545306) (lf 8121147447) (lf 8121147447))) (node (node (lf 13745439023113) (lf 1026922978950807610) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356211759) (lf 1008908577555300406) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101305051) (lf 7231979435594699227144) (lf 15101305051) (lf 15101305051)) (node (lf 3293455) (lf 891803990382395428) (lf 3293455) (lf 3293455))) (node (node (lf 6375612447) (lf 126453166243942) (lf 6375612447) (lf 6375612447)) (node (lf 15503843527) (lf 8486484160886587736122) (lf 15503843527) (lf 15503843527)) (node (lf 1859747) (lf 8191120057635816423436) (lf 1859747) (lf 1859747)) (node (lf 3506497) (lf 7231979454286396899370) (lf 3506497) (lf 3506497)))) (node (node (node (lf 352267) (lf 3449251) (lf 352267) (lf 352267)) (node (lf 11745468587) (lf 85766202376220) (lf 11745468587) (lf 11745468587)) (node (lf 16040730831) (lf 9150593986731289870426) (lf 16040730831) (lf 16040730831)) (node (lf 15906676941) (lf 8560009908611962896406) (lf 15906676941) (lf 15906676941))) (node (node (lf 10805715081) (lf 837764092583575563) (lf 10805715081) (lf 10805715081)) (node (lf 11879694480) (lf 7527109346167288709164) (lf 11879694480) (lf 11879694480)) (node (lf 1108007568218308758) (lf 720650709586149384) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 141303956185305) (lf 8191291202118238208026) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 85232590957989897410068490) (lf 126450682822667) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1441187618913386528) (lf 1026932871938015286) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 12913153249393756454942) (lf 8560289124092278980616) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277083) (lf 118759604551716) (lf 3277083) (lf 3277083))) (node (node (lf 14966841503) (lf 94562295316504) (lf 14966841503) (lf 14966841503)) (node (lf 15638143173) (lf 1026932871938015296) (lf 15638143173) (lf 15638143173)) (node (lf 61029942616103) (lf 8191210129628363997196) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375437) (lf 7305793455477668479024) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 1071961177267748926) (lf 1335429)) (node (lf 123156108116112) (lf 1026922976333217816) (lf 123156108116112) (lf 123156108116112)) (node (lf 13758980291) (lf 125351842578496) (lf 13758980291) (lf 13758980291)) (node (lf 9076870068535266394278) (lf 7674521155976508391444) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 6346382602072256233604) (lf 9060139019) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390292621) (lf 981870486714056732) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101206673) (lf 936833392740794394) (lf 15101206673) (lf 15101206673)) (node (lf 62129722695729) (lf 891813891356016662) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14161240211) (lf 112155286749191) (lf 14161240211) (lf 14161240211)) (node (lf 11437512780695877238806) (lf 8486421102795223040044) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909840411) (lf 1071931485487136776) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249018081) (lf 7305703374689027883040) (lf 17249018081) (lf 17249018081))) (node (node (lf 18143888187405) (lf 116555749425163) (lf 18143888187405) (lf 18143888187405)) (node (lf 11953940561512599404548) (lf 125351842578486) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 12986944728738600517664) (lf 6125012663782550487052) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3522857) (lf 7305703377987562766374) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1409392645) (lf 3375461) (lf 8560226103384309628990) (lf 1409392645)) (node (lf 6912598055) (lf 1035944469373550616) (lf 6912598055) (lf 6912598055)) (node (lf 114912724082885) (lf 8412724216084984234060) (lf 114912724082885) (lf 114912724082885)) (node (lf 136904835916005) (lf 7010510426915794632724) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1302673) (lf 116557292929048) (lf 1302673) (lf 1302673)) (node (lf 7449468971) (lf 954848890426392604) (lf 7449468971) (lf 7449468971)) (node (lf 51132995510293) (lf 5903624711100845686792) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023651) (lf 8191075029336124031002) (lf 2023651) (lf 2023651))) (node (node (lf 14295474325) (lf 136347495350283) (lf 14295474325) (lf 14295474325)) (node (lf 104466155389082) (lf 1008900882047959084) (lf 104466155389082) (lf 104466155389082)) (node (lf 999919527894007962) (lf 7231916385199915925512) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227913) (lf 7969876233336327274528) (lf 3227913) (lf 3227913))) (node (node (lf 121506840682645) (lf 1117015861950873696) (lf 121506840682645) (lf 121506840682645)) (node (lf 117111747289221) (lf 8412634134196832010298) (lf 117111747289221) (lf 117111747289221)) (node (lf 1859683) (lf 8781370831999322030092) (lf 1859683) (lf 1859683)) (node (lf 3359035) (lf 8191210143922015158310) (lf 3359035) (lf 3359035)))) (node (node (node (lf 581639) (lf 3408241) (lf 581639) (lf 581639)) (node (lf 7046832165) (lf 774704901438930972) (lf 7046832165) (lf 7046832165)) (node (lf 5436465223) (lf 8486511196778003169364) (lf 5436465223) (lf 5436465223)) (node (lf 130857051963562) (lf 8560262109091584475156) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 3288473613) (lf 837755301926486044) (lf 3288473613) (lf 3288473613)) (node (lf 7583703087) (lf 1116978477548830748) (lf 7583703087) (lf 7583703087)) (node (lf 14967054535) (lf 7010438362724686807048) (lf 14967054535) (lf 14967054535)) (node (lf 16712130791) (lf 7674638252865355120666) (lf 16712130791) (lf 16712130791))) (node (node (lf 48929945346057) (lf 1116994971498381370) (lf 48929945346057) (lf 48929945346057)) (node (lf 96111964126363120197550110) (lf 1116994970222805046) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101305045) (lf 8191210127429340741640) (lf 15101305045) (lf 15101305045)) (node (lf 3162391) (lf 1044926379994693668) (lf 3162391) (lf 3162391))) (node (node (lf 4228112407) (lf 136348770959472) (lf 4228112407) (lf 4228112407)) (node (lf 14564253893) (lf 8486511182484352008250) (lf 14564253893) (lf 14564253893)) (node (lf 107598678076773038304280644) (lf 7453277316283856453644) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195205) (lf 8191210146121038413866) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1400971) (lf 3187075) (lf 1400971) (lf 1400971)) (node (lf 11745452195) (lf 1008892084880850972) (lf 11745452195) (lf 11745452195)) (node (lf 14966972615) (lf 1035947768579670106) (lf 14966972615) (lf 14966972615)) (node (lf 7584211047) (lf 936831191234150422) (lf 7584211047) (lf 7584211047))) (node (node (lf 14027071633) (lf 981879282806915079) (lf 14027071633) (lf 14027071633)) (node (lf 3691405347) (lf 8412553061706957799468) (lf 3691405347) (lf 3691405347)) (node (lf 66526426865689) (lf 7010483398720960593928) (lf 66526426865689) (lf 66526426865689)) (node (lf 1153058410315186392) (lf 747685501624156192) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 120407060603027) (lf 136347495432203) (lf 120407060603027) (lf 120407060603027)) (node (lf 5033746499) (lf 981901273039798326) (lf 5033746499) (lf 5033746499)) (node (lf 15101321375) (lf 666609713080860684) (lf 15101321375) (lf 15101321375)) (node (lf 3391773) (lf 936853181466918948) (lf 3391773) (lf 3391773))) (node (node (lf 35736342732825) (lf 1035922479140667416) (lf 35736342732825) (lf 35736342732825)) (node (lf 14564335753) (lf 981901273039798336) (lf 14564335753) (lf 14564335753)) (node (lf 108203214782563847118798886) (lf 7453376395475658784780) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178833) (lf 7969885249331675054128) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 548869) (lf 3375445) (lf 8560226095687728234544) (lf 548869)) (node (lf 53330676293649) (lf 112155286749208) (lf 53330676293649) (lf 53330676293649)) (node (lf 1044949476048404616) (lf 1117009263874179136) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 128108608643239) (lf 8191291194421656813580) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 81000833945388945089052676) (lf 3441021) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131685) (lf 837755296893321244) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843418129) (lf 9150612004428334268512) (lf 62127843418129) (lf 62127843418129)) (node (lf 7449927727) (lf 7231871356900223533078) (lf 7449927727) (lf 7449927727))) (node (node (lf 1812111379) (lf 1026915282369413164) (lf 1812111379) (lf 1812111379)) (node (lf 12550824099) (lf 954857684640202796) (lf 12550824099) (lf 12550824099)) (node (lf 15101272277) (lf 747672307484622856) (lf 15101272277) (lf 15101272277)) (node (lf 761917) (lf 1044923081459793952) (lf 761917) (lf 761917))) (node (node (lf 6862900449933387776138) (lf 1026932871938015239) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13624729795) (lf 1117009263874179126) (lf 13624729795) (lf 13624729795)) (node (lf 53332690051161) (lf 7231790286609372577804) (lf 53332690051161) (lf 53332690051161)) (node (lf 3178785) (lf 999913472794427428) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1204363) (lf 3244383) (lf 1071965575314260038) (lf 1204363)) (node (lf 11476983971) (lf 119852807749656) (lf 11476983971) (lf 11476983971)) (node (lf 1679437) (lf 8043735291414593568844) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 7453178241490100633620) (lf 1908841) (lf 1908841))) (node (node (lf 647185) (lf 94567060045848) (lf 647185) (lf 647185)) (node (lf 129754184655018) (lf 1116978477548437532) (lf 129754184655018) (lf 129754184655018)) (node (lf 1745107) (lf 1044931878425788464) (lf 1745107) (lf 1745107)) (node (lf 13577312604388730732592) (lf 8191210135125922136086) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 46731190542357) (lf 119852807667723) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638576050203) (lf 8412670155297269645356) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765570287405265141786) (lf 7305658325498614562824) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3252619) (lf 855785095008075808) (lf 3252619) (lf 3252619))) (node (node (lf 85837127663781805736280084) (lf 1035947767908483083) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15369543875) (lf 918836583665762362) (lf 15369543875) (lf 15369543875)) (node (lf 141302345490641) (lf 7453178237092054122508) (lf 141302345490641) (lf 141302345490641)) (node (lf 3375405) (lf 855785095410728998) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4630814725) (lf 3539301) (lf 7969930297422576746566) (lf 4630814725)) (node (lf 1035923583015338118) (lf 119854284357656) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510062301325) (lf 1026932872743518284) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040960227) (lf 8560081965106489327636) (lf 16040960227) (lf 16040960227))) (node (node (lf 1695883) (lf 125351036649483) (lf 1695883) (lf 1695883)) (node (lf 11879702695) (lf 981870488190664732) (lf 11879702695) (lf 11879702695)) (node (lf 102762974726248130400518164) (lf 7010429355525432049672) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1728691) (lf 7453232287984164061210) (lf 1728691) (lf 1728691))) (node (node (lf 30238650343447) (lf 918836583665713163) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094124061) (lf 1035922479812231212) (lf 4094124061) (lf 4094124061)) (node (lf 6241869853) (lf 8560081958509419560968) (lf 6241869853) (lf 6241869853)) (node (lf 3244301) (lf 8560262115688654241824) (lf 3244301) (lf 3244301))) (node (node (lf 990879889489084556) (lf 125351842578439) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1468216364241534982) (lf 8265096210403906191418) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 1876195) (lf 7453232280287582666764) (lf 1876195) (lf 1876195)) (node (lf 3522875) (lf 8560226090190170095654) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1122313) (lf 3539313) (lf 1122313) (lf 1122313)) (node (lf 1333122667527847944) (lf 8043555121041219354652) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 7449731147) (lf 9150611997831264501844) (lf 7449731147) (lf 7449731147)) (node (lf 7315693645) (lf 6493974572352735019030) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288604689) (lf 1008892084880637963) (lf 3288604689) (lf 3288604689)) (node (lf 4362477585) (lf 981879282806997036) (lf 4362477585) (lf 4362477585)) (node (lf 14966907031) (lf 8781325793804024987656) (lf 14966907031) (lf 14966907031)) (node (lf 1693419988264583272) (lf 8191210137324945391642) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10330573015638421454868) (lf 119856096297024) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12819218590) (lf 125351036977206) (lf 12819218590) (lf 12819218590)) (node (lf 14832738461) (lf 7969885227341442498568) (lf 14832738461) (lf 14832738461)) (node (lf 3326231) (lf 882802288551657508) (lf 3326231) (lf 3326231))) (node (node (lf 12819112095) (lf 1008892084880637976) (lf 12819112095) (lf 12819112095)) (node (lf 14027382921) (lf 9150611983537613340730) (lf 14027382921) (lf 14027382921)) (node (lf 1062977070778040516) (lf 882806691430170636) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3227975) (lf 1071957878195994672) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 286739) (lf 3178841) (lf 8560289146082511536176) (lf 286739)) (node (lf 123705863954589) (lf 126450682740760) (lf 123705863954589) (lf 123705863954589)) (node (lf 1663051) (lf 119854284357696) (lf 1663051) (lf 1663051)) (node (lf 135805324288199) (lf 8781650055176219508748) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 95118293082253) (lf 3359103) (lf 95118293082253) (lf 95118293082253)) (node (lf 33538393350181) (lf 8264979100320919928860) (lf 33538393350181) (lf 33538393350181)) (node (lf 101553901350691461298487312) (lf 9150621013826612281444) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 131407076245678) (lf 7010555464011580047382) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10403094675) (lf 94567329038380) (lf 10403094675) (lf 10403094675)) (node (lf 12349489300) (lf 1035922479140831276) (lf 12349489300) (lf 12349489300)) (node (lf 16711950553) (lf 855758700152127496) (lf 16711950553) (lf 16711950553)) (node (lf 1941725) (lf 7674593220167616217120) (lf 1941725) (lf 1941725))) (node (node (lf 8043618172539877081226) (lf 112157702848523) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15235375299) (lf 119854284357686) (lf 15235375299) (lf 15235375299)) (node (lf 53332690018337) (lf 7969660049559096819724) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326241) (lf 1044957166320730148) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1597587) (lf 3375457) (lf 7674728344649111994430) (lf 1597587)) (node (lf 15235113123) (lf 7516717080) (lf 15235113123) (lf 15235113123)) (node (lf 51132727140421) (lf 954875278705459276) (lf 51132727140421) (lf 51132727140421)) (node (lf 66528037642343) (lf 7010483405318030360596) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 647179) (lf 102263641554968) (lf 647179) (lf 647179)) (node (lf 1433647) (lf 8412634117704157593628) (lf 1433647) (lf 1433647)) (node (lf 1794259) (lf 5460866824533992112136) (lf 1794259) (lf 1794259)) (node (lf 974947) (lf 8191291199919214952470) (lf 974947) (lf 974947))) (node (node (lf 10182981044251920580612) (lf 126450682740743) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11584825526706189451290) (lf 8265123224305089069100) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 122610245066907) (lf 8560036922513145774088) (lf 122610245066907) (lf 122610245066907)) (node (lf 3449251) (lf 1044936279357980704) (lf 3449251) (lf 3449251))) (node (node (lf 88521223397525) (lf 1117012563684425818) (lf 88521223397525) (lf 88521223397525)) (node (lf 14295867589) (lf 1026922976333267002) (lf 14295867589) (lf 14295867589)) (node (lf 141302345441441) (lf 8559982881516640485388) (lf 141302345441441) (lf 141302345441441)) (node (lf 3506477) (lf 936849888703545382) (lf 3506477) (lf 3506477)))) (node (node (node (lf 10000375941) (lf 3457383) (lf 8781650092559614853200) (lf 10000375941)) (node (lf 3288653861) (lf 123152819290136) (lf 3288653861) (lf 3288653861)) (node (lf 8117504253868195217548) (lf 1117004865827897420) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040878251) (lf 7674701299961603538964) (lf 16040878251) (lf 16040878251))) (node (node (lf 1433759) (lf 7516389387) (lf 1433759) (lf 1433759)) (node (lf 12819226795) (lf 1008892085954936860) (lf 12819226795) (lf 12819226795)) (node (lf 990910679573217476) (lf 8559955857719852957704) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 958549) (lf 7231889373497756303386) (lf 958549) (lf 958549))) (node (node (lf 10256632915856606773254) (lf 981886982677020730) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564735) (lf 918836583665713206) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 936849886690279432) (lf 6241820749) (lf 6241820749)) (node (lf 3211535) (lf 792724797103849508) (lf 3211535) (lf 3211535))) (node (node (lf 2214846491) (lf 1117018061242564708) (lf 2214846491) (lf 2214846491)) (node (lf 13893165251) (lf 9150539925943575281722) (lf 13893165251) (lf 13893165251)) (node (lf 15504007363) (lf 7231889365801174908940) (lf 15504007363) (lf 15504007363)) (node (lf 3408193) (lf 8560289140584953397286) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1138699) (lf 3375481) (lf 1138699) (lf 1138699)) (node (lf 10994466657705893576714) (lf 774704905331245084) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14027448523) (lf 8412724223781565628506) (lf 14027448523) (lf 14027448523)) (node (lf 1941733) (lf 7674566193072293806102) (lf 1941733) (lf 1941733))) (node (node (lf 10805715085) (lf 1116978478823964700) (lf 10805715085) (lf 10805715085)) (node (lf 11879694508) (lf 94565516623916) (lf 11879694508) (lf 11879694508)) (node (lf 1108007568621060246) (lf 7010456377123196321800) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 141303956299961) (lf 7674755346455666966554) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 50031738724379) (lf 125351036977163) (lf 50031738724379) (lf 50031738724379)) (node (lf 1441187619047702560) (lf 954875276826345526) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 6510338127) (lf 8191327221019652587528) (lf 6510338127) (lf 6510338127)) (node (lf 3162395) (lf 972874282441244708) (lf 3162395) (lf 3162395))) (node (node (lf 14966579355) (lf 1116978477548142616) (lf 14966579355) (lf 14966579355)) (node (lf 14564335813) (lf 954875276826345536) (lf 14564335813) (lf 14564335813)) (node (lf 129757943210180) (lf 7453340366678639755276) (lf 129757943210180) (lf 129757943210180)) (node (lf 3162443) (lf 7969849220534656024624) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1106053) (lf 3342681) (lf 936853188446388286) (lf 1106053)) (node (lf 123156108132508) (lf 954865381221548056) (lf 123156108132508) (lf 123156108132508)) (node (lf 120410416455883) (lf 123152819290176) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407143297191) (lf 6493929535256949604372) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 112710479093893) (lf 3473791) (lf 112710479093893) (lf 112710479093893)) (node (lf 90673421238059478307651596) (lf 9150422815860589019164) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15101206733) (lf 909809595953266710) (lf 15101206733) (lf 15101206733)) (node (lf 62129856913457) (lf 7969786155846221561878) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12013723795) (lf 102263909990454) (lf 12013723795) (lf 12013723795)) (node (lf 11437260579116744491030) (lf 8043699245025388494892) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 16711885013) (lf 972852292208590856) (lf 16711885013) (lf 16711885013)) (node (lf 210014640652350) (lf 8191120068630932701216) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 33537319477275) (lf 1008922873824018516) (lf 33537319477275) (lf 33537319477275)) (node (lf 55531042086981) (lf 123152819290166) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332555735073) (lf 6493929530858903093260) (lf 53332555735073) (lf 53332555735073)) (node (lf 3408169) (lf 8191120071929467584550) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1409359877) (lf 3490145) (lf 8560181067388035842110) (lf 1409359877)) (node (lf 6778298373) (lf 1117004865827602456) (lf 6778298373) (lf 6778298373)) (node (lf 100344827939109294114947140) (lf 8486484170782192386124) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584161893) (lf 855765297221894164) (lf 7584161893) (lf 7584161893))) (node (node (lf 81605370723245044590002182) (lf 4295163915) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 8265096193911231774748) (lf 7449485359) (lf 7449485359)) (node (lf 14698569875) (lf 6493884492663606050824) (lf 14698569875) (lf 14698569875)) (node (lf 811059) (lf 6272613645666841002010) (lf 811059) (lf 811059))) (node (node (lf 14295408787) (lf 9060614198) (lf 14295408787) (lf 14295408787)) (node (lf 102816351084699) (lf 9150566939844758159404) (lf 102816351084699) (lf 102816351084699)) (node (lf 999920078253867162) (lf 7305676339897124077576) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3383707) (lf 8191210140623480274976) (lf 3383707) (lf 3383707))) (node (node (lf 121506572230805) (lf 1035951066443415563) (lf 121506572230805) (lf 121506572230805)) (node (lf 14295801989) (lf 7822338323837052616762) (lf 14295801989) (lf 14295801989)) (node (lf 9445746397716005191840) (lf 7453205258689818394636) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3424567) (lf 1071957877524906022) (lf 3424567) (lf 3424567)))) (node (node (node (lf 73735) (lf 3309935) (lf 73735) (lf 73735)) (node (lf 7046832167) (lf 1117018059967332376) (lf 7046832167) (lf 7046832167)) (node (lf 8707854109071898083468) (lf 981901274516242516) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130857723248810) (lf 7674755343157132083220) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1187857) (lf 774704900767711243) (lf 1187857) (lf 1187857)) (node (lf 16040583343) (lf 9150611967044938924060) (lf 16040583343) (lf 16040583343)) (node (lf 990910679573102740) (lf 6124994647185017716744) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 974951) (lf 8191120065332397817882) (lf 974951) (lf 974951))) (node (node (lf 48929945346069) (lf 1035930175722176523) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362592311) (lf 1026922976333217846) (lf 4362592311) (lf 4362592311)) (node (lf 14832853205) (lf 7305766411889671651336) (lf 14832853205) (lf 14832853205)) (node (lf 3326223) (lf 936839987327189028) (lf 3326223) (lf 3326223))) (node (node (lf 2080595991) (lf 1117019159478976523) (lf 2080595991) (lf 2080595991)) (node (lf 1892551) (lf 981886980865081402) (lf 1892551) (lf 1892551)) (node (lf 1876069) (lf 8560054939110678544396) (lf 1876069) (lf 1876069)) (node (lf 3522881) (lf 7305766430581369323562) (lf 3522881) (lf 3522881)))) (node (node (node (lf 614411) (lf 3473785) (lf 614411) (lf 614411)) (node (lf 102815948431523) (lf 918820090991263772) (lf 102815948431523) (lf 102815948431523)) (node (lf 13893198023) (lf 8486529214475047567450) (lf 13893198023) (lf 13893198023)) (node (lf 15906676909) (lf 747680004066017302) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879456905) (lf 94562295316491) (lf 11879456905) (lf 11879456905)) (node (lf 11879678096) (lf 7822257251347178405932) (lf 11879678096) (lf 11879678096)) (node (lf 1777753) (lf 6125039683181291503624) (lf 1777753) (lf 1777753)) (node (lf 141303956185273) (lf 8560226083593100328986) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 102815008792731) (lf 9060614208) (lf 102815008792731) (lf 102815008792731)) (node (lf 1597507) (lf 1035940071326974006) (lf 1597507) (lf 1597507)) (node (lf 15101321435) (lf 5534689831825006821388) (lf 15101321435) (lf 15101321435)) (node (lf 3293467) (lf 127555697704996) (lf 3293467) (lf 3293467))) (node (node (lf 1318945) (lf 954857684640038936) (lf 1318945) (lf 1318945)) (node (lf 14564237449) (lf 1035940071326974016) (lf 14564237449) (lf 14564237449)) (node (lf 57731273252903) (lf 8560145011103226118156) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391821) (lf 8560172052492199690288) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1597573) (lf 3473755) (lf 909834889216999492) (lf 1597573)) (node (lf 2617548835) (lf 1035930175722176536) (lf 2617548835) (lf 2617548835)) (node (lf 14698520779) (lf 1117018059967332416) (lf 14698520779) (lf 14698520779)) (node (lf 8781695141208057757862) (lf 7969669061156398088212) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 7526974222789667537028) (lf 123154362793995) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130304007577771) (lf 1008892084880932892) (lf 130304007577771) (lf 130304007577771)) (node (lf 1008921229322190992) (lf 792721503199559712) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 62129454063665) (lf 936849887629803542) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7748434236364146507923) (lf 112155286749195) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503480342) (lf 918828889500385324) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12765570287955625001034) (lf 6494001586253917896712) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 17249009888) (lf 7674638256163890004000) (lf 17249009888) (lf 17249009888))) (node (node (lf 33537319477269) (lf 1117009263874179083) (lf 33537319477269) (lf 33537319477269)) (node (lf 11953940565910645915652) (lf 1117018059967332406) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 12986944727638820388896) (lf 6272586616372495335436) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3195179) (lf 7674638259462424887334) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483134469) (lf 3391845) (lf 8191327250706466537534) (lf 2483134469)) (node (lf 6912663591) (lf 116555749425176) (lf 6912663591) (lf 6912663591)) (node (lf 114912724082829) (lf 8486511192379956658252) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638257893) (lf 7674593213570546450452) (lf 15638257893) (lf 15638257893))) (node (node (lf 1433745) (lf 116553869885451) (lf 1433745) (lf 1433745)) (node (lf 4228243495) (lf 9150539909450900865052) (lf 4228243495) (lf 4228243495)) (node (lf 102762974726248130400632900) (lf 666607514057605128) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023635) (lf 6272640667264605274138) (lf 2023635) (lf 2023635))) (node (node (lf 14295408773) (lf 136348770959414) (lf 14295408773) (lf 14295408773)) (node (lf 102816283967642) (lf 9150593961442522431532) (lf 102816283967642) (lf 102816283967642)) (node (lf 1810525) (lf 7305703361494888349704) (lf 1810525) (lf 1810525)) (node (lf 3260681) (lf 7969930276531855818784) (lf 3260681) (lf 3260681))) (node (node (lf 121506840682637) (lf 1117015860944044043) (lf 121506840682637) (lf 121506840682637)) (node (lf 125907840311429) (lf 8486421110491804434490) (lf 125907840311429) (lf 125907840311429)) (node (lf 6913040483) (lf 792710503452672012) (lf 6913040483) (lf 6913040483)) (node (lf 3391803) (lf 8560145025396877279270) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122439) (lf 3441009) (lf 1122439) (lf 1122439)) (node (lf 7046733833) (lf 6862963500321660567580) (lf 7046733833) (lf 7046733833)) (node (lf 6376005711) (lf 1008922872280514644) (lf 6376005711) (lf 6376005711)) (node (lf 1941613) (lf 7010456384819777716246) (lf 1941613) (lf 1941613))) (node (node (lf 5435957261) (lf 85766202163211) (lf 5435957261) (lf 5435957261)) (node (lf 62126769446959) (lf 837764092583657516) (lf 62126769446959) (lf 62126769446959)) (node (lf 14967054487) (lf 7305586267904576503816) (lf 14967054487) (lf 14967054487)) (node (lf 2040055) (lf 8191147086930162090010) (lf 2040055) (lf 2040055))) (node (node (lf 18143619751945) (lf 112155286831115) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015844126878) (lf 112155286831158) (lf 105015844126878) (lf 105015844126878)) (node (lf 15101305037) (lf 8560145008904202862600) (lf 15101305037) (lf 15101305037)) (node (lf 3211543) (lf 855777391849848868) (lf 3211543) (lf 3211543))) (node (node (lf 6375596055) (lf 774704900767711256) (lf 6375596055) (lf 6375596055)) (node (lf 15637995717) (lf 1008908578629353530) (lf 15637995717) (lf 15637995717)) (node (lf 107598678076773038304280612) (lf 7969786150348663422988) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227973) (lf 7969876238833885413418) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1663115) (lf 3219847) (lf 1663115) (lf 1663115)) (node (lf 12550791339) (lf 1026906483658768412) (lf 12550791339) (lf 12550791339)) (node (lf 16040714439) (lf 9150621008329054142554) (lf 16040714439) (lf 16040714439)) (node (lf 62129856897103) (lf 972859988789985302) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14027202705) (lf 981879282806915083) (lf 14027202705) (lf 14027202705)) (node (lf 3691405331) (lf 8486340038001930223660) (lf 3691405331) (lf 3691405331)) (node (lf 66526963769369) (lf 7231844327605877866504) (lf 66526963769369) (lf 66526963769369)) (node (lf 1153058410315055288) (lf 792721498568949792) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 120409073885339) (lf 136348770959424) (lf 120409073885339) (lf 120409073885339)) (node (lf 13356277955) (lf 1008922871206674486) (lf 13356277955) (lf 13356277955)) (node (lf 14967070927) (lf 6124985642184786214924) (lf 14967070927) (lf 14967070927)) (node (lf 3440925) (lf 972881979022753828) (lf 3440925) (lf 3440925))) (node (node (lf 53328528777241) (lf 94565516541976) (lf 53328528777241) (lf 53328528777241)) (node (lf 15638077577) (lf 1008922871206674496) (lf 15638077577) (lf 15638077577)) (node (lf 108203214755541699262988326) (lf 8191246158425383026700) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3211601) (lf 8560181059691454447664) (lf 3211601) (lf 3211601)))))))
set_option maxRecDepth 524288 in
private def p36197 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ec0c6424d80c609328e6c1650411472e0f2879380c21e4a8e4c5d300651eb643187aca38f03bc10951c580c207940a851c38a22427a878c06103ca43c28e0c679089946fe0f485a5042946f62c191bb895e14ea3d0c67305511dd63d087748f9320ac3e451b996a60d4c5b147f38f961fca3b7c87d0edd46de03880dd052200fc04251b5805e0f0a8d9c07b03de469a8d8c1e501a946be1eb84f08f3f1e7c13851ad97660d645b5475386a62d6a05bc753016d01b6024805f00d946ae02490aca35303fc23880d4a34f03fc23980d4a34b29cc1ab8a86a1e3054400d90f0a3470b2c17a51a18d3212328cfc0750e4d46763f18738a3371dc43f25199a2ae08328cbc37d082946563658362a32703fc3a847f18fca1f9e43f87f08ea301f416280d48e9b02dc3a6875110fa21b439c87e700d6001c1e3519181e2463e03182c701a94636896820ca30f07640399186a3170c5448b518991261c528c3c109062a1c9a8c2c0c105e9460e01a8088a3031ff424647578eae02da8bfc4270915052e02b8159029545f605e917b819e0bc28b2c59122c945e639e8800a2ef447c1e55175875617b28b9c74d016d45c609e84d490d3221443486baa2df015c01d806aa2db16442485105816e4414106516b817a033c17a516986b2250a3b9c7610ee5442600a80b722121c8a3d1c82b0f451f7e43687dea2cf043489947ed8f961fb2890d121016d1d3e3a780b6a2170c9c05b910b02e1423605b908d0915459605b8491211b42343a6516381e20bb28b0c73d0e8d09b6193826ca2bf07b4164836484c7098c3cd8876a2871b2c8a1515d86920b841ba515b86860d4c1b6515991261efe44287bea2af1d843c547a190aa1e828aac05f009643c289fc05f227d454e40287cb0e95454616382f4a29f21cc3e8472d8e5a20128a6c2c70489452e37391498e1221c444288828f37218c3cd50fb816e43ec0355147817a032488b46e98d96128c27e85430dd1451685a859ca2871b4437351419126206e442881aa1cb0ba41b647bda2721ef444890e490e721d443947558eaa02da404c885101144fe07b9116a27b141c26850db86da436c3de513b83da0da2840c62b210144e617d83590655444607791108eb31d6443f873aa26f11d406a51358902160a87cc0bd018643e2899c06103e20542898c26f0f3f02dc884879ea25f168c278479190da1e42896c78b0e7b21b439e512b80b2052a036c0ed00d91c9e02c8726a25322443de474590fe1d12893c88f0e31421636590e1111f1c24842888ea24b41a441e512390fe1e7a890c74d10fa1d0a88fc7ed0e5b02dc3968756a23b1d4405b43c986f202dc1e48751223721b43f3511986fa0f3288bc04b00d9445623780d4a227444c05b476190da1d82889c7530c1e0522393c0b70ea21c9c3b0814ea22301e40dd90f88ebb21f43ae510380b2440a87dd0fb0e71443e42a8774a21b1f8c3c3477190fe1dc23f1c87d0fc5442e3b8910990fe1d3a883c7870411441687d8786831701ec0c551038212440605b87510e4e1d840a54793821a05423b1c76310aa1e4a87fc75d10fa1ce287ec7890f2b21fc3ac472b8e561e520c7c07b022a063a87dc87d0e9943e6027809ca1ef02f405f8368a1eb225c430c6a30e631cc443050f38da21c5c83586e4a1e303d403650ef876a133a837c07b031d0d8e368906e86c30d8c0678360a1db0ebc3ddc563099d1cd639a87baa1d708a411586c8a1d3145c399c6410df91ba6260880d0dd21ccc43c50e78a9a07fc2ce50e58f9a0dba871c16f034d1cde4378737111e43863688718a1bf1f541b750dd840a27ea86dc7370f9943663e690d78e6e223c86850d585d22d0a869c4a70a164332868c6d90e31433e2538565219b04f426850cb8f9a1ece44887b2a193166c863c809110a20c2862c6cb0dd1430e2ac8710901721d44054819903222443bd476b8e661daa860c82110721f1285fc89110311cbe39787b7063542f62b380910422071a85dc6710ab2107c22650b98e2a1a84447889110b542de2cd90b590e621d441950b38bce1c3c26750b18db20d5c18c50af89ce138c08f50ad80be03dc03644f3870e13ca855c0bd0182160a000c007000a000422e83c7029642a63f4860f90aa1d8a302c6050c1e1b22853c3010619429606380cd0065428e36685e321431c244208875110d427e36f86fca13b157c229509b8dba1c0284cc0f5212f017c036482590fa209284ac10d028108762af8456842f087405e8216a12719e4388509181f60bd2847c48b0fc6423643e87fc8b4f0b2c34744f380fe11dc21244ed89e61afc27645a18b4e1684388508b80fe0e0421e846f08494226384836d110622143e750878ace1c42842c8911101420e1138282a1031b2c37385df20ff21c441fc885107d41f614a907b8e121eb44318888a0f319e483bc55f0e21126e04b870d0e16126c108845700a6072a83ac5410a4141ce089811d038941c636586d10c421894313867b20df1b9c836c71720d721bc834c891111d419e08e8188a0cb1b2c36a86e8a0c7418c1a1834b1529418e55283471765418660283491655417e1a5834d16214176552834914dd12b625584ad0065416e33282e50d4d416617d835120af0d0c194424d844e0b3412644378cc6152c21b505585ca199414a5053847e098a372c6cb0dc9) (ReplayFast.packedGroup 6 0x485c6e483351be624cc8e583151b353c560878053036a110404f80bd01de061c1408f149bf72284037807300ee01c403a92930a1237ea7efc6d1251e4312776c6d100e601dc2b6923f0a4537ee7ef90451bf63bb4267804f021e06d429984ad20ce063413b90f8a52701cc03884c90aae158c2b28dfb1dda013c04f810f017a0622948c62724ee266c241807700e20e4c948840d0806012c25384cf21da155c2b284f31c0203b404f5291a4ee14244cd528f90de41a438a869513a54a364d3928b8ada148a944c07300ee12842548525134d49de09084f9250649dc4d35287a1ce232a942c80d10f24312941c07300ee48e4251881d2503202c2605277824213e43689277090620242638393250242ec4c5527fa4fe4312940c48513a549fe09086d1114201bc438886f101241a4260871909420d3c29d833b02220c1c2118032a4fb13e493dc6d1218949e61678364a4ef21c48625275906220cc404887309821ac48625273840a167a938c4850cc610e2937c09b0e1649b613d82aaa4d7172c2e48032a4831534920526989f2130425f81210726499e0e5845703ee120c2cf52398a8648e2932d14f06dd083e108820f01a9498e27b90c4a4c304f418850efa1de1b9a92fc2e5052d49762a291171315496e32f8710a1df18d44e1851321dd496603980770a7e15542ae89a72472266a92bc27b0cad495620f89a6a4a71564928c98b249f490c4e9524d90421492925c27b0671492613d924786020ce2921c07700e2490a922c67113150a6611a8298a487121421c524180e601c41a58203035148fe40e923d90e6431291dc2fb06b20cc291cc4a30a4948de167833522753b9e03c80ef01a93a9e2ac853a8d7717f442486ba9cc3014404f4e5f9cbe075c7534e5f9cc2397c0ef8ee69cc307740ec81e11cc13a9e0ed81d91d4d48d63a287e4a45f48bc69d82c31a9148ce02c88752152053a918c5cd0ca948be15b82b51ac148b62b081caa45700ec1e69229a33a01aa913ce050bf237f2912c049013d15fe2bf84af0a69488e0f58115030d488633c84548b7314bc83345b58b721c342da4789810a1e24104521f82360c040c3521d83d6054290dc1dd062a052290cc4af0aaa15dc29a5217821e078c0d78186a42b037c02084310111476633791d8a427061c0c5811d0a6948460f2821aa41f079c10d51c98baa47223cfc2c905e50e2e1c583890d91004e03a82bb0f3e1d5c00987ed078d442e03a82bb22151e7e03a82bb064e1e7a224c2a30891483607f82f4a417117c3f7520981e20bd2903c5a90435481601a8431240701ac900d161010d47fe0f98150a3fb19c432d51fba1960db2899d13323f3006c84b51078eba441a8fbc019212d47d62e385e6a3e70b2c17851b180c246c28f8c0cf042547be1649090a3db158c38851eb85920bd28f4c2c903ea469a8f3c14102220c328f2c5cd0cb5478e28484a721d947862cc848aa3bf0de41e347898e8a1e228eec54f0e11476e24091cea3b3171c32d51d78b9a18828eac431010d474e2cc8208888f1d7489540158c1e00520e0c0f30382111c04f51d1a25221aa8abc58f0412455c89551818fde46028e7c2d70d1d1dce895877302e5471e180833ea3530c8c1af519786f20f32224c4490141461e33982a6a3071f5c38451738cc220e28b6c2d706c944663fe848aa22f19c4388505f8cea421a82ec0f3088a028282ac7090fae0dba1c2c38507061b22448c2d706cd22360259096911704240a748898376471a443c761029d09b603a826c910b0394245488188be45b243fc077232d21f615f918690eb119488c486d80ca46a20a5c1d10295218e038918280d7015c03545e18d9a17820b8c07302e102260388088811701c4045426f80ea09ba0b9c07302e505d60398174810b01c4042441380ee104a1e3c05d078d0f3602e83cc879701741e5424180b609020a7c059029d053602c814c829301640a4441180ee1042043c071010d10de242843689871b3c26144c78d9e131a262c6cf0989130636784c084e301d4138441580ee1052373c6cb0dcd1bae36586ea897f1b3c25f4859a0be417242bc34920a9178e36685e28bbb1b342ee45df8d9a177a427c061222d213643a884c8f6f21d43db479990ea1e623b4c8750ed1210643a88409073221444047f7910a1fda3d4c8850f511df6442877c8e4b21b4392481390da204a3f7c87d22e51c8643e87208fb321f43f747d78fb21f5a3e3c7d90f8d1ec63ec87b08f3b1f643ce47858fb21e123b6c7d90ed920de41c8836904320e4410480d907220323fdc8390ff51e0e41c87829093218c42747f990c61fe2421c86310851f2e44888488cdb1f2c33648558f962162416c7cb1059205e3e58816900b1f2c40247e18f961f82415c82b10ad20a642a8828902b215440a478d90aa1e32391c87f0e451f7643f87dc8e132234384488391161c22440c8830e1121ae440870890a722243844729910e1c2235dc86b0d7519b6429866c802b1ca400a47258e4a0052391c72300291c86390801486bb0c9c0ec82bb06b94536031914ca1d31b7487450d38aca434a212c07f0849028603c80a0848b018c122424980c60922123c063048d092e031824a850701f4141508380fa420a0a8c06102a1027e03c809e813b01e404e506780f6419a0c4c07b0311061e03d8186831b)) (q (ReplayFast.packedGroup 6 0x1dc038866f0ce2270c4c5843b072e266c937c5191fbd3b4632f87f90cde270c33986cd2536242264dc55b033e275c03980750e3a26dc4ba8ed11212026c4c5866324861fd48948c9b02fe255c92ac34324dd3b460cf89d712ea1c744db807100ea199494a82e5052e1e9c3d890bf0e121b3436789c32512266a64ec55b036a326e039807700ea326c20f86710a7614e476886c30caa0b44240868e9937274c2c2807300ee01c44c58663090a10e43fd92551106327464d846f256303cc24f5255a4aa25d41a1927d12ad4abe2e385eca55b19bc4e146ff8dbe1bfa955c6770e214aa63398710a54f214c952c7310d4d4a8e07980a0a543171c2f4529f8d8a17b294ec80d11054a6e94a8852a523067c4eb928d8e3a1c42933c6731106495694a8908a4a7049c46550b38ada15042ce4fdf8aae12a42684eed883e48620cfc19f10e2450c7ef8639138506960bf91c6833f206c3fb8fdf138601cc03b89d30cc2067c29f9259136e494c946419f93a61fdc0d28077216626dc0cf899b094e13541c98437075e262a0cfcfdf138618d4330881b0fee069436886cb00e601dc2a484f9247220e492186e5134e4a544c58879083e24243388837249e0e4c85d9267090623a42cd859f0ad2067c7768534a49f202441f85dd0d6a12fa859cfdf1386274c33087f7034a01dc03890b3131643bc4cd913d8a9e0e5c21d50b3834a42cc4cd90ef894e44f2859c81b00e601dc91c89a7083e01dc40d8073247248644d34fdf834a43bc438886f0f521efc40d9069249e26dc92c866f2166262c92a9291134e12bc7ef529180e601dc91c85251336128493152558cde496492a8710a4d312a426a52558e0e01cc03a897513a649a4484925512ae49be1a9832ca4ab49bc13d88e923b2151c92a52698e061c1c038807524bd42ce87788710cde206c92789b724b21efc0d292690e0e15142a9854f134e23a44cd84a9216613444ab817f0e2216bc0e25269a1de21cc0d286cb250e1ca44ba83432535493e877887110361fdc0d29289133649a44c592870a92493a934d291072601dc8778871103601cc0d29289133648e44d385490cde13e443c88370ab249a494a890924ce23a41a3929b92ae4a661808310a4cf026c9335295869225d2934d0ef10e2206c0d2928913361524365883924d2242433289d2a4d301dc8778871103601cc0d29289133648e44d385590a9219bc43c883710121efc3be8075253223a404d929524d2255c35c832ea533152494bc07300e237ec0d4529180ee43bc438881b00e60694944899b2472269c2a4866f09f221bc8348809097e12849488fdf13154a562ac809b02fe07227efc5590da2171c20f85351fbe1952948d0ef10e21fdc03b843713a54a26039807725224a2494589a70aae0ed426a52918a7e15042a589a7131612a4931c3bb09a943be368926321de26dc0d286d1218a13e44cd927f876a134e25384d2a1df069493f929121de4a4e1da84d6a5231b4493152878cc6274a941c63b228549fe2ae90ef93364a1c93d4fdf8cf622862b487148af30d5c18d44c3894e13420d2c8a1094243bc0d28fdf1336153c4c58549136e15e44d3812124fe21c440484c30726125c85d48a1834a3f7c4cd855111d215e44d3853f0e0e49fc438886f0f7e41a4859895702fe228429b856921c149fe93d90ef9fbe4a1c4cd4fdf8af2269c25481a50da204f4474855313163f7c86284f721d93f7e4748fdf10e142161dd85ec9fbf06943838071024201cc3be81a312ea07f44654579834a151c2a18fde834b04840398071210a1c140d281ab24fd06963bd80730af2269c03b90bf0a4a48e44cd84a1034a26dc92c877f10e61b4487789d2a10b4a0c842928f91d20d2c4ba528789fa232a941c579134e0484365807300ee01c44358883217e1e0c91c81ab1fbd49fe47490858af2269c090813d1336232c27e92828af312bc2bc81a5136e155409086d1210a4a1c4ab8975069623a40bf813d027214dc4cd88cb0ad213f493f5287868625d293ec30124ef09ec19f50858d96220c3c185550d9601cc038886b035644a447490b312ae22840bf90850ad214da7efc8e9126704f44cd4579895e06944db8555024215e429a89d30cc624ca2bcc6d10ad215e4449871924ee3f7c4ab52778ad21b442bc88930e320d3c38a867b06020cec298833924ee09ec48452778cbe19a44e1923f8b8e1952499c41f13152286499835712e915e62bc857b0e0a155403980710efa1efc0d588e92166255c0bf88a0a16701cc03a832d1fbf0d4c4ba48a1914201bc180833b067e0b3c06a820f217a071c4c5808f0cd624226ddc34f067506966dd899b09f2048493a8121034a36ec4cd84f91dda4a0c4d3807700e2166c2b48fdf10e21df43df87f71012130435c90b30e0a10e44c590f98ab2107c29a50b380e601c403a81ab065e23a44ab90458ab637227efcdbb24fa266a78ac78311053bb694184af134d36ee6dd813d11d237ee0ff88ca9b9305fc29b4dbb834a1b4446584ff0b3e42d486241a5834a13fc4654d9b876a42ca0d2d27713361b446cd86e510e221e441b81a5250e36ea0d2d27713361df4090807300e216440d28dbb827a23a26cdd27713362284037807100ea4a4477689a71fbe15a42c88dfb0aae12a429b853500a6132c1c0810f00663c546e98dbb044e) (q (ReplayFast.packedGroup 6 0x1e403e82aaa5fb01e403e92fb8cee0aaa97cc513099d4bde2ae92a8a5eb01e403d8565027a0722979c55b25a946be37091aea1df157487752f180fe01f48ec51f7817247da1b1c6cb06b20d8a977d23d0e51376e977828b050e376a977cdc105123d928a4c6cb22924bb631d86e6a5d71ca4439927aa5d313ec973c4a309814b9603f807b0aae4b8e254853aa5c3050c18d46038c061b2296fc8530e621a82430c86110a54b7642988430bb94b6e18d92d90dcd223e44787169d731b141884e259d723892966c6d525b53ae69668e2f033636d2397c72f112938967128eb8a5b70c6c86292d98e6a21ea96bc56d0a414b5603f807b2375458601a806b22c2218a969c02701860542968c19d032636a2967c73110a54a069408728a53b4a7425f4e259c4a06746d152cd832606546c252cb80a20282964c22d045e1b22963c383094e18fc1e1472180b6087c39052c581f60bb2961c5f907954b060ae814ca57f03c414e80a0a57b1b5c38b52bb81f64ae60f380d4a56f03ec0f480d4a56b19844c5507f8c6a178c83f86e6a5670d241b7431f80c20c7a6e4c4af1b9143362b08507094e4332956c42b0852361a94dc34905ca422294bc6a3252b1cc443b528986c20c04944836103ce084c19f81af062148a691483c6a527363c0ae8d768cbb19743388424a523140c40b8740a51f09546bf431f80ca13b218bc3170d660c7a943c0350856021a3d2c8550f49499e30b8246a4bb075c0848170a4b30b241b35253906e220a880c07d059e0352876c6710cad1d6625d875900d50cce19983609bf704140848d788eb31d640964c9d823641ba4ebc0592201274e1588221050e09ba17bc34f04d60ce2151c2a301e20282177c2f7017e0bba4e1c5670136072a4dbc67d0c621a8a4d3c23f1f4d266e545834b1751262e2df85de92eb17f44abc7cb107924ce2ce8837113124260af8d5a91d31c742ae87109197157426744398da21ba21d7c4af0a6d0dc60878186833f067c4eb83af12120dc438e8975136d0dc61d783710872274a1b8c9570f0601c41b888e900e606a40fb8821119625d44db92590b76274c24b86631315232e4ab878300e20dc44748073035206ac4998dfb136d10e61d788210ff61e0c4ab837111d201cc03b8071035207dc4658975136e49642dd8483092e10e44c549758f063272465c957075e1e0c038837111d201cc0d5807710421fec49989b711964a2c92189a72186262a499c37111d2067c4eb851524a6266a1d7c9571266266c36783af1212220a1d7c3af12ea274c33086631386262c2e383b10bcd25d60cf89d70c8625d264ec95706e24a5c4744933833e275c2858933193a158c943898a993b4a4c4bacc9d138524ce4ab890911060ebc499495786e223a40cf89d70aa2154c2a685471336262c4db89a70a2a4a6a499c6cd1386171c0cf89d70c8617a2484c371251d0ebe1b888e90cbe19bc33889c313161b342a988830ce60d344844371926625d432f895713861b341d789b70ac2067c4eb871d06e2269c92e9266926725d432f83af136e15844998371134e01cc03b80710ff6208491c899b094e43b4267898b0726151421d52518ac24a324bac3af136e15849484957875e26dc0cf89d7086f1c7432191c2875f0dc44d3819f13ae01cc03b85412516207c3fc88cb075e270c32189d30b8e179c1c983b1086e262a465c65f0ce249421d7cc9d075e266c367807700e60dc44d385412516207c3fc90bf126601c403a886b12ea274c1a183492486255c484898b04f6026c46584fb1ba50ebe03b807306e2269c2a0928b103e1fe44998565027a0eba949c19f13ae19bc1da86431b57133c36185e6993b19844e943af80ee01c426b929307260ebc4e1898b0cce10ea499c19f0a22275a1b8c19f13ae14444e9837113861984366819f13ae156c499871112ea1c744db807300ea4ab464e895706860d4c38487c7065932760bf8daa86e3067c4eb855b12661c444ba871d136e274c1b8807100ea4a5464e89090cca0b9414b87ab0f5e202c3fd85c725664ab432192430bce0ec44c552b3833e275c38e89b7024213dc37a85e70726132c95b899a993b4a540cf89d70ab624cc388871d136e0dc409092b3256a255c64e8549255a145c4cd52b5833e275c4ba871d136e01cc03a8353065a1f0440585c70dbe4ad427b86f50a16179c4cd8393256f152426352b5833e275c3218700a567067c4eb855b12661c444ba871d136e01cc03a86f9255a32744ab8353065a1efc3e7836f040a232a956c54b0a92262c4cd929b895243b264ec17f033e275c2ad89330e221c744db837100e601c403a8c9d04f6367a6d5c19f13ae156c49987110e3a26dc1b8807300e204f44cd88cb0a9213ec64e8daaa52b067c4eb855b12661c444ba871d136e0dc4039807100ea1c1c1a18c9d12ae05fc18081c71b3e0cec944c1e7248b0b3c1b34933a55a19cc4994c9b8952133a499c909252a1b3432f83710ce2262c64d87b112661c2264dc9090cbe274c0388075052e0b944ba49338a9e24ca1b8c19f13ae0dc464d89b70a92266c768c50b1fbd326e1b8855b033e275c38e926f0e22266c2a7924486e3274c2ad807300ea3b443888c9b12ea07240e5817f03ee255c1a18353065a1efc3e782e906e13b4632f8ed1251226dc9219244a5133b4432f819f13ae) (ReplayFast.packedGroup 6 0x7fc515543b847e4fa210cc1e3043150e68ac87169cb738cc72c85911cb548b62b0922c8f13036c3c4515783aa455a885c1d9221504be022812ea86f03949fe49758c5225d29f2c46927c94ce63159338a76b1b5c9da535b81ca4d6a8e6c0e1239948ce0ef9232a1c70d1c87153eb8ce64faa044c03f011150d6163935ca5d3150c974534f83b64d3a99bc559266d4b0e23592c2a3ab037c8ea52bb85924aea945c5412515490e3319242a40b037c902426d857609b2440c0e9110121d602e8874a5f3157497c54278ab6509aa0fc557283d50ce1148248a7e7116c9f9539f83de4e7aa18c1ef27b14f5687793d4a79300f49e4539d8ace4e72a17c2cb21214ad631492b4a85b0b54933542b86ae4342a14c1f5112137262ad8dc8a43b045490e444981e61122899c0f72265218e06c8862a47f19bc91f452f83de14ba9c8c50b27214c5638e9314920f19ac48345b983de16e20e0c04f0381420e1669082a84f05fc29c542582fe3dae29b86c7067d350624082d101a9344e6a08d1304aa3daa6a0c24f04a23502a11c4850b3550860398077094212a429289a2a83f05fc9fc541da0f60a5aa0dc509099d50663d48296a82f18b411a866913155056163824aa82718b411a8669282309944c5883f0f2d04be25d812e8e9b1d34001800d2451503e33085dca81b171ca05c66f0bd1197632e8656a8131ce4035540786020cea9a2c2232689266e4cd8343068e2a6aa02c5430aa2153c55554038aba1342a00c0f705e94ffe99386a28a5f047429753fd8b321242912c0ed24494fee0259094a7f312a429b53f783de0dc2871c54721c54fd62e88032a7e70dec21484108a670474299906e9113079444453f1808e17641ce539f88f24e7a9f7c6710ba6107432a53ed8dc2186a9f5c27b054d4fa633e8717112a1edc42683190d6e17f24bac5bf256a19f44ba53e78862010406f845d06f2477c3f2911b0fba20041cd84fb09154f96039805d03b6447c8ef53e386f2117490a874727c3446c1e353df8cce177299cc6d30b7e4ce437353dd99ae093c66a4d478ac6135225fc543094612fa697c71520d6431268dcd2f1a8e093c68d53db824243ba929d2530b3d4f662988188a7a707449e953d79e1e094478153d580c2019427680cd01923f7c2c153d381ce275a9e8c3750b3e4f3e41b87d4a79b077c89553cb85ca0d241ba53c9833a036c04353c7885a021a9e2c4a709a94f0e06680cb0d1d4f0603280630dc218829dfc6e109e902261488088a77b17142f353bb8df60c829dcc7310fae1a8c382836ca76f1f9c209472d9afe09546c1448f8e5a123a9dac67d0bf54ece33e835725794ec636386c109e94ebe6a282571ae14eb62b4831ea757345c031805f1a564d9c1278d44a753093c6a153a78e6e450a973c54325cd4e963f4911b0c1e4474004912aa70317142f44e3f8d861af427846238dc24e0230fc6230d7a187a71cce3f04a238e2931c4a70ac6498a9d1c6d10e294e8620f8654a73f14c42c1539d8cf2026c22b539b86a643829ccc37d0821440e0eb91028b3b15242ce5397807601ac1ce87dd0e754c8e33493229c5b018402f8e2ca72b15048934145828e05148845393a46a021a9b4c64126d148ae17483749f3b0de49154f5580ca018c02f8d271eaa096c7ce53918dbe4e029c7c06300be34a47ab825b1f3d246648c82e9126d4e3612782511a894df606680c900ca01849be8582a71739fc68b81591e094e2665f815719a94e1e66c815719854e16031806100be34ac9c1ce8b02b23c4270ac06300c2017c9c18cd702c638529c1c06300be05740ab8cc09cef018c030805f1a0e057473b538180ca018425384f0a6d34da4455537f8a220c7c06680c900ca01842c186df26fb12bc278537b9aa2056c66d4e2d9c5a4dec662806100be054c66d537b80c238b402f8cfa9c5b38b40ac815f1c3138b671681551cd14de61208763029d4dde2ac9116a6eb032405d821aa6e71b748eb537186ae43449b7c36d26db1f5c44d536b8ab605fc0e25369847e23229b3c0cb01760bd2794c55b0e213a767ab82591a293536032806100be3a746a681591e514d966908f9904b63d429b1c25504a23d8a9b0c677253e0c329afc2511ad94d7684b801d04894d6e39f87e9078e001c035535981a2030410d535788824d561c084248a5f14bc8375353a1d609129a8c09d210e02829a7c51d02e9222e0eb888aa69b01640ef8754a69712c41c786c8a69302ec05c838100a600ca9a3c53109e54d1615c8240a68707740a7534183ae04240c981530ee54cfe93286eaa45b071c916810f20dd4cf632686c8a677018c123802901a94ce6438883f0bb9206640c81a8a66f107c22a53358e1a1c2c20c8452a6670c1409b8310a66315042b6851ea65f19e404d82a8a65b0e9c1dc8032a36b006c8da532b8cd20d2411a82e105354ace1ab92b2a3cb01fc03e91e4a6530b6435153279082217a992d2fd139d4c3e98785e8a64708d42f146ff8a221bfa990c07f00f6156c29c531f86fa442298ec0c5263700a412253198d8e0c3a98bd2530b394c5628786fea607157c9815313892e16ea988d0690e2d4c0e03f80790ce24c0a987c6c506194c3640684bea617159c22953098cf61c5a983c839260b21c43755303892e114a980c7090f8e44e2483c07f00fa199c8ec8906a5ff)))) (q (q (ReplayFast.packedGroup 6 0x56ae3db88948223044408986c8ab2f565c7cc82591a7148862b39220ab53156c29a55a785f6569611f90b0ab470ba49b8559b8ce6566aad0c11709e1567e1a99448a45b083c06a808f2459567625b8536ab370aac153808f23455666331854f2111565e12b82611a41564633191489ed7171c339827b0cae56440bf855b1ed650a419e5591ab225656339827b2b27026c15555918b8e19cc13d86570cb611ec21283810bd9512ea2593a2804b005c012805f00ca0f0c202558fa0d25202ac6c4f123fe13aaac5c17f0a75123e34c848eab1302fc05e8366ab0f150c2a78b70ab0b315c2a28c2eab0709acac0c23510ad55fe2bb8dc8aafb3fbc6ad82551f7555ee1089288aaf30c841865577a6da1c5aabac7e70ffd55ce36e871d0a321cca989c71d0a324c4aab8c8930e2d55beab785430a8a30c2ab7cc590a9e30eaab6c56509a10bde17b836caad7150c5c453f58dc21b242e7c5cf27e951c61a794710a4155a60bf833a9b77128c438886f103641a46dd85208e6f1b4439b556782fe37242c09244aa1b0d24a8644c38a12130aab2c6371901558e6088349166d147e207851eaac30f5c2014295852a0db2aafc7a90f9d454e8a9848aaabb0c84187555b8642429a988d31110b555661ab836caaaf02dc4148574aa4b214c3d6823505c25494a65c3492995555628584c2aaa719048e1493392661c62aa8c34923064aca83ac6b120e9553e2429252aa930ba4aa4554d8a221c02aa5c2e32a9318dc351550190721f3ca80554782aa3a5aaa2c549298d550e3d88846a83b0b94a0e55418a92150462b553f8a921504629553daa5e1a9a3b6c76d107554ee172905b2a7354bc1b6553785d23c8aa9ac23f0bf90a563e787a90529126660583491661125624a8498a5c715940bf92e2aa6708d458444bf872e12fca3ed47d0bc554c627784f108fa160a9a9c2d526a541b683690c4aa5f1cc43e954738a86128c18885ed024251caa96c2e10e1242243d89525869e549414a552b81fa086ca94c0d1093d549e1a7952584d6491aa91c7cf22b953ee332862f0cfa53eaa90d069261152c61a4820529621c22a8fc2e30d4d48f617186a2903b15b42a486d109f248f440e889525ae43840b6834f280d54760db8710aa370b94430551982720c42432c83710c953fea7f951780a20722a8ad42b16dd491619f92450675544e2a78c40aa230b84351550f85c60ba4585550d85c24dc2a85c2c50671462641c9188aa071b84a81550987ae102aa83c70b0bdd54162e285eaa7db0f5c9f6550387ae1882a5dc20506e93146a5d8c50aa030b941ba50b7a16e4312a7fc1c5039203bc0504c5198a2152c2a08c2698a330a42a28c50a53b1ac494e52d789464b5aa7ec6d90e2d53ee17194e4a9f30b8c14a53e98db24fa2a7bc2e106d953d62a485431811105e2398417089953cea758338a5df1b2c97751718aca129c8b854f183ce0712a77c33b067a01f4a75503b80f601f419e4f37a9de40ec2cc8f36a9df163c2c68f32a9db1644801503f9e6a40e42c8903ea9d70c1c1848032a9d3086c0e354e7838a0724077821aa1fb0ce432786c8825b04b487e8208a6df4dbc38b54e5a52e450aa71c4a70a16133aa70d48106ae4dbaa6fc83929bb1f3c1ba409d809e0272a6dc15109e931d663a85450a82310a63acc750a9630eaa6cd4d918ea151c56854d98a82153456454d7953a150454f54d58d8a0ce28a2d14521894bae36592eaa9a709dc15554d18dc21b2286fc78321bd5236a468ab30a962b42a46c5530a9a310a86bc35721ae16542c390d9a1b20dba86bc35720ca5234437858b21ad533ea67854b0a9a2abaa67cc3d0aa62b2a6ddd0e102da36eaa66c3572111532e1709088a9932df42a08b7ea98f2c8c2a08b24956f531c2a08547156d531e628854d15695216a4284eaa61b19a441c4845a61a2112a61c551298553160dc82aaa987150c2a48ac0a983091431054bf90821f42a5ec397249d52ee2a1854f0a9230caa5cc6df0d9150d607b9434a93f527c42254b78a9e214aa5ac54914f952ce3e5886ea10316fc3699080a9631f5c8ae529d8d9e4a72a57c6e107ae13aaa4cc6d3293152b633d9480a84b156ca1254ab81fe0bb2554d4ab295a2aa42a58ab6a95b15342a98c28a957153c2a48551155952a655f85531861529e5f78553153552961019054a9470d5c1b754a185b20a9aa4fc80d098d52761a7836ca93705b41d754998c561b9aa4bc6672671525685085dea927080c0fe8a4aa9231b84312543da87a2a82a47c0d106cd52361ab944ea9170b3c89d548982da071aa43c3b12739126624c80d4a90b1b0c30d5483896200caa40c6d906ae1c5aa3fc4c528fb2034422547b845e17a2a3cc62f28de512ea258894a1e719f431790f2a8ef07ac08a8188a8eb050c276547387261312a38c16d06754ef631e93bca8df1b5c33e8714a8db4ad4351824f0bf951ae36f851109d551a636e861aa8cf00cc184946589661b22a31d097080d51860759180a8bf049c3745285a50a131aa2ec0cf043542d685a86ea8e6f1cdc862545b86a62f9aa2cc4970a3216caa2bd06928915156320861ca8a70ec42f654518766115aa27d26520c951361df85eca89721cc8a1543b8db20d5ca1d54498cfa4af2a23c839288b21c48a154438cc21c22a20c2c505e950fe43886e4a87b) (ReplayFast.packedGroup 6 0xc7638582a6802b0c74b1f80590029593620f8ea6ac970b5412552ef89fa154497756498dc2591e1eb8624ac8b116c24654c38e3a530a98bc54d262d553636f954cac87154409384c6ac8359043138b1f0c7618dc5908b1b0b8a17a438591c2ac832c743188b1eac7f0c6418e81dd225558ee23c8424a9470d2ca514fdf827a3f7a4fbd63b13f213e44fb563d965a2cfc27d8a00ac7713fc27e8b24ac7319f43178362ac6f2f6c1ac8b92ac6b12b426756339092225ab18c4230a6958bea249125256958ae1a38838a56310fc95856278e3a589a397c6d90e5e4342ad9c671210d44560f1807b01fa4452acec1e3030d51b633c82eea34303ac8d05423836a0622a05d0eb04914fe60ef95e0a78711a48ef537588ba477a9b9c07d059a035294ac46324af0df41e35203885a480a117c283045e19528c0c58f03aa47328a2c11528611d6601b8758a1f7077c0a750a182be056470b50118b8e195a800c55727f139fe0ac8e7e9fff0ba466c4ffd8e7e01aa7fdc5cd0d493fe6230820723013fd636f897a9eab152c41c49bd881e19524dcc54b284526c608581050981265ea4b88c492d30bec18c492b8f7e0ca2460d0a127bd227e2a484f922891dae94a86e68cff05540a98d04880f255c2ff42eb8a220c7a0a3c2fb06a20c620a2c2eb1fea0194031814526e626f20a2c92b05d626e47fc89b10c6e198433f867b00ca017c36a92ed10ee1cc435186a10906101c1c988c120fe05140a342eb9ff226c47fa867f0cf626e432089bd118225a4ace84f709fa188c4cb4233869e49220a3c2d9049e3d520a2c9b90cfe19ec33086370daa4bb443b87310d42120c35182dd05d621e43b5886f0f663fd42f8889f08ba05140a3944a828b0b7417586d525da21bc3d98871107e18dc330907f0bba08cc11b824f0d6e17040a2831c828f019402f805507260de420283cd09ee446c88e814703c207540b48255062d3fe67fa863f1fea1714a054ff5a78619fa7d2c5bf0cc2224c44a8897107e2134398946c9d331a9413d94d4936b18ec171866529c91a9633992568cff58ac4dc896905d202ec06582f5113e26d43188fff1f4a08f49bf89bd0c8a1b4c2eb92ed10ee21bc43d873120d21f5c33f806500c2017ca37867d2892400474c8d490d4a0774234815d2b653e964da89b912d20ba405d80cb05ea018c33e8fa48cff0ba43188fff00ca018402f8055047a3fe47fe8d3f1d2640041fd937507ea19fc7fd8f1d1fea03940e88159007643ea7fccfff00c2017c2fc86a3201a1a9474c8d490e0a198c1fa80e506ea3fe40ac8379272d3ffe032806320223ffc2fc8fa2ac57019403185cd29215676330863b2c560ba494b54598abe51624bac6d712e94d6e22e935aab17054cb1754c38dbe589a910c09b24414c4e2af9312a89b156cac54ab7a9862ada842c6792899037633a90848113037404453378ce24cda921c54b24854e962ad959ca22719dcb094c9b8aae326a0a2c0590289004e0ec801288a30164889444f80b24e921cfc4510e1e113a021c04306f2176425d839eac5f0744af0522982b24d6c307814b00220014914562d80e6440a986c6cd261958ae31c86eaac53151439456278a1e1bf2b12c2e92111499693286e69c970b2c95b4d519c9635440aa8ea0ac4715b486856218cae420c31254e980f601e4a74561f80f201fc22a561d8d7e1b0408f40a181da02822f3c5c9075a179ab01d60317e2153c5fe457f8ab615fab0dc15f02a63362b0cc5690b6d585e1a98a02ab5307d41b2457fab5214ec2bf81ef01a957361e095ccac2b49e40f381ed038d584e2e585e8ac2302fca2e560f83c641bab06c1e70385582e7d382511a9510d621a8de4ac1300cc0bd94ee872312c41c856079f1a35c41288fcaac0b501c0f39244abf7072c0e381332bf5580e2a1854517dd5806135816d065957fe1d684ab09a957f63598718a8cb1b84a3255fb80f600caafcc07b00fa0cfa621cc4318c2152c6184c438a92153c6214fd19bb63f446e682911ebd53a605c80c329d157de0fa833aabeb0d5c1a98adeabe70d4c19555f1960e152458555ef8a92167aaf6c5490a962fbaaf5c0fb043556760be959ca3ab034c8ea55e9858a0b2c32b55e79fc237941488f72a9db53b4790426985c209a28eac0c105d939c602091d49c3f0c041874ccd9ce238cc66681591c3d579611f8c5cabc744ac00487eeabc304148954e719a06338c0af8e709a07054c0aa8d02871b0e34212559b8b8e566aa7bc34929ed4c1e3659306abbf0d0c1a9836eabbb0d0c89c55db868a44e2ae5c1790a6d56d6ada8e50ab5b56b4ae553638cd60a6a69ccd391a1a4d8c7a855d9980e0d4c5e755d78bd21b142e485cb062257560998032aba70c0c1828032ab9b0eb4ae6505d80a24172ae1c4af2b5134e6ae18d38ab37566c32b55d19fe2357c12a8fbeab9f0b54123506d8da241b2697c6d11a5d573609e95c4ab972ed41ac8b6cab933ec47ba82511aa1571e1a983430e32456419655c5a6660c441818032ab87096c1278d20ab8304f418955bf9aa63f9412a8fb4ab7b15942568033026a1342addc569289556e61908312ab6f026c985543986a60d0ca1c832cab6b56d4752505786a6415aadac1551ab534e67cc93631a7156ce072874d80ba1d32ad8c1bf0e2156be5d4835916c156b61ab835316b9)) (q (ReplayFast.packedGroup 6 0x9641298d0c9f2f3d4412f8d209f2b0cfc0f683389f27565cadf4ec983de14ac0c54ec5ac2e281275ec66b107134de65b8d1b9dfa096467a4cb784be094c67b49cb86a60d5c5aa49c59a36272c69b89c51a36272c69b8d0a9397346c12e825f04a6347a4e2c2571a0d27061a996a89343129ca6849938d9642222b1c7d722b511962a5954e877712142cf4021a5e20082015c67507750086015846500410eee2b183bb2c3d241e1da941a901b144ca0144d98e121f5caef44658c76272a015c6390043030c05c8465196e3b144e0880d135e136401092f30429008646a92e5134213ec03c807b0042070c4c981ff11dd0086972802100f200ac01380190052241c0a0499380f201ec0e18e33024e23ba26cc07f00f6136426e853c920f156cafd480d9d8a27144778cb71a1225744e0854111aa030c05c807900f625fc10d94e90686070c2b28567024226844c986cf25d2203444189070cce4c924e2c51b1d8a235465b89c1018e030c05c807b032207fc10a85830ada3af40b789c49d8b031c062807f00fa189c76291c30e161a3c32c4ec78e1a53a2762c3d708c932de31394c3196d3b0e2aa87109d7f19cc8f24e5f8cf2421a4b3d0c10a49255636086c50c35253e33092f1139d24a6332929a922f3c9c0ac8e9a88cb255465b8d0908ca189c8c5807f00f6245c29d870d2385245e257918a88cb01fc03d96e10042030c06380b9018a4c6c12c8ec906ce01fc03e807b08ca3afc7ca8f930a3a253c4b383511251119601080c3018e02e4062931b04b23b24969807b06ce397c02b807f00f201bc48b8ec71d8a3674761846501b20aec88f9294922f0314061836704c2096401080c701724c6c48b82f51f353b2606280c306ce01f403d8f971f7a245c7644d3784b2098412f8f4e99e3118c98f4cdf8a9a0d1c10194de996f4bc46784cb5a2364a52658ccb519be32c41438cb699bf0a241458d0a92ab4bc44aa49c59a1225724aad1f71a6e27146848d3719be17dc31680c5018600a44aa836512e20d4c1238d22922f0c9c4a28357122d4c760ca82089a6f34dc67851c7a2360f328cdc7ed21b5462e06380c32986160a69bc6270dba4c748eb4cf199e2273a684c07d00f6471a43ac87523364d3a678c63713b932d665a8d09052234ca66fc6272dc6337c03d8cf100fa34dc37094c112ba462c1938d56a983031401495f90d8a53028c5c0c501860d9266fc6dd018a00a431382450c421b140628029048a349c03d8cf100fa34dc0618027067e05441af8cdf1aae0c9c8c556e3938a18b431889caadc312bc29e49c5938a18dc4ea50a1805e12d475390a10a695b7e552944915455b7636f871eadb72ffc2a68a9a95175b6c2a3854315155b6e546855117895b66b6c8bd10a9a2a32b6cc5470a822a3aa6bd4d70a9a151c604418580660614a7756d78a96154c54756d584f64facb69c2ab01e2027aabbc3532aee577a430c6cb0c5e2182b68c47b239d5b3eb2b9648ad9b17fcb668316a0ff198483f56cd8e6a2142b65c7e3101d46768ce9294ad930f1427556c78fc61f6ab62c4451cc14e4e06f929508564e4ab61c1dd2bc15b062df92dcad7f03ec15656bd81ca45bab5dc6d524c95ae63178a54ad6f317427f8a3cad6b13e427e8a4cad6719ccb58c5cd0cad54d636d9534ad5f0cdc2dc90fcad5b043ca1854a186860d4482c836d04d65282b55c3512d530d0c84455a1ab425632114c24504520c32b53cea72d4b4fdc29a524fa49e50fab51c34906d95a86181830cad3f0bbcb4ec67727015a6e33b85e8ad3303d410a5697824256e2725c4811c95509e20f9426ad2b0d6436a92d98c6625a496c9142abef07bcafb4f5d895e0e324b4c23f12d1346e68d8f5d04aa09447b84f5d9eba096c7d1569385d22caab1acb0f28922c429d1c56d274504b608281d1025902862b2963480930124050429f853e0bbab48d0ef0aba141cb47c053099d5a361ac82fb06515a2e36a92ecad1319cc13d833d06721b1408d94310cb513562b284d4a837129ca0d56878c5242e633e86d721715a1607393e49db301d40398ed8ad072ec41ac8b68a1b7074c07487569fcb41641a890da9ec73d8c7bb8fe5049e3ed27b1cf6304ba094c7cc4f639ec6095c7a850758ada41a485f90750e294acea40936d25655a062d980fd0b6d59fe3678551107159f68eb868eacf359ecb3c476b8ed61a9ab3dc6330c7218ec6465679acf232443188c8eacf318b431b8c92a6374c6c06a537b807201aa750d37b02ca05647505677acee05940ac8e96acef59e466c4e7facee059473f567982b63512b3bcd1702b63352b3ac035010959ce084912aace304240b9427d8d1a09f432b52c9a5920a0ab37c4790a624d52909c1ed066a484ab36c47926a9089e113860d048d59ae28d8188acd3181c36456678f1a0832b32c03500d5598e0418a00ac370bec19550a183de061a661d0a12c36330ab30c07500e6367a8ccc1d123320522b2fc43127924fc43f0874a9c7b38f471b82531ca559763399250acb72b344f582051545484607a9210a3a71c742dd503f81d2474a79bcf37207d59662e2863d0bd1595e11382cd04895956086914702a1594ea05824b0232033c0a854e7a9ce07940e2565181ea086a9dcc67d289218c417488972772226ab27c2cb230a169ab1fc46d08c2166a808c66f2021) (q (ReplayFast.packedGroup 6 0x36340cb845f1b2207d46c281f31aee0c540f48d7b03de37ecb8a859902b65c8c8cc4197abea3634b8a935d1afe073411e87911af65c6c657942f2e2e36140f881ed03ea35dc6bc8dfb1b221644b8f972d1b1e455c4eb912b032e0b043b38805102e220424585030a02198cb3f86d12ae15cb6b8d8caf10c20fac6c4571f90c236240ad83eb1b1d5c5eafa8d8d2e2a08f4a1787911af621846c4935d1afe016c0e682bf016e1e34b8f8d7703e636442c89723041a1384b8b5723817a033c1b59718ae2f07ccb8b8d90ae3f4d746bf95f51b1a5c54b8ec2bf001d5c4e0ad8d8ea85f57d46c6971526ba35fc03980ad1af207ac0f68d77001e36123c8d5f51b1a5c549ae8d7f039a1e440f281e303ce32bc6bb8d791bf6361403982bf062a114412a97131b0650bc6ca571581ca03a4b8f423d90c23624afa8d8d26ba35fc11e8caf048235ec1f683e107d6364c6c38d8f0bea16646ca917710c23624afa8d8d26ba35fc02d81cd2e2a5c7405b87ef10521ff4245842709e6146c2c085751b215c769ae8d7f057219446c05715abea36346c58e5706f65bc68c5848a847b5bc49ae823d1afd5bc64308d8926ba35fcb7897152537361c1ef929aae2b5c549ae8d7f00b607348b78739047e1d743f78073001235e40a481eb1aed5bc64308d8926ba35fcb70c3e9253709646c9517780ea01dc6c086511b152186afa8d8d08ba21846bb81eb1af201cc0e6935d1afe016c0f28d7b01d207c46c282bf223a446c06880cf07964b0c2f896f090c357d46c6929b1af603a422e935d1afe016c0e6971d1b0a07b46bc80732dc245dcb7095f51b1a4a6c6bd971d1b0a07d46c8859108ba03a49148caf10c2363c9ae8d7f05820ae46ca8d8107ee0f2c6c3911b1002122c3288e56adc357d46c6929b1af611740749229195e21846c7935d2dc235fab8ed5f51b1a4a6c6bd845d01d248a465788611b1e4d746bf82bf001e5b862fb96e0a53757d46c6845d26ba4a6c6bf4861abea363422e935d1afe21846bd929b8f22078c0f38caf1af23614072887c90c357d46c6845d26ba35fc02d81cd01d216640ad929b0ece1d843f68805102e1e2c1e383cb2586122c8fb85010a0640fc106800d0cc6153c1a5911d05662182afad35d1afe5cb4afa529b82b64d746bf929b2e3a5c8ab96d71b07fe32bab95cd7f2e5309446be572784b235fa7f2c3431fc95c962e686510c395c8e18a8d84ae43039c071971f9af60904657571d839a07c40f68d771bf644aa9aec0bd019e4d74657971b817a033c6be825b2e330bd46c15717817a033cb8a8caf212e0074b8b82451afd5c5e6c79715195e09046bd815b1aee07ac6bc8d7d057e5c5c1298d92ae2f059465783f91b0e0fb41ff8d891b1a03a49f257159b1e4a4c0b281e51af55c4eb8981591aee07c46c281f30c115c4e6bd81e71b0a07a4304571184c2360ab87cd8d01fe096c6c1570da12e32bab85c0fb23615c2622d937986f6104a3f5c45d1002446c8ef42418f2209046c98d7d04ba50d46c147919afe0904afa452984ae360a120c3ed1b121fac6bf85291b2a35f4127942f1b05003e0ee8059062a002c88e87270f22003c120400b8012002c9bc57078be20f5c6c4805d22ed5c1615782c7059235fc6c28223062a09043b1888aa8c31a64a305703a3b636528b2c45f22c95c061f296ff995e5bf61308d92abc720043fe87612bc55bee03f80211b16364c1ff8d8d07da5bcc6c456f980be03dc06a56f783a60ad43f756f580ea0aec88e519385660ae46c191931b015bce1fc92ad01d2116c2008d8f23c232d440056f18d1e3652b77c0bf01821a3a113c2af05620acc15b8d811afe089c6ca56ed84b632bab75c4611b295ba66be96e384ba360a9b9c0f71b060fb48d0c25d1b251fae2948d9505aa1834123801d213114a633d85291aee1fac8d08d828fd70fe46c3846b23be1fac3958d7d26e60b1c84853739afe0b042fc821f04820c548f78d84a34303d41fc8d8708d6017c6be824f1afe10046c783ff23be36343f2911b0d3203ac8918801091a124472b858d1b2207a423c937313a63602294c52907fe3632294cd9501ea07942948d83213200648d080d32121468602f918f0ea235fc8998d808a53365423580f507f2361c1bc83c72236200424181e52dc61a6407591a11b1e124472b85850b1a08546c884790b064e7c29481c8adcf013484c56e581d61a7c24856e3ac3e5b862008d92ad0711ac1e547a5857a09bc3d28688ac8b093c6be5617ac2e2002b1eccaf04b635f2b0fc25d1af9585e88d83caabf756249445133a26657d66c9919b84a635f2899c3ed1b120fe46c380750582016c2fc846b06f243c46bd91331b0a0ffc1e6919b1b19572e27386098e263642301c6090c0556fe04781caab2f13f427f8c5aaa9f098412d8f8ca8b7516c60f54c1a9822d9c1ac8baea9830d5c1a98b56a8075a0c1ab835316b14ff6afa8ae106b22bca9dbc4e309ca43aa739ce6f0b1a39ca992cf2d19f60574734531f96ca0d645d64e1182ba058c0b28e10a6372c1c58584f9162527de4fb963ca5e7156cae552e98ace113272bd2e91cae10b46c652e9886210a46c5529b83a205328fbc45d27f9458606c9160a3174edc3ff511f885259127dec0e5092245e40354f9793ae113c7bbc011078d354e6868f771f6a09446a94d0d9f2e) (ReplayFast.packedGroup 6 0xf946c98d770046009c0cb826d1b22077c1a080d701c603546c182c72e4d09b61ae8d8d04e209b40348d770046009c0cb847f1b0618268f480ff1b0a463c18a8d7e88ff0d746c683e72e010d7613880691aee008c01384832e2a18246c884dd08fe32bc949835d016607440ee81d71af636146bc92bb1b065bfc1ef8d8722de1d044028615091a109c9a38e568c2b1a64b81435d8c12364426e806908fe32bc94997151aee040c89583410c1e1cfc1ae916f253635fa23fc6091b2213746c780691aee02d412083ed08fe35ec6c987911b2a57d48d08d828c135c5424184b300d235dc02c80b5020615a40ef845f068232bc12083ed07d611fc6bd8d931b1e13bc2da89d72bc622042c786df033e18bc4df434180d235dc05a81030c1244ac1a089d68c1301a494983e91b265c9c302c02d049109c60348d77016a040c01680d308b211f423b8471048e36446c58d8d1afe077c03b971513ae35dc23f8caf2dc24a4a136c0691aee02d4081826d08b211f423b84711b22362c6c681df00ee5c54393426d80d209c4307873f0c1232bc3028d7f04da360c30a929307d25bf230ad72122de09846c383df1b2507361f183db03990d7623091931b2909b6016819706ba0b1c13646058c1232bc138860f0e7e09543028d83014e0d72304c2710ece0f9c1f08d8d2e36360c1ae95f52dd5181603482591b260fa41ef81cda5260732138c0691aee18146c28609016607441ae8d7b1b060904657928f05a609c2304c6051b0a01a46bb81030046009c0a4847f195e4a4c0ac83e91af6364c95d97108c0b01a46bb8103268511fe12083eb2e2635ea1aec0691aee016405a810306ba0b2c16382c9058a36546bf8d851b02077403a8887223a5c546c683e307ca364c2fa93450e560f9c3b28caf2526486a228c76326890d760348d77016a040c0118027032e0354b7c80d701f632bc6bd815903a2052422883418c1e000c7fe427180d235dc01681df03ae36446bc84e302361854123426d88ce499c6ca4119858e462a08ac7770f921e8c111831504da0b841ae406988fe01a46ca82d51afe006c05f82cb1b060954b8640698e5a11fc08a8d7900e6046408b80b510fe360c16282c71b0235fc1388069226632bc12c8d93068218146c443419afe016c235874f01c237ec6bd406984e211fc43f8d83058e35fc02d81151af20b246c282c51b020c9c08b83410e5a01cc05a86190e9e18246c485f9226632bc0348a1e8c1311fc43f8d83022a0b246c28117215e1822138c1151af211fc43f8d83059236141628d81064e0b1c6bf8223016a448c138487fac8a35fc43f8caf005a045c08c82611b260924308c6112cd121fe23f80bf23f11cb623f80d3022a35e40118027039e07646bd8d8504824aec169872d195d11fe0138023032e21fc06a847f2b12361243fc0c1231635fcb22971888ff462c6bf805b022a35e403980b503b250b4ae5971f08b211fc240847b0eae36246c88d8b0fe6147443f571fa85a462c6bf8119022e009cb8f86031b265c8e0cb825704b2360cb7c8caeae3f1a3ca1656ed84aa32baae5c023004e065c06b971501aa11d46c6542d8046009c0cb8d95285a035cb8a80d51b1a11cc304542d9b2a04546bc81d9231635fc02d8073016a186488e911b2b964b0c6c4534f8b9a1b2230cc117022a11b42358d91215e362230ac6150c321b228c9c02d285902d605a82af231700b412242b3829e42a494a40b59afe0ae46c082bf1b0a5bb419a802f004e008c00d94eb05823654016864f016a3644259946709d2047a05acd7f057236041608d950ca2362c15f8d852dda0cd46bc83230566360c013919300464aec6bd918b1b1a02d405881030b2214749a78779105a15d2b76cd7f032e0afc6c282b924f236028c9cd7f057e3614157819706ca0b046ca847b1b1611fc6c4837d0902364415c8d81057e361405a810306460cd46bc851d269e1de43f98414a3170b046ca819708ea464a8b2c4610906362c72b96ed06f6462a436c1d522c9119e230846b08ce36346c48d8b00fe21b29f2c461058644721e4cd8907921fac33e8880879316440ea85691b120de422e9715032e0f343f4911b1052200444086951b2610042ba86830e26146c1e493e51b0a01d46bc8d8109da0cd40c751c79b0e36241bc845d00ba01fcb8a819708f25c8c6ca972d1af65c7c02f80f72df2463c3a882c91afe36046c285f903a6471cb7a571f80fe5c8c6ca972d1af636246c38483195e1014b8f85f10bf250546bf571f88ba5c54b8f572d8906065c12080fb080a169410d572388f236246c38483032e0b2cb7c84052e4642446bd5723832e11e416596f9195e1174b8a97230be25c7eb8f8f9cae47117402e97150ca2476c6c08d8500ea074c15d911d0e7a45bcb8fc15909be35dab8dc7ed1b0e46849ba8d88ae2f122c213957109e546868d08d7caddb5c542418d8b1cae116c24551a1a3420fb4b7655f588fe065c16596f900420fb46c955718a3615d2a17c2d726bb065c1b35137859644da8ccd6451b054546070816500d537ee120972b195d0f26b8a805d04820fe46bd8d8703aa0f2215ec2bd04dd21868a88d7e889f113c1e3479188c2074402c97150b321a54af18490847b1cac9a241cda2de361a0cbd5f51b1a065c22f8d9110c236240e684dd1b1d07369ae8d7f2bea))))) (q (q (q (ReplayFast.packedGroup 6 0x336a30cc15d02ae331230acd6f1ae61c4c6ad46138cc218a42df86a1264e1772304cea1264913361d683c1099a5712303c30502660c42302c6770bd914ae33d90108a5304243b9447f86ae53da23bc6732d660a9c33d932888e30d2498644678ce609ec32d4459883e47f2228c13f0621104633c95b687ab117c0f087ee85af0b5c95c43c9821e508a15ec0e705790da6762835706b2284a1aec45f01be10ac28e81730ef2443c3f987490822001c04342d585aa3f4c1458f7085ab0a441448f60859b1c340e5424183da58320cbc0e924150466347847b0cb5045620c80698ce248c2007c4412595002e034800b001e362412080c1017e02e40cb80ff08ce36346ca81151afe5c8c6c9860b0b4d01a60058069233235fa034c24100d232bc6be970f022b003c6c4845f08c236446ca86170231003e034845d08d611a46c68d95001e3642005c1151afe002c6bb824101ae02fc0348caf049635f412d825f1b06364c07f80fb0c2636346bd92291b1109c6875914c84db14ac0c44241848201a4b1e42419b0604544304227a6ce1d4208ac11500d309042f88227059a01a46c14227844e364c07b96e88483089c6c9802105aa35fc12080bf01825c8a120c2711b12089c6c982d51afe17dc294806984e236241368d95044e364c01082411af6017c0cb8069059608f46c680d51b165c5422e848106fa36441e685912236200424592ad0683013484b42d584da3654ae7801d1afa425c1138d9301ee5b8a138c2271b2609b46ca95f52dd109b66be82271b2609b42f98d8926e6089c6c9826d0be636241f38d8d0bea35fc01082411af6065c1f083eb1b0e363c2cc916508ee463cb71426d844e364c136965704e10af615b911c84e3089c6c982d51b1a0fcc6be82711b1211ac6c38379079a1f9489180f91b025ba411082c705e20a1415e42d58682363c1388d89044e364cb0f8d830d2a5c541208d7b07ee361c08f83c92236364440091c705a90d061388d89044e364c34a971508d609046bd961723ed0b5688f8d8a84e309c41ea8271044e364c2388d8d0d2a09046bd847d1b22164464483eb0b690b36113961f1b2509c61138d932dd2089c6c98021032e03dc8c7826da33635fa113c22707da3622113c26d1b06089c1ff8d8d2e2a09046bd800b1aee07342008d8e839b11740e8815b039a00347cb41cd82b60732136c2411af65bec138826d1b2909c61ff8d8d048235ec0cb95f5047a3624b798d8a84db0fe46c383ff1b1a09046bd83ed1b120f24b798d91238e362a11ec47b05965be2005c00b032e05420e6c1d1089d047e22e919682334edc1244115ae5232ba05ac673055901a607f9136801f32bc00780632e55003e0348197001e0b2c8d3406980fe00846c58d9308c60f946c4400fac7a360a005c02f039a362408a8d7900161164234846308ba36446c58d8d0a62109424b939e8017002c6c8800f023204546bc81cd1b1201a46bb801b004602d46c191b31b1a047c6bd9229215a32ba08fc00f016a42446c140b5823e59146bf400f823e35fc0e68d8900d235dc05a823d04e236542fc800f1b0a0b248cc423d81a6047c6bf800b1b2207346c480691aee040c05297152e4236346c1826d05960b140a78d951b021d942fc823c84e3047c6bf80691aee02d408182d705a236146c081dd062a467a08fd18b0c0a0b346c08075016a0b1c6c1972100d235dc1698d8503ba5c1a08cc023004e065c06b971501aa11cc6c6400b801635fc03481cd0ad204546bc811d005a4efc124400b80d235dc005831505aa3612005d6451b0607346c481191b2a17e408f80691aee077c05a810304e2002c39342d5ac8a360c0e68d89023236542fc935d023f01a46bb8103058a0b246c08d85062a114487d4119a2ee59146c182cb2b9601a46bb81df016a040c3938315285e361208ac1191b0a009c16a8d83022a008c0cb806902da00bc00d836929d6047a08cc2d50232360a16ac3411b2a01a46bb8073039a362405a8023004e065c16595cb05aa0354b7c80fb01fe32bc6bd8d8d02b2117488142d5868236540348d7703ae01cc0e68d8900b202d422c847b0eae362c3f6925682330454b9081191afe01a46bb887d039a36240118027032e116422e80d51b1a03e4b764115ae420d046ca81191afe01a40b6961d1aee075c0e68d890206065c16b82d11b0a360418a8327022a0b540ba846908ba146c6c88d8d226a12cc8974341823235fc8cc8341039a362408c8d7f0bf201a46bb82c52e0a36021a0c1cd1b1204646bf85f900d235dc0818023004e065c1a080d72e2a09c406a8d8d062a11cc2378d851b22362c8d48874868301a46bb81191afe0d0418a935d1b090d060e683411b1109c60e68d8900d235dc0818023004e065c06b971501aa3634239846f1b2248cc6c541198232181208fc4b3023d0466016811905a6091208ccd8504e2364c303860d02310d0623582d580d235dc03981d7020602d43934119839a36246ca846b00d235dc0eb807300b202d4081802f005a04646c19721048a595c3a780d31b021dc419381750a361972138c069039a05b4313827105aa462a138d61d12aa186c361811e839b0f5c0e6426d80d235dc0118027032e18220e6c0691aee040c1ae8d8d07c60f9c657929304da02cc053912b21fe0732136c27106ba36341f38caf00d2) (ReplayFast.packedGroup 6 0x171ca4190acac33119c23d86a484df088c15c826eac2f19cc2ea82790cad58360ae8f10abfb09ec3d0514b8d96452a91ad2352429350603e8d40a0d741948359480a95352a42a8854f156551862309460abeb412c34b9002abe70d84a759244a15342a493347f1a5ae1fc494a549f8a9e0e5ca4f87a2ab9f573c624866b1689573e33486671641572e331886a846309e411855b78dae15b438c4dfb9bf60dbaad3c6cd0cc258aaacec26b065947ee1a891fb2b4d4306860928aaa8b19845c047bd86a21ef2a9dcb670cce2d7a871c4850d4d437e86f90e2a70313e497353418da618cc37352cd8c7e4e027f1c353229d3dd67ba8fe3049e3ec22b5c35105f64194a2792cd10e221ec0a981d5020a562c3df87d70ec24164b0d836d0f1601d415881932682039c9e9856b041154e623d8424aa2307f41b753bf904620843e38899277d53e6663815d1c3532ee0ad8cbaa9a30ba456e514f86de453c8a154bd9782199c5f254a58cc2198c5de5485950e151c5d5542d8b6e0794a1654838d1a48c2a2cc40f0b7a19ec32a5447a88e1e2aa2bc4f3071a13c286cc35721b14696a1791a4a88f1d84933542f86a60d6453a48cb894e232aa16d681042616daa11c1f72c314ffe2a694a4a7f30d4c435912722521acc94753bfabfa4a3a9dacbbb0a9a2a229d0c2f505494e6610194a2a6e70814aef536d8406577a73ad069257938d671a867f1ce93c967928f1f0d2e3d12792c69f0d2a3c9280ed0171fc21a6480e535fadb615442a48a9ea6bb08140fe8a8ea6af15a40a1872ea68b05b489c42bb857e0aec7c84a4f949e28bc10189eca6871b04278533f86a61cda994d3f72b3a16d20c3c1870a754c961ac90d0a4d7073c935531d8cca54428c7c667231d4c2601d8d76839b03a40e651f781d247da850c41b21414bce3309686a40f07a490352d788c64e62965c4292e11467e2ae919ea18719e4861423d80fe08f295cc0ff23e5464603c919084fb174413e52b181b25992957c46f25614ab60ab93f8a4ff142493f52a58e3a516268cc1bb1a31346e0d78d1aa3eb19bc8fa529f80e2598294dc4a72d21063e0f5818ea52f03ccb62401380ba004a2bfc4af0afd4a4e1a4953a897f199c25f4d0382ae340a947c3432be549c62a59270a5031614aa244178ab2105a936c54325ad49ae06d931ca4cf075cb395101851259d2136c1ed220106de0f7810f036e09b28abc15b22ad493e1ff83f927390b4e169824aa1cf152c1cb84f9249d42d627f90b521cd0eee2a583baa4af0b6424186a6a4671b7c28586fca4531edc18c49698db625a2795cf430df63caa90dc67b289544be101912ea417505ca5f915c8b7316e427851f98ab2160a43ec66310f9167610284fb0b3947c635b8318a38f50ac17492a5112d46a636b91a78cfa3e94a3751a18d9e4a028cfc51509a1466e94b86e6a3331b841eb9484a32f19f48ca519383fa577a8c7c54f29791d463678750a31716fc6ca86a0a2ef0f5c37084a709d545be3659446a2cb1f5caac51378b7e54d2899c34d0cca1ca2898c34b2c4944bea15936d2945447e33294f8922f245c6a551038dc213c287dc57f08420354865c58125e541ee1a680830aa641ec14d488785c6221a7aec6df1eba1b22857c41f2d4e12dc0a08053009e4cda856c65b0caa4136168868e9ffb4c4435046138cfa184a7e9c07522613e3e2e294d09ec313c4086958c9eb719f4a2496330bf93b1614082309d733c2c74181591a413a86afd89d69d3b595c923833f05a607b41b34e57a8ae20f270cc3ad255d375e37a87109b1f16fc3d149f793ee363c27d8dd70c8627ea6fdd0cb0631375e3138dd70c8213ec4fe84fb13e21b5c33e8fa52765375e27d89f49b1f27dc6c784f70c4e190c3208b27165216fc33086d70cfa3e94351946f10be15a42b6884d0dbe2c8c9da84af2d91364633792ae9b1f363c27d8d909b8712bc87c4d9590be364e42695349b230ba44fa4d8fad262c1a4fbc58513ed123622e848c9b1b16f435793090cad362e22c86c32c9905a602c805702d136262a791269b0f11749144d8583a208226c1c675255d1836306964a9b0335fc530834314bd35fe1a48345150d061e0c3818d03de14d26bec01d005a05026bdc0bf23e1173e09c81330b9d35e6234858f078e5b2c2804131897604c26bbd181225a45426bac1c7009e0712678c07719e1044e08994829adf5a948dd4d51a4d618126a3c10f0311346e08781e303113466077809f809e027a266c70f099a4a7c1884cdbaba61b22662c65b055611ec9ab457b8af64bca65bc671274132be018828305a24fba546c6352329275e4eb8a8d19f209447844a8d84b6093c67b49d79dfe33d412a8efc910f18dc332867d27fe505a43fc67324d921f624286a090eb21d443e8d1b10fe164474e487f9eb6096468c487d996e097c1298d2d0b2234a243ac8751e0e3e3c2c88f8890eb21d443e82511e2616447e7487d9a0a16446ba4875a6be3f1a430c13925311fceae983108f933ae42f547a3872e4f7a1dec3bd1a8d1e460fe836f0fae154c384477783fa4cfa3b9c6b10aa24a023b2d5390d451d8e1a5834315191d462a8812725010b56b5a96b6850f0b546f18dc3050e375a396c49704391cae395904d0d2e4012395c6950d32403a32ec1e32d31186e0f7906e8c33354430c8e1902c6)) (q (ReplayFast.packedGroup 6 0x24ee42086b50bbd24de3d688430cc2215c2ef826b0b7a195a492c6792b25248636a914a9233463c982491384f65354233490b85020ce22d5c4a902fe4b8c2d5864b067916ae00b855502fe513479484230b5635d4a7748d1809e4a62466d5e922c5232624091bc918b19c420f84590cb217348ed48c1a1f2509c3618559083e11649098538917b005cb349631006522e636488af802e472213bc86104ed22ae9e5952f2639229e135852a90cb219443e4277802e509482282772cd1228eb0781ca8f77078c0d782128ebf0ea43dd4727802e04e4aea462381f651022f2c379073515ae33b930e886f40947d885f920590bae33396288567183c9ad41458db20d6449940cb8d820c42064c23f0c624fa205dc12125310196339865680c7158495440618da2154c8a540258d8e4d0a00bc01705d64eec012405f8aae49a202ad5471c89009602a805f2756009412a9367086d009602a80250196018c9c28f59212215ac7d04055804a032c311909100aa10dc12a825b1ced015606586232122018c030805f00aa4f7466c40558196188c0648727212202ec10981bb035e06440a2802512da0194031805f00aa0acc68f8d2719d232cc73b82e705b601cc0eb91b70e861fbc22e85e50b524e3a159c0cb0c46032439390910176084c0dd81af00be228c1278ced05660c549448d3a856704240eb805f00ca34fc0a782b30ebe1d9c68991230fda4b0c6a48651196209bc69948a38196188c0649091002e02ec109814512da017c68582e905c20c84928867312151c9e01280cb00c2017c70a88a321221c9c12793889147058c0ae82511c2522760b1815d1c2d1c9e030805f270d188e9b3802500c6018402f861993ae59dc0b2815b1cfe093c66b4145804a25b406480bb00c6017c0a2821b040a4d9c4eb460999f2399c0ae8f20886f0094031843702ba3dbc1288fa0886f018c0308e7904a23a02176cd371e0e34141288f1285d7032c05d806300be0bd44e24025804a19cc3048437118a25b406580bb00c6017c17540258c1210dc462896d019602ec031805f004a0bae45382ed05c208d44e293691e9d009621b86090a220bac9c8937f0e3a168483c80248c130c8400b4437802e10dc9bf8320886f10dc28688cd019602ec17a806300be234431d86d10dce2714437863f20d223249d6946e8bcb0194031805f1a5a11a4693456b80c6017c4bd431f81360b0633c82ac857f4f3c1b941fba1fe499a066c66721cd008e33385bf1181005e06680170046234445e81fb0aba144c8f188cb0c46241c45c8393132e23220fdc017004622f44b681450a124f5418f813d0ad222ac89788a28047005c06688d1002e25b40fd802306ae22aa011c14500ca0184286831f1c7e15a490d93a7004623220fdc1fb09f216144b68017019202ec031806100be086c4558e691e1633ec8328315134e21ea0fdc4f912da005c10381fb11561b54832887110de202483487b30582048470f88af068615ac15f42c1802e22ac2a4896d01960324032805f09821ae41b3942b290215bc1ab90b11a960b043a69014857f43144379069057d10e60ea8208857f50ac45540238c5e233200bc96d01960324030805f0c32179400b89191241005e2f2805f00c20afc49b80230c32005c71681410242182427b896d0e6e0d3c21c933f06ae244c49286eb860255a215fc05f0bca25b403086090a1a05141028cfb0a9213dc49b8e2d024249d42cf80e51cd2077c6a6846900c63ae406580c906ce245c15f831504b22274375872710e220244d849378bca018402f80631d7203344b680cb019224dc0a282051cd224ec1b38315122d269e3eb825506e524de2f2806100be143430445e5819202ec109821b0ac21864032805f0a1a0c7c90385ab080a102c38885e50ce2009230cc0c90176018402f89370436084c289813d0c3124de030805f0a121822498c13d2632135248cc36706ae245a066c96d2a9a190406580c906ce24dc066868f01760bd44d389310cfa24647f349a792da553432080cb01920d9c49b80bb05ea0d5c8d4493780c624dc4e88357134d46a61748fe092db032c05d82f512da018c02f8d389feb151cb154977996e1b0c87c496d92ee25b47fa851106413fd60328061063e38fc2b4937d27823fd24b6c9770a1a25b24bdc24f12e7096c695496d80ca018418f8e3f0ad24f044bd94c30e3a554c313864312e646a44b653c1a43651e44b9521b80ca018c9e094910c4e486ab6dc5bf0c521772b65c281067d545e0299516ad8b09ec93b833d0d8a07d444886a4a6a71b2419b92c892ab1b1436086c70c424d4c4aa55078caa196c16892c89b57190c1da85170dfa1c2c3868daaa0a718b482946bd8c86541c32186fd0d7a17aab5bc56509ad366e35e86bf0a2e366a96cc35125b136e66dc819b032a38c26dcc00b032636e2806c6950d3e4032b5acc7b0ada321a91ac43100820de408f96c707393e5e91a811e889f3e5c006844e9b4f07440ee8f328a5b01c403b8da6871b14b423c838cad4b0b841748b4aad231b343678c66ad0f144c2ae84d6ad030d645d956758cc65aa2b39c191286159a625b84b50065599633c872c829307440ad8148acc318ec642564586ae0d2c82a563d983a18e4612563388c21a6424856258aaa1c7425786df0aee50b6a1684eeac3f16ec0f485b2ac3b) (q (ReplayFast.packedGroup 6 0x65e0ea819683b7076c1ae4185a0760612b6ac6732da95a9e2ac96a6a3c311748f0475982c61d62acdc6732b35133697e84cc9aa34bf46a84e1fa076387a565caa113d20814565570780a6479ab82c349068627cab81d703160e0d145d4570386920d0c57b5701964e0d2460056fbadf60d2c1a189e2adff29d41a68ae0adfb2d341a38a74adf727941a38a12ade72a7c1a38bac9a6f4bd469b56edadda2a641a68b04addb0d241a58a6287b30f645d3834715310f661a5834315110e461ec8390add705541b456e9870a4a6e02983c29c970d5c80d44ad895a4be209bc4a721de4a6c09b8e4aadc72e5c2a48b849d67055475956e18a8e452ab47cb810a922e4aa97c02f07b254ba1dec3031d3e0ef469f55f5a0b6165c9e5556b978a15045e354c9a9921524ab544d7aa7e316a256c3b7074a3a7c256880c899f133c26b84ab1d3d403680695f4a50b1c1c942566996d20d2c54056318c722f92b10d62115220d2c5d7562186860d1c550561b8a1a586a9d6c54327594da62b29368a84b151c5c751778a1245da61ad4250aa630d2b0dc4af0aee52bab07c541155958265ba855314fd47261a391c8abe718e45ce55d7abae2af42a68c5eabaf15242a88aceabab28341ab8a2aaba7142426955cd83da22421b3d2471f2a0d9aae2c6e3064156f60bd8032a6ff501c923817704fe0352046c08d0559060e0c1937f0a721b1cafb537f830614ea2b5c3210ad516562ca937ea9cf304c2a48c00a6fb539c9be5369827a130a34ec69d26d230f29bed37d1571508e5359423154129b6ade8a6d06922a8aadec34b069a2c3aad0cb9509f22e0aac9c5652a9d55a61a28bacaa9f1b841eb8509094e3d842615547aa8e2dcc2a78b7eaa8f152c2a48b6ea9b7432c25793a529b554be258958caa271b1cad054f3861a0c4c09c8d3ea9e307d40f884eca9df1c9c18854eba9d60d241a18adea9d72d341a28ae0a94f529c2a8854f15313a9e7538b7f0a9a29e286bc70721ad539e2a8854f155d45968b2887a9d030c0c74054d58dc20f5c71f8620a98f531c5b7855314f1531e2a8854f14ed52d65fa85531541526e56985531889519e435906928560d5c2c79054a88319e48f6543f96f2154c541492b9256224aa12cac30a8a2abaa11c34d161930d62a38c34a81f503c1a183491601503e588834517654fd6170955896fb2df42a28b6e9d4f1544a5a41819cf20604753459586860d2457e45878b0e165486c53d58cee17ba940d281298e150c5974111822205029e8c09308a52c76332866316394cb6385932ca6874d0c61f854f18b94f3e9e78c5f0a9630ba9e7c5492a254f068aa85bb093a22329d6c54f18714eae33b82aca70b17249c25395817e034c24f53919d3e34ca9c7c5470aa630da9c4d65b03fa080c526516d83da45b29c2c5cb1d3d29ae1a4834b14d54dfe5868345175d31562a0854918a94d0e2a4854b185935261d28d489eab199c7aa4d819b024d0c1a3834d15e54df62a98c2aa6d3153c62d50cb895e432a16ac63305a94d9e25485571add4c661a48afa9d3f04fc98c4d4f9d3e05646a75343869636025e8c5430a922f4299fc72703951346b4784d0a65b1c3c2dd50b78da215042b690b6a0f719ac83d5319826e00ca987c2e122b51a762a585491855119633184648d371a6c34e93d0a60b18ec56a5301869659fa971c4b11c954b760878140a58735c4b03954f229a402a4d0c5cd13414aee339830108a25b524d8c567136104b60a9812c93a30c04430927702f6274295bc3012acd09de0bf83010dd609dc0fa9244a24f4154a1191269197141c465527588461952934c55b075d495e04d8567038d48b61ac9069225243442b491e92c35486e2b69394a42743643de856923d305b480051c982de151c9804ee79dce13428dec71f210d46de33d9648a3671efc89c968d1b1705b41358d8aa353526c89c51158b9a43b287fc321203543ee345868d01a940a67528d5b02b23cd2810c6cd25b9407e33494b09cff15348a5481990321492731c3092b1937ae06080d1042533d673f8cf51e0a05747314cf59cfe33d26f4c51d0fe1379e6f58de9085610a46f34de9a03e10c46f44deb9bd640a421690209147228c0e450e7a54616ea862c30124c1414e92b939ca05b07c427a5025854e48241554fe7a43a539a773c13d1dcd3d3e0f694f09dcf1b1caae4e819afa0c426a0cd4725311e7611a941705c2211c3ce9052802f005c6a04e79802e59a273bc0172be539a600b90fa84db005c13647f3802e1fca6a8c0171aa1044e00b81129c97005c9fa45cf802e173a266c0170999336e00b8cda85af005c16b4185802e0612716c01728cd028600b80a09c3f005ca794e17802e445270ac0171c9535d600b96088aff005c2bf4d4d802e575a6a4c0172b7934fe00b95d29a6f005cae64d33802e5712696c0172459125600b84949a4f005ca754d1f802e53ba689c0172659341600b92b699f7005c95d4ced802e3b9a107c017041d33a600b91e89967005c8d940d5802e0352019c017006512b600b84ac8a4305b42904cb1869607f41ba479186961e424e8c8af0d4926c600b809b13864e7491091150391269e22f848a908b18d43838397132e1abc3588845281d03362a78397019a1abc358884527bd265e8c7943e923313f448c497b8b9a58824b6c671126d) (ReplayFast.packedGroup 6 0x39ae67e81551cd55d76333866916095d5ebab975d16255b0636696c0aebb5d5cbae578394623064553578193de1534528577f86920b9498e915b2ab219f45ac4a8b8cca0b9441c915b15155df62a78fd4aef70d4c1ab8b5aaef315a433d8976a8ff0e5ca3f87a2aeef487492281f10675546e1a4951a836f57dc0db9244aeeb026c1d19664aee75dcc0b2815b19b95dce67e815d1cd55dc604a80b4aa271b8428483d72a262682bb7c5cd21da420c30e573981fe5ce2bb6c71f041e071aa85c3a51d3d52160ac8ea88f3f3aa40a98f3885e703fc3cf950b05e546e68d2854723720d5c1ac948480c301847ea575194b624a45184e21ae762d2c3308b44999f5d444f7467f9c4219fc667576382be3942b96d7632e595dae33486611679127624e85baaed3587c10985ba8c8f17543235739abd20bcaa49d7390cc227ea1e0c3c129252a2654481fd14295d9e9168ba69fab3f54990c35906ae2e9a7eacb4f06a62d7a73cc6610cd229ba323c8af0c8e01f468b4deda64239e429b428b9faa3de41458decaecb0e8c338841d092e4ba2bb1c34506922ed2bb0ca310686288abafc17f0ab612d4211853aa91f034ca475753896252e2080c3011a120cec9bf81b5035e0402b96cb0306862c4a2fdc5bf0bf6255c2ef5391984a0d0c5f650a5aea65cb46484caf8ba632bcba04647915e193c32380c521494e169c89384a4531b6438b922911295d761a58a70879f0e1c1e790acae5b19843338c4eada75b4c1534a9bae5a31642a38abe87730ee454d55afab5e0d4c1ab8b509eb319c48fe8f590ca95d6e8208fef04ae3eea10ec4970ce20872bacc6cd0d9e28eababc34d06922a9a60cc1ff03fa3062baac62914b55d4e331866118915d465288203146148d62ec9234ae9f15346195747860234fc6579746a92b1b34a4a574da43a459c19d574ba71228b2ba4cf191e761a64799536788464d9aba3c6c52e8234faba2cb4b069a2b72ba1cc4109f230ba816c6c10d8e07d481650a58ba6345c852868eae8310748fe573f8d9a1b3c6324b1bae7e1994331866116355cfeb9f8b430cd6311ab9fc6670cd22c7ab9ed73913fd5cee332866919215ce6332866914a90fa627783e909e95cde36083fb07ca544ab9ad0071f8e093c7c4438b871613c2b4dc30502a14e2e68c80b4a70747949714eb3884634fa6b8ce5d1d6635c29b1c3110d8a5a6a97ac34d01064d8a71ad38b04a24e0a710ce3502be056471051ed8ce247b2971c5cd12611e9611187a49263519497180328f93092c4e2430fa5ea0c3c49845eb8bd61f242e585c90e4d19fe33f8ce4a71b08d483d50279f023efc1288d5e9edf1b1c2558e9f06211836b2b860d202117de7d8815d1d0517ce2f985f50bee409a2f9cfab0be63eda7acc2d10505046668b85a70232174c8524e418ad204c268bc6570cb201fc457497392e64e3468b82551edd25ce7d089731eb10156720825500a9390672081551d15441606d9104ae67479c189517ba2f60852b98c0e104195cbe23985b6861f132c1d4830ea0a34034828900b0d324122b96c5510a862b2207ec0fd093d4d869b0972bae0e0c4a49dc6610d9e0d3411a913312761d423b6c76d02d536566ca887c8987157428c94c3094e130c36f94e307be3d82a4fc6290b7e527aac2cc570a8e2af2955c55b25554eb69d69584a96752cc37355698a9615142a98ac094c7298c2a9854514cd298e5318547162d2a66ab48bf10a8e2a62548cbbd0aa62a4254dca9b0a8e2ff2556c5470a8a2ab2b94cacd0a8e31c2ac3cbf3072e2ffa512ca2509fe13f45ff5487892e521a5bed58716f95c9e5af855314e95bfe572854915d15bf653e8547171135466a896fc81bb0374b7f572386b25122b90c83f1012177435a84c4a2eb19e418897210d8a45d2b90d2fd06221fcc3629084877315441dc55698aa6151454e5319aad20d0c98c553f8d8a0c1418185ed07560efc01944d789ae54fc2a18c6e9cef35d473b8032ae3f0d44872571b8a9e2c62b8cc0e500d55c562a58bb68773150c54e43a7a5fa4d8418683a7077234faaffc5471819133626692fd08a20c44aff83c11a7d5c4e19f8f951a8d55a6ab48b0aae234bf430383110d8a0c0cb87cd130c090c3e1de830e944b289427c8a28ae1b0ed422857098dc6556a773c565027a3b9ab7bc2e922b55b6e0ff8b0a920f157448356af83fa17bab07c31f0c462492a49c3ad1a7d39de0bd8f4f1ced1dde1a58776a0a7414c18f543d8d82544a9c8c34306922bd29c2cb05068a2e9a6a6c6c12a260f4469f45e9a5fa19dc2f486c51a99498e6bd8cec9a9b54646a64d5186960d0c53940dd86960d2452e402b81ba00ac9c29262959f583c55545ef954a08145674451a666354430286c508a1179e97e86770bce444c2f783c127212b2e5659493287a304a8d3c0d9234d0ef636383bc93a334244e840cd89f20332b19c0eb2c6558962879624a5b31b4c96c41318dae04c2880c0d92201478607491e09b0f03846c34d379a6e45c2b48c6612db5366e3218d9a9aff0d346bf50a18ab24282903c0fd240d14b6039852cabc71b2cb484335866a5aba662ccc50cad42be2ac90ae99e3017467847738d521dcaa30c0592bc5480e15b94609f4b18dc7d251a78082480a734c4af1cd104c631b91a6808b01140984d6f895e35ba1aec0e72ded)))) (q (q (ReplayFast.packedGroup 6 0x170c11b812106221b1c00a8347285e4b6c5518143235d005635b8d810ce61b54373886f0f6621c43fb87070e0a2a1c4a181a1024a10ec00a8bb328b2093c8cd4a7381ba38ac6a841998c721b8c5398a9915124c7c36a86e710e221ec3df87d72ab60d5caac974106de0ba40cc913917814c7e3718a772286556c43d8fd52a22281a544ca9914e618e4371914322de21ec3eb979f06ae0dbcaad8639228621ec3eb88710f7e197c1c18b1b29422a2254cca730c721b8c5af9143263e21bca538a992ab65d9a98fca7316be18e41c1914322de21c4bae87bf1c562e9c98f83632d2a09ac33d96b317ed29ceb9385532c3218e453986d50dce21c443d87bf0fae5d06aac82e92e8219cc71594a115295d06371943faab60182539c6e32286556c43d8a730fae456c174943eac3318e437196190daa5c9c2a994a715321b9caad886f245a2a1ab93c6672c3b18e48b756198cce18e4b93916ea83f09ac82b52bb97fe2eb495d8b0aa7f31984bc646e5872e1b929c6c2e327194f162ae954e8b5716aca0f44078b7e101a89bc62d226d3b162ea8ec49bdb156c6f64acfaad22b3a0c0c01b030136ae33793c4955b1504556475f8ba65d02255c4ab0ebd366e6cd8daa9b77150c6dd50df868e437a45ec34327f109de68482769033151c40c486d81d221b20c0c0c30301161e38385868a7314e445e53c581a65872994c10f2651031600c80c4a6cf119cb0c84249a2f14342da45578aae4d9c68b83b7278952f6286958c988f18ec62351a9a0d21c1461e8663297a2e7491691a8ae5f15a4a6d56d78b9a41c28d4cb9d235231e2357c6af22955b5633d94c7847259229fac3970bc52bf6575969515f9123e15b848e845708ac32b453980f601fc29c529dae5e16ea4dec67b13791b96365883910e24a7437253618a964a9a983c26b20214bf61f883f50b6546a61ac9622998b09ec6624e2dadaa014443f4b1d8aa610ea52fc6e11c5918367b98fa7049e3f82118c60d046118162e486050c0e344c13c959a87070e0c97e8a5f0b92181437186072f6e344a52fcd910dc60e0cadc80530cee4bf49b0802b2da60eb21c1d709070636423bbc66f2599172636285c90b9653ba1c1c7770dc60c841c14777ae121b8cbd18061963a4c1c29f80610c7218cc9be954f29350186983853f1b02450c030887110de21ec9d387bf0fae15a461a8777298e529ca7b8a6323525e223bbc061274e15a48a1886f06c236041908f73046a298c80092231d36297c916972713e229748a7815b0eed297e57a855314bd30d661a8a9126fa48b4b04530796361b446c086cb22de21ac313863920d2530438b867b183259ea58ed529260e5034313866f1b021b443738061232a21c433d87bf202209acb4694c722de5eac9668b1ca60f50343138d810da21b9c43d87d7260e45bca6394a727ea5e22030cd8127fa46947ea866b00c14ed6b6b93b4a60f4c1c57a86631601582eb058f72aa530ed46c84fa184b23e8299dc0bd2a51031e59e85491655031606180b9018a031c99d90971389102e8aa840aa74301f403c80b9018a4e82a29c67528a551de1c297b2a0cf419ca3b84eea7ff0d2c9ff4e2b9c564a62bd7d6a5184a5a94bd7429586920a52bc7c6652f1d3506180833f1f2a3502bdbc3032af15ed62a58549162930f6bc6866318795686ad08c2f0cd62caaad0c6650cc62c52983c66b0cca2f023dec3430f793b9ead09306861f0c841878ee6880f1b6c11f862d080e505a4abc957282d5686ad0914aa8bf517c50657b3a5360c4296dc6d505f64b6abd8cc4b0cce3232bd7c2e316255eb664692d917c95eae577866b16f15ea6127831895675ea4564854515655ea62a98547187518fe31f969caf4f08d4a4a536186424d82b50d6a104915e963338c2eaf470ec46c84023872e008abd0c6672f3f19845bc43c1a5e20f046c856138cde09243069612af3b321c56b8203183d12768aa849d212d2c7658e86650cc62b8c57a92d916095e4e17482e315e5535ebc194d722955e3e171919aaed75e3c59086631695219643283baa9b71b841eb94daae275e4c553834717691dd6bb58774aa371994a8d550784f65c4a451c3110ce2159c36386c10d8a0c14ba39507012e107c451579ba6961152bcccadb0aa63132b69c2792da55e5e1c992f8af2b319c27d8c86af270d2c1a18a96af23195c32c85d308495e3e3358665189d399e180929924ee06d443f4e2badaa013c43f4cc3998638ac67c81551ccd5e36642866718810eb61d68e9e9c27056470943838b8e19bc97894f3061a0e041c186c12a0d49d602781409a2f345c03e88af24ea00ca9b3d3671d3d5cf6102973c8d5f1abca4a55858b7e17f2856c48121592a2e3308669168d0ee66c083b916462a2cac2578994be154457b5585ab0a15442a18ac696475e242a8854716455096a128a82af175e2c33086691601362eaee8d8b20b15e2e57e866517c9568636986d52b411dd66428665167109be0e7810902e61dd4137578994ca150c5335787975a15245d44c718a9e2f1a62acc5518e2150c62e5541aa8231cc2a18c5eaf0b07f40d34e799cf2080cbb5573d83fa29a2a49d4932e795e0ebc186650cd23072bc1cb110cc22c32a88c7d72a2154ee3338708a63f54ecb468baf0cce2e9a4e5c9cb263d30662e693ec95a33064bc1820515a1) (ReplayFast.packedGroup 6 0x17062ad93a50a71155e42286e487a7487427743cf87a60f3a28fc41f289913fe2b3841f196e509c0bf81831191125624a8d7486630bec19844c58da21daa1dcc6692f4d0ea60b7926c81bb18e4371955b01b904de11a907c81bb155c2e686e3002a19c48a1887110de206c83484ff01ba1c7c09b8711288214fc2e083a9186a266cb7989bd068e2eac25188c48753450c438881b101245bc2628661113e19b209bc0dd09fe155c2e680150bae360462384c52db25e2c8b740dda28621bc83485570b9a03741dc8d51126a0ee46a890630e0e1c1406e84ff0aae173400a8137128a465209bc5850ce247941ac8bab1282250c28f95af026e232c1d483bc8a3f450c438881b084e128c4c3867b0e26147c03443b981ba13fc8a1886f20d21b442ab85cd002a0ee426288c1126b2514a4048c197662eac4608a86877313fc8a1887b0fae21c43718361002a109c53a8a89229e0db48ca93a703aa0b6433d84970642407480b89351272480a06ec4ff228621ec3eb88710aae173400a867123ca1b342eb8d81195e0374262978b22de0ee41de813681bb360427f914310f61f5c43880dd14ea2a24872942489ff155c2e684ff0029230633085472291155e37180150ce2155c548871f21262304180924904f6264ca4791cf0cb20b2422195fc9183155c00a86e315221c7c849853f2882430c36886e710de41a4438881b101217045398c351242198433688c1113d29ce54880150aae1b8c38f90c3212614fc2e086d10dce21bc834887710922d3453945c19aa21702548c5570dc6005454883010f462aba548c6d10dce21bc834887710922a4454c9063169a0d2c1a193b315252d368318b4d2dbe51241a38bb095332a4400a8eed0dc60d842eb8645153229ce36886e710ee212400a8b4d14e646546bf86610cfa57fc8a54d7f98425a545d94b4da8060d640928bb29523005477686e306c21b4437388710bae191453a90ff151335448d28353152129d63668b6316d62d3453a86611fe9155e37186d10dce21dc424801515121c7c88b853f01ba35fc00a86e315121c7c88b853f01ba47b49bb86d10bae535c77383571cf25aea06ec0dd0aad311e2e1855695131b8caad8a890dc6175c3228361153236045448c470da21b9c43d87d710de41a443b87310aae50948dc977f28922bb254cc3211c952a2662386e30da21b9c438883f0bae191400a97831532556c5444d7f90b204945364a8985de1b9c43790691b020d848a591b9151229cc7f8854705c6303a623ceed002926861de89a0986b35441a583430ec60d5cb118a8e955f541caae4a9996d2505c5704a738daa1b9c4379069150e29ccb6f4a9196b62d4c33086d12dc12a26579963514e7173426249bda34a2a74b118a74932f5204bbc942a932709ec1b344958502387a0c0c5cd0ce215643d18099083e4284a41806908b209e4019818121f612549e8498b8fb244624c3d14310ee1cc48ca944b0d4253941ad81e10ae603ac84649458cf65b3cb5948dd85f619eca638318813302641d99336918b4e8c4de93308b875bf42a685c29183450c43787b320d21b441ac82fb098a588c18c85cd047e31f244fc6d117ae2a545e6856d270249b40c9889e8b8345bc33085c08cdb19b45ef47a384f6492446288c08cdb1314b4a85cd191113fe25784fe8b87150453d45c1971e2a0c5cb856d216a28422abd14310e24c348b7866115dd13fe65b90f90cf656ea262d14310e21efc1b1968d0cf609ac876443584f63fec100c68d06cd07e6180827b24ee4d9c7ca802f031101864c58e75107900561c1801500c22fd43718aaf069626244c38b75188e450c0fc886f2ab630d20fcc34b22de0d5c1a59143229e46549d3887b03f2080423687d72ab253dc34982db0cda1d5a1ecc3071d890c6e096831a80c30f6421a801507061b8c2ab955b00c21314a6786e32ab60e0c00a8a912c124f1427f96392935155e1c186e3002a4df4a1f84c58706005471586732c4253044c982d9016a0a9c912965722de189c4e24435870600541ec87050cc610d4371955b00c213fca6083610aae13148d487cc8aaf0f6400a84350706198c371955b09fe450c8d4886e89ff2e749e297ac80c31b8c03044c586da0b6405a825d04c2489468744358dc600541c18321214e53041b097332b725cac0278435202512b631d8be487b30e0c00a86e307b228ac25682171596304c27f850906423cb2256c3830dc62d9c9e2955b18365a545d743d9802a0e0c1ec96211c56508a1ecc383002a1b446008aa114564bbc3318c1c83430e5c262419983fa48aa00ac199002a5bb471583d8802b06643718a73002a556c1a583431b0223748d2863922864654437867b20d2585c0d0899b1ede155c2568a8e8aaf4ccc6c096170ce60d2c1a188dd2c46155c3b141a1a28621bc8348871107e465433d8d810ce61c141cb87a3267216f46c696cf15250056371955b03323604339863914e61b54373886f0f6621c43df8015133606841a382fb285e0d8cb4a8aa3274e0c6433d85cd0ad208e4b59923104d60cc40b6900109e652420d0c19914e600544cd8d811afe18e436a86e710ee1cc44248705128a2ecc0928bb10b9a11dcb2b82791ede12b495d91b710f9049633e9136802b18e436a86e710e220fc3838705072e265c48c87a32672178cb9084f70b82)) (q (ReplayFast.packedGroup 6 0xa946c1828b211a176412e8fe88517376c1458fdb1fae48d46e6493f8522189c24e86dd00da07dc37e870b0e3a596449f82cd227e451c66d825d1fde056c3c98e8e927f17bc31b8aca85231274320849d0be201b46fb8f8117323fc4148893f1b2e0fac81b4d9780da37dc1fe83f7207a3e5c8194b99a27e394c0b08511208124267df8f81049e3fc224ec5110939047e08f839d0c52123224ec90900da2e64b2a888d227e02fc125849d0de2365a24ec90900da2e640258dc1093a2234b2a86fd07da36226e0c06d12122e6489f888d017e092cb2a86f71b2f24fcbad815b1d0a095c7474d8989e213b425790aa973307dc5cc921d03852426484850f1212530c48481f70e3a0ffc2dd855d0de20fb46c48b99009638fc0884d8983ee1c741ff85bb0aba16d49fd8d889b1b1c3c15582ad058a50026c4d1ff022e0c426c1cf7d1ebe3dec6e08f791bb64f8a66dce7b1efd24260fb851112112a66b2d938903fe3052484ca9919b62e64484921d00da3894b2d8d83127e18c42f74d839532336c5cc921d121201b4712965b0de20ffc2f78d83212e006c8ff8f3727722a7a6c1c9090c862b2c1f685ef2cb62e6405e8151096639042754cdb9532336c0369655111a44fc05f80f9049617bc6c183ed07f236247f78f7f049e3eea6c4c15b1cf6365c1278e849b0724fcb77900d1f06056c34a8ea299b72a6478e87930dbe594c8b5957d02ca39ec691824f1a752a6654c8acb0bde18dc320893e92132e8c4848e50974705840b28cc697332e640a9815b1ca12e6670d81611d4924fe820816502c2056c6af8e532caa3aa22f7c5ef03fe24fa54cc6dd0c7a1bf43859658927f5abc60b48439e32095c786413b8e160bbc8b58227055503ce5d297a301e62a1442180910275210ebd180f3150a13fc09dc13b16d90c3e04884fe81e72e945cf841f032212bc187964d21f203cc2b4839315325a4491b8ba30b9a01a43708843066e43f2421c93f214239d400d8cda861f1984366830f108621044299133068e2bc43d18b5c953347648fe8b9f0b9a2e8c20bca9928dd03ceb2690f903de15a420f8671127e105c6c190bb266e2e7c24180f301aa520c9798ba2861f15341878b991dda2e4228fd2770d8a119a219c6b7283e363209dcb5d086604ec57841838d9e3622048c55b0ce2107c28f942703061b0c2d08090a0af1b3ca5b4433927e10cc5cf97b70cee181c2e48d130bd910ce5b6827716ba0ba431b866108661a8c33d867d174640a6b5985638b9a5b3a219c56310cd0cae366866b107e1ea441c932308660a6a09dc35329ee1f3c3df813b20ae0be4abc413baaf209ac1a994f70f9a41a43e787bf05c20d142ad893f0d8e0be436086c5065611640b68b7b0a6e14ec335856908461c6466d86a902765aa42a78b86861f150c2a38b87061e2a12804c62d0b7e17fa7bbc3d70dc23d8278dce112aea4fca749c431211e047a73dc15b02c2059473d8e372caa343a462c87110de206c83488c48e031b7c3804e1188b610a444244698eba1f8c2348f772799340e01d806b2d7a03847874ccda0523a4c4fa4cbda6b25bbca2e868e997733347088cbb1a0605846694cbb9c2232ec65e4e9385d20b844ff4e919d220ba41718b069d232cac1708c049b2f3c6c7498e951b2e4f9c7484fc994160d5c5144f8b9f1640241278fc89e37056c78d514f8f765812814c2e305c228ba24ec56109393c76bb990289e373c7c6d98f1b27ce3c7230cc61912e5449e13a82aaa24b44947c08ff104b6357a892d1251a76097c7b24a6f94de0ba4530429585c20a52892c25d04c2343a88cc555036e16d468d9604a1ff034c8c250f5ab6a53e40b1815719b93d560e58f55039135c6af580cf212133966b8815702c633927f9d657282a0a927c1cf8304ba3fca876c71d20f143769a5842486cf0ce41648366a1ab157c88b50c99efe097c6ad50c7817a487a85ac6d9224d41de33a9076a15b1c34166909d8392078cb28447588ea1a3a846cb0d21ba2ce280ecfab08d23eca4eec94f13b93d3617090d49e4b3c947a18f4d0d323c8a23cc2e120f50ae623c85828447088c15c8fd29b7336e475d8db925a238a27b7c6770b9617b27adc56d21924b9a773cee721653d560f195ea9dcf431c9734ec58dae3d6a73cc3b525f124ae49587169ceb156420f81869caf1b5c4994ca7994e4a9a725c67b0b8e32da6bfc6650c6219f46bf4d818cca35fe967923c9aeb15041729280823357a408c4d518ce6108c44f85c09a931b347aa43a986a615b41d4816f277d311e60b8549180930d62de90ec89ab1c1431490f5257904ee2b2813b2a2e1352011c6cd0a9e008a5a6ce572d212b3e20e9220955f4c4498e4aad8cfa4b7a54cd1252d212a46bda971b16492a1eab48a869513103c8fe4a87959e2ab4ba74541a9ea150253ad0fb21d91796b6385e494e709e42e045578cc2153c2ab49bd8a9e2ffa050cd490141264e338841d07464ba24c3c32129e525162e690fb27d925062b3809728a1211606e866d108a1b8c190930301ba55e418981392e8d24d613c8924812319c484e865523fa024400b48c982f60cfa460d75f195d227e8568654908b19c406e86e323791b9620e80328cdb026c33885672c1e249418f89c3038e09d413c920d021e0bd4985934908ad15065fe854117fd13fe28f86c309fd) (q (ReplayFast.packedGroup 6 0x9bc55b96e305ca0bbc2a4968f046a0d841a98f648a93181429f94e9034a031c14294c90cea417c8de88c115b6503229cd4bf282d0696aa381a518861b4429c80c705c21c1caac87d110e64bb49e741a5818e14e41708c510e0e069411a869d2a8e4f3c4de836d0fa61cc4a0686270c7a3a1433e9342834b031c29c82e118a20a1430287032a8e26f414a826b034a0bbc1b08f6488231b6c1ab867d26dd09be5a8854916a9060e04d841f0cf232dc32c86c304ea593420880b4818f2aa4628851b0a72060c62180c7149e18140c887072a8e1b54373887110de1efc3d98277159e0d4496d90592bba051c13796ba9553060c0638679237a1812548d1431fc60d4c438887b03ee1efc3eb925706da0b640b6959d265d293e3028a4f188619e48de4a4f8c0a293c29c83a729ce18d46234a4f8c0a293c62883a7108a135a527c6270c0a293c31c85e90d39293e30283a7108a181427f968f21ae265c5ed8bd11125060e0c180c7abe25bfc06387070c0a2aa454884ff149e0d4487287cf17a31efc6c544b782fa12dcb26418383062aa255bcb610a922d920c1c6050cda060a4dec605069e0d443758ace8a7357b44de8bf283074f3c30285390d3a19dcaa38183277a4d0c318823f27d23dac55b4183aa8e14e434e8bd10a7e4b549e78beb1a261b64302870702fa4e942b4927703052faeaa386d9279e18143838beb274a0c242b48183956e060a5f5c5390d3a2f4429f92d51a252f4632191129693190ca064acf959e31c45dd4acf8a925c5229cd3cf0c0a1c1caa386d904ee2adc29c85690307568caf687030e0e2fcc0c18bfe8a73551c30293cf04ee2adc56793430db218dc29f92d50e062d2444b8731274a29cc23b8623053a09e499f801f0a712d2629f92d50c0a1c5c33d86730b9a29ccb0b96b30caa188c14e8423267d2bdeb2b84232e4a2b6e37b94f2959f1b64302867d1f4a51241a786eb156f0d641ab978694e719cc1569187012a29ca554d2810c0a19b46284a9997a255aa527caf70a922bea4ecc6d90e0e0d6438b91b3112518169af8ea706ae2adc55487072bae43942f7c7cd20d2265a2eec71f26ed14ae2f78a4e88672a64ba543a7ac1e270c92b810f074d10462b38411196614d21d3c3a70b8e4214978893500650e9e1d58ace8653328c33289292a4e41f2041c0832ab62faa146c70d0e16023cb5f95be8107308c4ec8353074e020c56d828d169208d46478d370b9231ac3678c931252153ca298c4c851b308c1a98343051a1f3c194428d81062b6c1468c8f0a561b346118353068620fc3df8839192659e417490e50fa61f3439890690d4e19cc3368433189a10bc2ee452b8cc2324a146c08315b62764302408383220a34bcc8c350f9e020c5a48c931916569c6474083986a1f3483487cf0f5206441469799189a0e9c6118353068608d4170866b0106323cb1582970d5209ac2958716986b308c1a9834306510a36611835306860a34194d0e519250a361468c8f0d9a064419187cf065231ac9998c930cc23fd463f86b3895239d2194c7cf051a323c2a895a719250a361468c8b16910a361d38c2306a60d0c98782350f9e1f3464787bf20d200ac635967f051a4954194816f0d6631fc7258716874f30d41d38adb18460d4c1a18c9321ca1f3c3e6883f0f7e41a46458c8f2cf21984ad385df2f3219c42194c8b98460d4c1a18c9321ca1f3cb868c6b2cfe198cbd18c4c874f308c1a98343186a0e9c64982e919163aa4b868c6b290e56646264c8b98460d4c1a18c35192643943e690690f9e1efc41f8c8f2cf219842ef867308650e9e61a8c2306a60d0c6458c930e3e0ba487287cf10120e9c64786cd0cc235248448c4d0a7e445a1d3c9d90cee5c341d392ab0b9231ac63f9711061651ca61acb4918460b8498787cf0f520d4c1a18c9305de215c332826b0536020461a901123b25b446ed4c3598464c3c3e787a91926215c135866505c21f4c398883f0686323cb3c8de50656177c33d8c3518993d3665296a89e1b0ab403689c49c8307fc7204ea98d9e5c346354ea58d9a4e3274dd1e521f512ce27584ed096647121b3c30106cd1a4e382906b0d265562747c5312c750f2e8ef83cb204617e47d44e858cca48f2716d6572021331633b85c71ed609ec6c88cc508b238b273dc6d9063256ac8684e4189f63b9a70dc2512b0937de42e95489bcb19a4aa54dc18c765e3a6cbd58923d5360e7a68c1d05c62c3266dc2e116692e66ae88b9904c209647cd4b999a76095c691493f81ca0384799428b9f36094c7b2411f823e0a2c190449da87a0c4208fc06d1bca036c24e83fd07ee405c8098041086224fc72493c90e8e1d2c88d87df100a10041f5901b202a0de408f493f87fa405c0368de507ee404c218804b08020fac84b901b202a03dc1bc8fe10d3e123440087df27e23dca24ed01902c2056c72496551d350a2e036828b127e03e45cc849d2a992e66145893f01f2405c03680f72bce37947b983f72026485421887470fbe10041f5901b202a0de49f8493f851601b46f28f73212e013402590131c92058480c83fd08020fac80b901b202a0de4b2f449d87da0fe480c8de5202e404c9f39014852309747f6428b927e0a2c148849d0c4e0c441f58954851724fc24e82910c4e0fdc1fe86dd227e0fac8eb86272ae654142f8806d2cae) (ReplayFast.packedGroup 6 0x4412078c1d301c63714038808912ee3ebc06b8057006a05cc7d8859902ca02dc8a887390e7e1d743f7878d05760d5493591cd25823b040c88e83066e488a071c9771f5e035c07680f101de34847cc8f0b06d6074c0b98fb1016e000c071417389ba2b6c7d540b78b3205948c69150811325dc7d780d7011209bc7d880b71a4205cc6e280f101de3e64785859902ca12341ae838d22a23e9c39f836b03a6599a246c46108ba116c7db8fab1f5a138c272933c871b05cc6e2838d1f5201441378fb1016e34840778f0b02ca25dc7d7859901e23e6404480d706ba45447de87410d321a7c4028fb71f6a122c8ed8427258e180a1aec0b71a4200e47a840e382ca015c0e9835d01c50e361378fb1016e34840b98dc501de3c2c0b289771f5e16640788f99137a340c39f87410f1a201430580b32e620dacac48fa68417116c7d64173811202e406080bf02e63c2c68280b71a7105ce05b8d21006a09bc7d8808912ee3ebc2cc915102ca1cec39f87410e8a1e34402926b1d8205cc7d4820b084e10ac5f5420b92ee3ebc06b80bd2792021c2458e3b08b6293a0b9c0b71a4209bc7d8803522a21d04402873b0e8a25dc7d78599011202f42188e711c224f2452f40b784de3ec404489771f5e035c05e80ed01ea3714785859902e63ea421880b7032206740ca8e3b1d8223046a38fad0a36116c4c593f2816f03b46e289771f5e05cc7d48431016e3eac1378fb101ea3c2c2cc808901ae39c43a4874b0f1a201424580b3207e056c2738e8282e702dc1f08faa816f03b46e2807101ea3c2c07b8f9904de3ec404489771f5e035c05c848d1f520134623842708563eb41c0838d2cda3a3c28d8ec1032a073c05b81730206042445c84e91d0502de22e805d0b321de4887876f100a02dc3c391f705be082a623c9771f5e117407a8f0b04de3ec404491e110021ffc88d87e70e8a2f4400383c697a303b46e280f51e164f2471d80d7017a021c5e88191032a146c61acd471d81123607a8f0b01da37144bb8faf08621fac8f0426f92ee3ebc06b826f1f5602c46e28c3501ee3e646238fa9086210047da869f0919311e1fb8c34988702e406080bf1a0a3e644bb8faf01ae218c171848d8fd6123261ac0b90182022405f826f1f5630d47858d051a7130d6690897715b63eba611cec117d759bc7d64bd181ae02f49e4808725ae297a56dc4df1533361c74149bd81da34847d580d7007601ac39c89771f5e209e3f1937489ff03c47c9426f89ba02260448fb312ee3ebc2c884d681133ecc0448fab0162371413784d79e160ac607d854884df09bc038805d12ee3ebc22f80d703aa0ac40cb911d0e9e1ff454c91230916348421580f71f5a26f47cc42b184de25dc7d7845f104e348407b8f9905623e4426b8801223613fa26bc9771f5e035c245842b09ad209e0ea89771f5e117c06b80c115322004413848b084e10ac2188fad1f5255c49aa4a9980ce07dc05e873d041a4ac24eccfad06fa10acb78426f9f6e27647cc80f701f63c2c02e89771f5e09bc341888110021a1c436d11b2d0509be69080351e1607547db807112ee3ebc22f80d710da065c88e86950e72446c7da91511f620fd413749d980e201744bb8faf05b20adc34c886d1e16152607a8d38816303c40768d3881133ecc4ec80891f5a02c46e280f10a9102c67d989d901123eb40588d2101ee15262a48f98816302247d685491f3203ec0584549856e0ac42a48fb6816302247d680b112ee3ebc22f80d715321ce43a08825100a5c5a55bc1951d812a66785803500ce2ada044c9771f5e117c54c88010ffe1cf43f3874501123e6407880fb01ee37147858d21006a2ade958915115b502264bb8faf156e37142158088956f0b640768f9312ee3ebc1ef92cb1f512a664bb8faf01ae122c21584291b8a3ea40788ab71f3127664bb8faf1f66117c4ec8dc501da03c40778f990c16348478589771f5e035c54c816515b73ae4567c4e11f612a6602b88010ffa1cf40cb800300d5182e4bb8faf2c665b947db8fb50c165bba4ecc9771f5e3ecc22f80d700e22a64741805903be276254cc0c1017e02e454c8f0b01ea5c2c69c4ab7adca2aa61ef8fb495333ecc0ea807112ee3ebc22f80d7153227663f795570ffa146c24584270856276254cc0571a4203dc1f68f6294bf38ec527c8c11f5927662798fac93a70674883958a937b19447c889d31ea125de07f80f926c902260448f50918306440ca8ec1021e4f62302d1610bdf0a242a4c6511f2115069cf8ec089ff4a5426bc6511f590efe26f8eb884df34849588eb909c20f2c7d5420d9e16348475c815f0f2638ea0d2c6cd0cc221aa071c7fd0f0e038c2cc820d05d250da063c1a50ce209bc06382850c0a1c1c2a484ff0a820d5c36c83bf09ae55046ba841106da4dbc62a87cf0cf617343d495830cad0efe1378605034a031c142854909fe1b642a083571a1219c438385c720be550438f8d7508224dbc62a867b0c7a4ef49f7901128f60efc52f4549834a09bc2a485ef04de031c38385411532135c1a886d905c2229e7f286c3914e4dba2f7c26f06c217bc2a08a9906a2150406382850d3b0b8411a82ef1ec917be13781a50a93152420f86710e0e0d644ec867b12ee19642b4826b21a24564b46454984de069406397870bde11fa137c1a5018e0a1430294c909fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9c69080e5037638ec0d88ec1020e064400c8fab08ba01743258f911a72442c8f78fa6804f01b40094019802601b4009848301123c2c6908019004e38ec68c81bb222219e444485f70186110c38885af042d030e888804f037634648e084c923cd009e0138d208033004c0448f0b007e006471d802782aa058c5678e82803306ec10981e507ba17da009c0191f52009c0f58d210bee0f746e280891e1606540f18ec103d23ecc7d5819d1f5a079c7d380ed018602e406f819b1f4e3b0432880131f2107ae00c8fa903b700fc1a0419d885637a20cac0271d0603b400c8fa91b8a022478581951f6217dc69083f91f6a0f840ce92591f4d06767d580210172016406f807103ba06747d98e151f6e17cc43693e4833b3eac06f858d033608f44ec419b8e263eda0cac0191f5203b40138e8300b2371406f80891e1600fc1fb8d2102aa38ec8f78fa7042657ac3dd8191037a16942d78ec10e223ecc084845f03b6442c7d6864b1f21009e0448f0b03ca00647d487931c76009c2708fb102c602c61f08d20804f37140448f0b03ca1e4c71d803d243a3b040cd80ed02a2009c05c80df1f56017405893931f5902c60448f0b03ca1e4c71d803d243a3b040cd8151020600bc00d802d032a3e9c0ec910b1f220b1468f80b0832b07940a88027291e33ea076c03f00323ea41a08d3880333714218839309060224785801901da06748f78194833b022478580b91a4210c40ce8285242a1d2c40288850b0a35c20cec0891e1647bc7d380b91a42015c06f8071007e06740c88e710e860bc415787ef03ba0764741921d1d8106760448f0b23de3e9c05c8d2100ae10c406f8071007e06743ff87fd0fce0bc415787ef07aa07740ec8fb325963a0c76091451f590676442858522f506567d3807b00fa01fc81d8ec11f220e7c193894881db34e400ccdc501c600640258f511c7603b47da85d91ec610c402080891e1602e40ca819d1f561f7c1f583a109763ec20cec43101be02247858747100239c424581910336161432e8ec0832b10c40208379073a209c3ed40ed88020fb47d893e71f5502e6230845f1f6e38547d94089807e022469080b91d06054c4468e3a81c700fc84b40b98112348401f80b91f6a100407640b981720224690819501c60ff47d741958112348401f80ed9f6205844278e3a81c703a40f584e107ee137c7d58fa91f6640749ba859122362004b72888109163e6434a84291f6e08f47d640b98112348405c8e3b02c23ec41fb8fa91d8238ec0c984df1f660ff41f58faf203a03a42c8828900da371205cc0891a4200fc427408981120c32058c071050619441428fb7010a0b0c89040898112371403381f702ca3ec41df8fb303aa057c71d8eb901c208348b3921d09c2030c0678ec11f5640740ca8ec11f6602c47d480531a7e0ddc1c083c71f5a1f9428e87e7082902c67d3803500e2015c01f91df0fca446c3a2911d010a0ad414282f11f31022636286c100ce07dc0b28fb1077e3ecc0ea815f1c763ae408680e100ae013c10681f103d63b0427080890a120442044d01d1f5601cc7d3804f00f200fc0c88089045a00cc1bb83c72236447415a82c31f323edc14e91f281133eac7c8910b2dea00449f0403f807e02c46e2403f81c63ecc1588f0b12ee3ebc2c8845f01ae02e424587ff0e8a0224043803f1ea102260768e3b05623c2c04480bd0322065461a40b992ee3ebc21880b91f5103b64bb8faf01c63ecc1588f0b0b22117c06b803d033a0a247d480b922a6021a05cc08912ee3ebc060842708564d547d640898a3603b41378ec1011237140ca84d68113038c04486c70a3609bc29e8ec101da02e40778f0b032638ec0278eb284df02240768191218d03b626b80ed1b8a25dc7d780e31f66117c04480d7017a07dc2c881d52d363a0c1448fa90aea20b43c782091d72056c13742898862454c73840ed811202f4b4d89771f5e038c7d980ef1e1616440768d2101ae3a0c75c8d850f161e1c39e84691a060ccc7d583df1f5103c60848e8281c702244bb8faf01c63ea407882891a425af439c873f0e821f8c3ae87d90f1a20149ba8fab09ba139c7d88e830576499c7d38ec12d86077408d8e3b066a3c2c68d851b0a624fcc7d643358b324734708819128623eb2144c0f101c63ea404489771f5e035c05e80f701da03d419b8f991b8a3c2c7d58071086213742738fb11d06166402c81d113a6480c71d8fb705121d1c3a487610f1a499c6c28ec10322487a144c0890d8225dc7d78e71242a06440ca82891d823e4419a93f681e303c407a8f0b066e3eac26e84e71f62056c741433781c63ea40768dc5008225dc7d7843126ea1f943f3874517a103c604480f101c63ea44bb8faf1a420cdc7d593750fca1d1406080bd017e3ae46768dc50862310a19bc4dd09ce17da071c9771f5e038c059845d08b63eac7d683df09ba139c7d88e8307c234842fb80c1017e02e419b8f0b1a0a3e4a19bcd2112ee3ebc2cc83330e721cfc3ae878d0296499c8e681032ce63b02199cd21256213fc6e240e381c6022405e80bf06020d7a15dc08924ce0ccc76040f1822e47fa071c0b9018202fc0718f0b1a0a1522071cfa701e23484071826f87ee3ec2071c0f11a4203dc7cc836b056a074c0718dc512ee3ebc05e859904de05840ad8e3b0f263a0a137c071116a) (ReplayFast.packedGroup 6 0x3b47d48faf000e472c741800108ba116c7d58fad07be0f8403f80b91f25000600380b71f5600040eb8ec1026b429c90b40b7800a3ecc0f480ed1f523ebc009803f07be0f8423e8fb51a42008407280d5055e04d2000cfaf002600040088739016e5c6469040b7a2aa001e0768fa902e63ec47d78013007e3c2c00383e107f2213c7d58fb51d0611740e681d1055e00443fe96e528023e62008c7e30eba0f1c008912a800f3ebc78580ed1f52014c0b98fb11a4202dc00381971b89001e074803f013e109c2208fad08b6122c40087ff0e7a1f9c8a88007082502de6908faf1e1600147d980ed1f5205cc7d88013032200d46e281b51d82073c81f80b7288e3a0a01ac0e9002600d4958873b0e7e1d143c68087250e49ac2138c22816f064469080051f6605cc7d88faf002606d476081cf207e1e34273935b1f5500160768fa902e63ec47d7803f016e06440028e83109e348415982831e150ace00282b1a3963a0a141c58d002646043c5878f0f1a204c402935b0a0622047d5863b1551001605b81911f5e117c0b98fb10b1a03b47d4801303be0ac469082830eba0acc8958f0b000a35da158c173028615a407682b11f5102de7d7845f02e63ec42c6856901da3ea40298089016e3c2c84a8e8305660a0c69082b187c213b2141c01305060ac45548faa8567077c009875d104a499c2ba8ec10a36346a158c0e508be16343fe880f092218ec281428381ca077c0008469281102de0b9856901da3ea405b84ed042b0f7c1f08d52832f022400992dd156e279a05bc1d51f5e03a422f81731f6216340768fa9002600fc4278d2100ae0854440848b084e39846e28071006a4ac405b87390506065a10ac0e9002620040f6c73d03134dec7a840ed82e63ec47d78013007e0ac47d9858d08be03b478581891d06213c69096bd26121d040c8880505be22120c4c1d501d2117c2c68013042a15d428d81891d82042493391570ece064440282df09150626009810f05660b7c0c4848b03da2004a308fa70ec20d6c0a642b3832206d41448dc4842b03a40098829105a200c3c7848b05663612076c03f01da0ac47d981731f623ebc10a8e830b1a0e4c044801324ce0ad43b3860f1f56205c39f85032d7a34841f68fb52ac20b5210ac03f03ca213c10a42b185763c2c8aa803f05763c2c0f48faf042b3484158821485770e4c0b9803f05763a0c42784e708090aee15d82f18336348215dc1d11f5e05cc7d8859901d2004c01f803b2d7a02dc39f87410f1a20146c2819105be2214249846105d23edc8d18f988567064416f41739f5e00fc159817304190ad6854937482e70ad47d48f0b01d2004cb5e8741100a0aec16f81731f6616444d342df807e109c218809f1b890aee00982b51f525af439f878d1e1603a40c892051b8a06d476081cf041216440b98fb2856b3c2c074801307ee0f746908fab056a064415d8e8309be3ecc0ea859104121e349ad42bb87ba3eac1fb8d871a410ad61ee8fab07ee34840298f0b011205040868a9885673ebc0448013007e0ad47d4805307ee0f741fa8d211f560aec8df8141212a3ecc0818e8305664f3215dcfb500423ebc69080e5002606440dd8dc525621cec3a292871f5a0e04a7942b5856a455469042b5802600fcb5e87390eba0ac410a81e503c6010c74142b1802606440dd92051b890a0e15782df05ea3e62137c58f2522454211ed0951d05086e0098445087a371400c8fac8433443494a41db80264d6c6c3860f1e16499c68d8ec0826b58b4076cec1035e0862044c1db0a123ec40768faf0972004c0448fab043604d48b883f91a424d6c30788150a0216642c68f0b1f6607a40d78ec124ce0544741421b81da14240ed80891f56478c7d88faf0972004c01f809f1b8a086c7d483f91a424d6c40a85010b3216347858fb303d2085210dd375008210c42f24089a3c63ebc25c8013007e0fb41ef8d211f52326c8b8803b2d7a13cc04f873b1f5a379c3ee808883b7142407691e304360ed40ed95090e0259e47da41db8a1203b48f181db04373ec47d780131f52103464d840309e63eb42148a330b3216347858fb303d245c4b4c420d911a34820f5c1eb2d72295a0f5c62b2ea9066e01f888c81db03b40cd8fad1f520dec25c8013283607046e28041085a0e6c3ed87e10fc61d0494a92b11f5606761f38d208337478c0cac03f020d03b68f1803f01da041e237849e81db0fcc69091e3007e0f6c7d584cb1f6212e47d680ed1f6611cc24f40ed86fa004c6bc80191e16030e68c8dc481130dec1cd405180323482021d2671d8100668ce92b08027022478580191a42004c7d881631c76472c2fb401380263ebc1fd8fb51a1a00660098faf07fa004c7d780891e1600642d48fb31f620fcc7d483ff07ce3ed47d593c30fca1f748aa8e3b00863d42013d1551e1500660448f0b0032455471d401981123c2c7d8815724223a0a009c03f0032022478580270426004c03680891e16079474180131a4217dc0aa85af1c76346483c9110804f022478582170033004c0448f0b007e06ec71d80271a42055474181e50436004c0448f0b037638ec0138d2102c63ec40df85af0e2200647d4805108960a8c69c40198026022478581b11d8206ec71d80271a42058c7d885a51f6616bc2c280191f5a147478d401981123c2c00981bf0e22)) (q (ReplayFast.packedGroup 6 0x122c22f846108b63ecc7db8fad286201fc3028ec11f3249ac05c8f0a8043001494b8faf007e027c000858501ca0082008c0431f5e009c01f8001000a223469084dd0a0e3ecc22f80112e0e3ea2021c3e3004f3eac01f8001111a34840098519004e3ebc2d683ef0b460fec7858fa9203a3ed40708f9d23ea07aa013c03f111a348422e80111f520fd46a94011800a00042c2801305be5af48bc8884800b00042c28013032200146e2804f037606d47858ec1039e00447d480271f5e03a4104878b0e7a5af40718d20804f00447d480051b8a06ec78581b51d82073c00081910b0a004c0138d210076038401ac2090f161cf4035402787ce00047d5849700223ea41bc805d000a37140da8ec100e6013c000803f004e112495f85a11ea23e447d9804704424f0c3f28723109e03c2013c3ff1ec500460028dc503763c2c0da8ec1039e06440008011004e0fcc69040278b0a004c0708026802300146e281bb1e1606d476081cf032200042c280131f5e03a4104878b0e7a00440c48d2080233ebc01a8fab08ba00146e281bb1e1600042c28013032203a401f8010806b02c40028dc503763c2c0da8ec1039e00042c2801303223ebc0748027841207b43c54021884e1104105848a800b00040c88585000a3ea40108d21004e3c2c0218faf01b2004c95880350e7e3ecc3c684388087010c76080271e16008469080051f52000403d83ef1f6101ee03d80d903221614009803f25621cec39f87450f1a08248c081d31f663e9c239826d19d23e448808f988087009c04080010ac25222013c021035e3b04158810903ae004c2238d2100261ce49584021804e010c7d78001000a3ea4010803f0322161400983e11f561174008c011109e3a0a008c1d11b0a00443c34043800a0fcc7d4402181be001e1f98fae800b001406c80db004e3482002c191000216140028fb100423a0c00383fd07d63ebc7d5845d0511001e0c88585002634849028faf0b5a3c2c0038d84804300147d8800103221614009803f09be3ecc4278d21240a3ebc2d68f0b03aa0824003c78b0e7a4ac2002c03f000a3a0c003802100833b04000858500264ac439f878d24d6472c7854007800a3a0c1c9819100021614009803f035e3c2c0038fab008210c42168faf1f5a213c690930925623ecc39c873f0b421f8c3c682090c9202cc1e540418082004c01f80c30043213c6904007835e3c2c0028e830082064400085850026001c21380870e921e3410481d5020d001e0d78f0b0082064400085850026001c04387430e921f643c68209016607547d9934726f23eb2003c431085a3ebc0108fac800b000402081910026001c3f48749000a39c40438fab1f5e109c2168fad09e6146c0108ec103ae14a2010c191268e06bc7d98f0b26120672003c19100021614009860f0f1a499c6c28ec1035e3c2a002c37900821614009937527860f1c94a8faf1f6602cc2358fad0b523edc7858789050a4ae42f78f988003004c01f8001000a3ea4003802103220224213843f1b8a01040618d2107ce213c7d58e830086021c3a387430ec211a493385411f65010e0008013004206440448427000e10fc6e280051f5201040618d2107ce3eac01f884f1d06029c06d91df1e161fa40d7860f0085030e95880d9240102260008195000d00860038001007e008421f809e804300fc1068dc50002001c23780051f5200841f28fab06f20364009803f1ea2127c2139161046a4e5a010c0671aa5001e000803f0042213c0038fb107f6354a003c0c31b8a022401080ed000e00fc010884f000a13dc20480c31b8a34847d4819103763c2c984810789ce3eca076c04f2129030e0038fb5007e008442780051a423ea47d6837b0026036421693970bb23d42003c03f0042213c6908fad0002004c1f28fab000e3eb400083e51f56118c0028fa9007e00844278d210076015c03b8079018606440dd81b51e163b0407091512612073c39c8fb30fde11cc0f982af01a9030e0278089212a00867d680051f520004009803f1d06030c1fd83e507fe3ec47d58d210076008400c92951b8a1fa43f6809f0c1e1d04213926722a21fc47608f0b0a36078c1e440c38186012c6a940c39d063eb40028fa90002004c6a983e71f564a543f287e90e8a183c9338ec1018606440d781b51e16371402080db278d030e009800107ce3eac94a87e90c1e499c760808925b900860028fa90076004c0c891a71b8a06ec0da8f0b1d8207ec8a840058002004c1f983db1a423eac0028e8300423eb400c92951b8a1fa494b860f036a010a010cd211f56086c0ca4005800200fc002843d020d001600083db1f560fcc69080131f5a001401081b5000d00860099297000f00646e24005811204340298141007e00041f88fb50042472c7858ec1039e0f6c7d58fad08c60fcc69080e107de3ec40098191000a3ecc23981f301aa0abc3a6400584324602000cfaf02e63ec400085991e16472c0768fa90026001403c807f004237147d68fb507f20f7c69080191f5500167418faf02e63ec400085991e1600147d980ed1f52004c0038fab032e0fe469081db26b6146c30792671d8214c47d687f10032109c06141979d0605cc7d880071f5e00042cc840b1e1502de24080d4800f3ebc0768fa9000205cc7d885991e1602dc22e80b91f560f7c1f08f928003) (q (ReplayFast.packedGroup 6 0xd24157432783ae59c208ac68b02290c4e2a8893a8463172c11842f1a532228a16fc0671c690b56258838a857718c46ca42b58686484a159c66321c50ac61a59784855f199492f4289ab2e5e52141c5d3079d09be2a7947e847b173432342259a124dfa10dc6630435088eaaa870d246508863df941e843712149b04219895e4d3a10acb9506ae3052106c6a926dd082e0b7896724a908260738222840f1b6c33e81fb86ae2aba0edd3f91879074e1a187090f8e22f494792550ae608947e941cda9ee0d24a0c87ce81875a84061419983322f6c0e981cd17c1074e0cc8bdb0dc6037442281d317762f74a4b8393072e45c4023419b8c7a5a720ccc383175a2f845ef819b03322f720e6c1cd0337076c5ed8b55175a2f7c33082e90c6e066c33d81ed8d46563c42d419b833607ae33985cd0dba195cb2b945483374c640ed819b17b5076e31e8bdf2d3a2bec98c82ef0cca2eb41708b5506ae0d84652908923ea0ed406341d397c2074c1c18bda83a72f842e689cb175a2d5436a89510c72211400a86e7232a1b8443d867b0fae53dc57d867300ca1954b2b8625070e261a0cdcb5517be2eb4174819b17c21b548b292ec8337074c0cd85170c82426a0e9cbad16aa2f7c17486610d9a01420e6cbdf0c6e2d545ee823f0b7e272c762419b94362eb4869821726ba366c0cd8bda833b4cccac6419ba1a62f7c5d682e90c6e2a3c1a58b5524561f4c39886610d4e120c351867b0d9a272c1b096452e923ce429f93b505de1bdc849419993964ee20cbc67d0c5e53920cac3531849063606f8288831306c493140f381e62bc20b9c2e91381050638492a70fae120c1ba81f723a504d6af49208820f28dcb3189ee81e708d45cf40f181e62e42076d0fb1ff5039610395ef01d60dd2071c4a311890386bc8948f1d31030e11f800081730d4c87240b3a3aa45f411340b1869e4924a60409f8cc2199404f9493164e13f436892ed10f61f5cbc1869315d5027e33186610e0a027c36892ed10f61f5c5fa82e921ca456c1a792491779027e336809e814f488420e89350e4d027e04f80a7016249ec43d87d701661b4433080c31586302c0fe80b881871b8cb4b86e881731984382922b181502ce330927b10f61f5c51586610d262832058c6610e0a13f436892ed145621ec17487d722b60db41198a1c814f19843828a3b15721b44976887b0fae0664600409fa1861b8c776871e813b1b4ca5985fc810f2a0c33e8a8080f7025415440798abe4a32027d6a10001011e62f8b7f17fe013c0238b2500f6316c33b965900f101ee5ff8b7f06ae031c5ff8b7f05d2198436696ab178e0c0403d916b0c6e0c44043913f2e9a28e46b892590113357ca428f38810f45ac0278301061a0c4437d913f2e9a28e46b892591e3901ee0238b25018e2ffc5bf82e90cc21b34b5593eb178d01e662e86312bca0d5c9f4404f809e316c63088451852199c5bf8bff06ae03740238b25018e18e44909195068619ec4e88bc6809f0e0c630404797fe2dfc0278bc706a2031c03c8c5b0d9a011ca65407985c22dfc0278bc706a20d2436c88a6809f011c170804f18c21b2c5bf834900a3031ca66404f98be0b943328b7f0692031c02794cd16fe1b3462d863d08223172027c0c706920a1417782e5065208d4a068c5a808f199462f4043ac1a33da020c34905c200fe1ab936e8077117474940278da241fa010c63118d900669d78d2a802756bc008c4fb06d1001e4218f38800b454489691cc80030c4c0008005000e3ea40088e83021a004c7d782df11964fec690802724ea3712009c0191f560f941f38d52802300647d5819b00223ebc1f28d528023066c6908011021e3b040038fa9002607ecb5e401180763b0402082f11e16001c7d480111f6200140008585002600fc010873f0f1a49ac6e28079009e027c0a084ab077a0c32020c03b1d82004c01f92670c1e1cfc10680071f5200140008013007e5af49588faf1b8a16c404e9079013d00ee09a80411f6600447d880191f56001c7d48005000216140098f0b0b6a0f9c690803b004209bc39f88150a0212e4853818d215e0052020c005214e4fda010c03b22a100660008019000e232a00cc00500423714027823d0022050c00c803f000a00846e2809d0cf20f140038fa90002004c27685770afa0f242d08ec1056a3eba010c011078a00140008585002600847d780411d0613b42bb857d0b52351c78580471d81010600c8001000e02042af80410ce2115200cc0431f5a00fc002809f1b8a004c00c820c808700fc002809f1b8a00847d783c50002161400980411d06010c80e85a91e16011cb568ec0808f511c9354041800e3ea4002801327f6348495887390fc64f0c7d991450081010e00280111f62001c7d480010b0a004c8ef80430fd100860038fa9000a00042c2845d05be037c3f5848a800f001400982151f5600847d792971b8a011c7d680510042001a023c0211f5e0fcc6908381087a001494b8dc500a6004c958873f102a011c25c83c307e25032023c0111f6200042c280130a01008610a8fab000a004c01f802110021cf465a8fad008e3714958820c808f110404f4021842a3eac0088fb108ba001400085850026066c69080e50042122c6e2842725621cfc021c815002a140a013c01325621d04402873f0f1a036400280010b0a) (ReplayFast.packedGroup 6 0x1c7c31c914322de21c443b886f06861cc483480cd008e0d0c0ec86731cce3ca4ad78b512c462f120ecc38720c103363338397019a0d540cc40e581c6199c06e802701ca11148b8959307264ce458740e5804e0394023835f160d039636880c701c6199c1cb80e503b2305c27c92eb01764a120ecc0dd0dc6009c31a85571cce4c6a072c0e30cce0e5c99c80e516ca30540cc89cb07ae305c31a8557274e4b6c27b856928e9039631c80cc81c7211406e802701ca2fcc5828b5f03822fbc27c927b10de41a40718ba71faa4c94b11856917e2536cb4a8bf681c719cc13b8bf10ada038c3628dba81cb03749b481db004e031c22e80dd108a11ac0728c2d16de18aca4c835710e24e9c3df85690ada309c2ad8277075e2edc0b695dc81cb211406e84f924f621c44378879103641a441b80e516ee247448f844f16e215b49d1926d216e42ccadb94790d0e07647fc444fa4f621ec3eb82771faa2d3c39b915b0ad20b6453940e589f249ec437906901ba1b4442283572c4603941a1844f04ee2efc8798bc0889f399c5dc40e589f241ac93d886f20d250ac2b8856910f220dcb1f83572c4621ec3eb87b310ee212442280dd289e0394aac820505b20adc5398c37047e4024227831688d759045718b1522860d5c27c88710e6e1efc2b4856d162e156c2579045075e4e149a28af488bb031c42280270bae17341eb86e108ba59045718b1b22de0d5c9c2907108d30c0474e445d8b9a076c42280dd0ce6117433097a12e8630bc1ab927b01c61cdcb978c3888bb1174063961c88bb076c42280dd0c7219cc2e6914310de41a422e856d01c6545222ec34308ba2d3c13b8b7088bb0d5c86894810ad219eca6d8ffb1771076e42280270bae2c645b981c106ae031c22e81db188218d4546916f0cf60d0c231cffb033111764228b730dc630fc11f8321009d009e01384578dc603741aec3212b81009e3348457108a11741a48345046a0b8c1ae9587004d0d7606e835d174e2fbc180881d2ace2fc21aec6350dc61214066835c88bb18d4063866922dd115e0638669050a18e411a88450d5e0d248308c17019a2fe2224c5670ce24ba422b80970891116e97886772da600ca222c13d0aca5554877871f25510ede19082171e5e111406e8aca861b322411f8b96838307041db83a5274234cc9d0936903820edc1d291e31d3e19ccb6941c1a8361c342848c9b1196129c0e0830d0dfe4ccc8b5815108b50c36a0d870f2ba64bfc1908509027e353418641c1a8361c3c97f917123c6574c2848c9b055a48940e0840507a2112c74f445b86421b7ca98444b8062111e33985d504f2111a224c07f0dc9111e32b95390cb511165688cce88872b2c31b852a887f1b1c73143b98b7e18b41dc44398dc254ba05bc1e9016d10b6216862d0c622952216ca530c6e2962215ccc104a632fa214c23f08251056b2b9415054d104e31694108817198c3338b9c880748742dc84ec88030d6406443fd80da0ab21fdc26f16f10fde823904b0bf23f0a0d0c39728fa068202ac055270e351202ac89d00a90fd656a82e91541055674b81551a890fce25d80450a0a0fbe40b875a873b27944f089ed073a27aa1f3c5bf04dd0f8e7b68f9f04a65cd21eed65705490f6e31e969e87ab18dca9b43cf8696460c65843cb894e3d821dfc2e30735010e0218e6487433cf467f815d1cd90e7617491fa87370e6c1ce439f873e0e84784825d1e250e86129824f1e450e7e77f8efd04ae3c1a1cec9df13ea080c4fc439bae7a5b6c530438d8e1e53121c5c17b0ebe22bc3388e1f2b9a195a0c4c189036237aa1bbc38d2df6284c1d0839f03320e6c5108377112e1cc41c3866d14290dde1c696fb07420e741cf8199071622cc1df867b14060da41bb962314310efe509948114050e365108a13071a2874366866105d20f2ca668a028743284c1c68a1d13e619a436683a1073e0e2cb8282e114060efca6643cb87420e7c1c583bf8a16031a1dec6dd0e650e861cf819907360e844f1854d1426085cb7d8203077e288491587cf076a0ef450e43bf86d20d8479c43bd8c860e2a1dac6cd22e50e861da83a113e6284ca868a02876b0e844f9839f07360e2c8698a13142e031c51086cf2a361c4c49443a187160e8450e83b50c82287c51086d70cfa3e941b49448876b0e2c1d08a1d073e06641cd8a1314060da41b0904114420ba43308ff122d657ac79c858f0b32471a1d0c6430bd10e7e1c59573073b287c5098369277228821cdc38d143a18dc510438d96920e2e1c58a1d0706288a1c5ca23108a0e34511838b228621c441f8a15073627cc991839726d2285a1cdca15071a288c1c5914310de41a445986731406284c190836906c25204a7995c10cf6174c50b8655072e0e04809438d94460054b7d8a2313c60e2c368838d229639fc2a381991dda28621c6c66114410e2e31a8a20870f0ba4159437b8cf60dea1bec53929ed0dee1ac94fc86ef19cc79486dd2d662bdc918435f980a198431b86730b0a031c371916f0e3e450c43c883706be266c8438f2917de2ff4242856d144a166a1afd14310de41a443b87310cc2492413d834f289211dc601435d898a301a1adc515219d0d5605d972086a31c744e5418983c6062219bc6752a7d010636c8040866b1b546e04333824e3902194c673224d06862a781a0855f)))) (q (q (ReplayFast.packedGroup 6 0x3b5c94f800908f6193404692af1da61c2c94f806f00e601d400f88cd0b2216347658eb71daa03bc37a82d71db23b3434f800c811b4a7c004807300ea1924ad88eb7003e16449578ed2803f01cc038807512d6066448092550f861eb415789ba801302b405480b30a5a01c403b80751ba2007c0048def21ee09b2004c077016601c4054800901563812004c0ad0012007c05480b30a5a063c046807700e245b46f780af0a2213b2057c07700e214b40c78d9900ea374482680a3015e01dc03885f10c2e5c746e340ab811a02aa056c009003e02a4059808d00e201dc03a8dd101a614b4068906f023a327489d8def015a193ca5c40ad80ee01c405640b3811a007c00480b301a6034423d836501da106408c40b3811a007c00480a901fa02cc94f812d02fa4cbc8b5814a82fb046494f414ba0de00bc087909113861092096c2cb0f4102ce054929f003e02cc8af87a0816702a404680b281db0234054807300e236b40768db081fb1944336808d003e002408c808d003e02a403980711b5a36c438983611b45023600480a90dbe023406881ef03d207cc29692570a22515a046c009003e02a415c86df0a5a41bc64e852f005a1b242c1807100ee034c240847d0b9a02340cf40ed8e26368a059c07100ea37646ea87131b9902b670280ab8e26380a046d227048e371a00fc0a910fd002613b866d0011003600f89788013434c2ad80a900e601c403a800d015a00240e38d9f2c2a368c00f84470a5a01cc0388485084203f46d4401f86a62562004c077003e02a4038817900ea374493c8def001236dc90b80ab011902b6063807300ea26140cc80471376198c1a192550d9e4742004c00d06d607dc0be80a90012007e9cf808c801312bc2ad81cb00ee01c429a8ddd227e002465c400d92f204b44b5400980ee01c46db806f00ea374413c867300121c9c00f85d307223542004c00d0012000c057806f00ee01c4029823d0066227c1bf85f11bfa0f343f487ed0c1e1d040a58d9909be454470040ab8a6201bc038807700ea02a46e882750afe156c14692a8811b19cc054806f011a449c734408dab86108c2ad80a90ce605f403782ab04f200cc0558f55011902aeae1842300de05f409c80328153026c14280a3015202ac056807300ee01d4076827d01660a844b5898513460664331854524aa074c3e286ab24990a86039807700e201d418e87f506b502ce059927c84fb01cc03b89bb12f226a4945856d10422264a15893881db02cc076855b04fa0a844bc807300ea09dc4ac92550f8a20dc8698303075d0a86047809b00e601d413b812d054211dc7698ee5053a0b3cad48a7288ef01bc0398075090a251c92a87c7113651240cf90cb0c822512150c09b05421214223c353128d0a86039807700ea3bbc76982a1053a19447948edd1df21a5c77086f71ded09f695791ba825b01cc03a895f1286490c3fa91292476246a076c0b3012a026c4c289bb0cc609dc4b5807300ea06641a1925506a61f1c44d959f033e03b46f68569264a24b2076c67300e601d413c827d19323b34ad487092002031a059c0b30e1603b4096817902fa023c04a823d0caa196c13c80170b810c0e4ce85690b3a233a096c0ed036206d404d8285032201cc03b807100ea0c0c0c7812d063a1fd41f9835ba4e2257c4a3835b13050fce039807700ea25e44ac89a906b7430492a431d80e601d4894831d12ca49544a6431da17e01cc03b928a825b028c00180a9015602b4039807712d626144dd89a30332198c2a281d30d9e328464b812d19290c0e07680b30e1602540bd8283847a119a08cc18f09e61b7c9d884f521ba034429940ed81661c2c0378283011e025404d827702ee05ec13d93eb01da112c11e8118850701bc059939f0e16023c04a809b06064abc385802f0506108c1c0906f063a0a74a3186f507fa101218ed16b06390c0e181831d06b6170487f842486b7023c04d84472c2e05e42108e9b0b4d0c0e0d881b9012a09e414e8653006641cc08d86c90dda1b74377824d1ec5072692a8946816706e49544005acba0012024cdcb1c1e17e46ff400b86060c42002c00524a2158438e95730a32122c1ad800b29fe0124059905d036216ea059c56100ee01c403a81cb04220d046e88cb9049a02cc6e382551bb9012638e966f07024bf4b13866f0d825eca005c48b06b6146400292510ac216140c8807100ea01240e4800b243a0fcc23b864b1ba511de32f807100ea11dc3258dce88ef01c403a84bb11f6258449182e106ae07321f9c07700e237e47008d9902ae0fca024c5190322028c004807300ea012424681b108ee192c7118ed51d9e1d64675448d8a3215848e992a32a321b04b9b962688ef028c004807300ee11da245c67124a111de7788cf31c4e1d64774438f916e0b844544005a4a219c438e85190ac24f0409c813324a216140c8848b08ee06bc2db929d000a3a3c298838f0c360c047ae448b9a32439a23bc07300e201d46cf864b0a59001600180ab00ee01c47008db7000a32e2237c19f00e601c403a8d9f0a5a420c3288d9d1b6217e42fa8da507ca36ba235c8f10db2571a22ec9432a1a2452227c2af2abe4f2a1afc3971399076e3d189910cce33144e641d984f619cc489851f2b9a1962072c3432e3d038e58a8e67176d033606e86e301c6199c0728457018e) (ReplayFast.packedGroup 6 0x26ea055c07300ea256492a89788153000c039807511b6495446f40a1800a257c876896a80931c744dd4005800623b402480050a9a154c4df8eed132100164be89db000623b41a5807300e201d40508911055e1ebc3c18004814301244ed897d000623b41a580ab0142076c4ad80a90f7e1f3c05c40ab80de1b3436789cd133e179c2668451078208c41d640a192fa000c476834b1e2a25f400188ed069601cc038800481230ba4a664049800623b44be807300e226b42a3834b000a276c4be807300ee01c403a87810ef61eb485f82af247202ac4884005835207f44694003800602444d680490f4e42fc03b80732472267c8668004812301243d687d30f4e44a4001897d014224441a4800500e601d492a895b13b60b9433280911322415c4cf949d0b55012600180a1122225f40388075009102860698277000603b44c880d3000a01bc03b8071135a02cc2a2881f0ff23dac13d844b139a03f4333809508760e5c4cf8513014103f6059881f0ff2000c07689910a8a01dc03889db0cc610ec1c9917125f60d7c4cf40edab2a034e001897d00ee01c44ad80a90f8a208405989ad06a6034c4c8809b083e060c6f7916d0a59034e001897d015244a41a181c1133e1b3c2a795cb13b502ce001807300ee48e4055c1c1133d02a64be80a380e601d492a40058006001449e401f869201c403a801e80930abc4ed4005800625f44df807506ae00344d6800512220b84a868fe50ad237244ad4005800625f41ab800d135a01cc13b895b0f7a08144694003800a000a00fc6652839003e1ab800d80e601dc94591412c4500261ab89268007000c94c8003001205ec0bb8301001a01bc03b807100ea04e41e486df1172003c6e882810225003e09c830102f622bc9a58727092a0a04a47838b1eb900260018301001201bca03833f248a5624140800f026604e439388af2ea5003e7a782410e1e1c344689350801b4adc001c00d001201dc038807506c2012400188f5122a0d5c7ec8def12b20b947f582c522c5000e004800d00920d84039807700e201d492a83530f861f1c7718fd91bde32ac3d6889b036a06c47268f3100064c9400f800e800701cc03a92550f8a208403b8569000624b494595c3124d000e2b4807300ea49543e3889b0f8a20843e187ad0f821edc1a9819100ee1b64a40867b0006240494595c311fd000e17d83430146000c0388075055e02a4063858b09720c6a054c7090cbe19a41178dab13910126039807711ee250c4b5891b068a0d6489c87c50f8e208444d928b21a225942b495c2801b0024039800d0ad2012447b894312360d1489c9159264901260068569001201cc0388075001e117492a95c70f861b643d6801f855e24e2007c07300ea11ac47a400d8012007c03a800d0092003c0388dd503623c5c0548943040a22c2054c07500920034054836112360d647ee40a980120124007807100ea00346ea81b11e2e02ac1a980a88157240447b820511510126004807300ea012448088f711ea49543df87cf26e622a2024c07100ea01240cc89430ada25344ac82af0f5e1fec921841f128d0126004801f009215b40398075068a0cb43e187f9015225944bc841f2486257a054c07300ea0d1419687bf0f9e4c3a024c049011b0d5c8b4404992360d4c48a400d801e522c00486510c96194c0468049003e02a40d888cd0156144479b800d0e563c948288599209d02ae32581b90e22194c46686f700da420c69c40a9801219440468049001e522c0388df51c1e381c006869905de3782024c08d0ca6192c328800f255e01c4707948b1bea0024841800d2e72378434b8e0d00e202bc1f28049033d023632980090ca2420c007808d015202ac004801f02f20fcc057867d033d02be36e9454815714cc3298651015632dc64e94b8815714cc32993950dbe4d4a054c0a9011a192c004800f05de002400f948b00e202ac0578591016614cc06986990d2a36cc6f181b31bad034e038800d0dbe36d4b0892c8816701c40bc81e307e61a646d940af80e202ac2c68ddf1be61a6400640ab80e21c4c6f840a9811a194c3258009001e06d40d892af003e233405481b1036a02bc28880aa815f16347188f1f071e055c90e8e7281573cfca76869907e600340bc92791e6902a63258653119a163c2c8851129da396c1c7815f00da35a2046c6530c960024328800f003e02a40dc81b1255e1c44466808d0b22163c82586f92055023604683f3001a05e493c8f3a8153003c36f8009003e194c3288071015238242c88dbd03c6584429993528153003c0388009003e19440548dbd2c22385a054c65100e2163c2888e0a811b3d14792858d0dea3d22007c08d0ca20234004807300e2192c329800f1b5a3bec05792af1dea233476f86990155003e04680092106003c05482c5295502a605492af00e601c46ce8daf04ae3682054c009255e1904237400f811a194c325800900e601c40548da91df202bc05588cd1dba1a5c77b80b31d7603bc0dd95b1001e38a437a96b71dd63bcc25d89f705ca2582059c0730b1e3bcc37d8ee0815f002400f40a9811a194c004801f015202ae93483f28153164424280ab0152257c2b680ad996e2592055c8f9196e15b447f40a980e201d4227408d811a01d40398edb253e002495782ef1da63b2c34c890d05c225e2046c07300ea)) (q (ReplayFast.packedGroup 6 0x450a006c00510e2000c8a1800d0cde003a006c00510e2000c8a1800d001f18e44a9400d8c4e4a82002c009000601cc03a87bf000a003492a80ab2d162452006c003001a0c040028435003d003600186e30706556c00d4005800a5c240014005800a1df400680030dc64cccadc8009000601cc0388121027a005446d86b30696003c0d5401b8f7e006c3d4800900e2003499588f480370024039807500bd00363df8048800b000c002800d003501260518008801b000c002800d108a2602002c00d0092001403b8073103648e43df8009000601d40378015130609dc0e4406f80ee01cc40d9239000601bc42289a480df1e8c336806f0d8e42bc188406f883e1564b2681872d4e046c1884049800a1ea40048071009201bc99588fa80df01243d4800900e24cac03b8073103648e43df800900ea23e447f925511ea0c3c48688d70cc24c02024c7a9001201c403a8905055e2722006c00300121b2c00680490a9e01bc1c1890506923af2037c07700e6206c0249239084e1efc004800300e601d41c18015134a09dc02fd25512a50126001801b87062662006c42710de41a43fb87bf0f520024001807100ea199c00d80dd12464164a40894b0cf6003447d834905310036339827b1d3209dc006401fa682067a00dc07700e2199c89e400992f2000c039807512361b5497688710f7e002447b838312de03747338943011a0cc2004c00312361b544bc92ed10e21efc37180732bb6556c4a140058706000e00f8979003e000c4b080050012366c4b74009803e006c02487b110ce1eac420800911ee19941a68637046a02cc2ef8de51d4a151c2de867b015a257a024c01f0036002447b834d00e201d433282e3052d000e00f88b70036002447b834d000a000c039807700e2154409381ab0ef642fc91c89652c4a085c4b581ff09f614444bc82ef05c63c8200fc01f0012006c1a5800500e601c445481fd11e2528c3e7877d248206a40d189010a8e154409088ff24de23ea00fc01b069601cc038807505c2012400f82970e0606a43c187d522b9012600d81fd115a0b840388075119e0d5c33281cc803f1eb43e9915c8037000c46f800911ae01c403a82e111b20d5c00d87030399006e00188df0012235c00d88e30d9e007c475401b800623ac001801b11ce237c00488d705c20d240388075055e1eb43e994bb1149006e00188df0012235c170800500e201d438e855d11b20d5c92d81cc801f236c2a3894c8013002400d800500e601dc007804912d6268c2a3806f008e017c3bf877b0f6e42fc2918525284215a435886b90dbe142c277892d028615e202fc0090092006c00789a30a8e25ac1a5807300e2017c0d4406f934625ac1a5807300ee01c4251881900bf07f4461404980360014001807300ee017c2e3806f12ca25e4024923910422264876819b03f2246c0cf9723128501be002805f001e01cc03b807100ea0d2c050854700de02a41a9925504161f143df84a10f061f3c0d58121233e43944ce40a9800a1c74954855d198a252a037c0050142151c1a585c70e3a006c001807300ee01c436792390946208c85f88190f8e07f483b806f2b9607e405540a186960014339871d0036000c0398075135202844ca86cf0aa21c442af89832b9644a492a8e2b12990286474800480bf003c00d805f134a006c4b2834b0ce6001438e92a900f215744c180d31329017e002871d001e0024039807700e2017c050834b01524aa42ae8999094620640fe88c681530d2c2a3807300e2034c076878503524aa40fe855d117d0286039807700e225bc024866724720e5c05c881e80bf02842a3807300e20d2c02f88230f0a06a40fe806f8ce6001403c88ba80bf01cc03b92390ce6001438e92a900f215744c0404983822582007c0491042003a024c01b00062394039807724720704471400f80062364339800911ce237c00d80050f8a2264054948104f619ec03c80e0801b523cbc840098036000c00488df11ca003c46c4009803600241a3834b12862594924834f001a246a004c54d003601cc03b80710012259494588230f0a06a40ff88b68013006c03980772482080c3bd8783217e1f54945800906dd006e002800300de012402f88df0a9a25e407e85590f46107c4a183470dbe12bc6b791bb21f239d4768811b0ad200b400d89610d924b8c36785c7033e25bc33e86d70cc2462207ec05f12f2012400188df12be490c33187f50ff244a407e8e2b128503f62a6807300ea0d1c19786ad10a5034e03b80710cce0e5c82b80b98ff22c7202fc04900e601d402f834b0a9a49043bd87852252495405c80d3131e03b44ac8cc5139103b6366953a81a702e403980750092017c920877b225249543d18958817301cc03a804900be49043bd912924aa41a43c087f90f0a15341a5807700e249c405980b90f46265c48a40b9928e33144c440b38d9a510a02fc049000601dc038805f0f46238447592710fea41a41809249069e0014a24819f0dbe086202fc0490006236c05487bf0f9e577c10288a4809319cc0028049016625aa024c673000a000c02487a3198a02cc4c289b30cce239c1a585530d9a01cc03b807110a61c243fc8785087606ac1c983970242017c02340498ce6001402480b303310126024807300ea49543df87cf2ded02ce38e8ec2809319cc00280491d86) (q (ReplayFast.packedGroup 6 0xe641ca86b9094a218c3a387430ec2034c3b7888b047605d41ac831883c3082c608820b005631ec3668ac9022e078459b8669046a0b8423c8c3b23c62a6c0d8907d06a609ac6a08bd883c3082c00481c104162b240158c7b153602e4640413f846a09a2046c6cd0cce03b4844902121461cd435b97a880e701cc046402b848e19dc0f084cd00564ccc70c813f08b507865a481e1041632020f0d7a30482091c10581170c7e098c5a4940d159226ac62c8c3b0106189cb3f86cf0dae19f4556885d2312223c43e86a308be03ac0f082dd0259098e3318b491875091e105811716922cdc6409529153631643678d7f0eee020a120d405184e154c55a423183ee345a105c0dd041508be53191e31645082e1c180e11715052e30085ff0e2647c208bc14b022e06d4105414b82962b141a58c0c8297052c54e8a7b06ae4ee4563414b84160d2c0a5821996c649241a780c9181d082e3b18bab068e2a7208bc11702970d341a58b08822f299c1a48a9c81cf049c63340e1822e037402d80e1296a30740738c1d17ea1b54ac8411781c2037402d94b517ea588436a95911839038606e805b15423074070962101cf508c18080b1086a082c60d40e18ce21b548f180710aa2307431d91492f0602c48ca820b0cf6306c2b196b080b70d5c06e86e300b6045c1a5822f01c250ac86c912f0e6e224c44a81f70f7e1edcb3c8d832cc219cc07396b1046250a4b4486d50c76095c0a3963081cf09ac13d90590959038612080dd0296016c1178357022e0864a5180e703ee4e642b4834b0daa1b8cb3c8d831ff6598412389c72c62095c16d82fb01c1091e1ab8697046241b2120c0dd06ae016c08b8219294607dc9cc85690cf641b4b30823189ee16d424b801484330d5c36a87cd2a420862117c11706961b54aac9371007e19ec10cc7d110e641942b484f70c4e1b8c8cc9678822f0374982405b82960d5c06e86d50dce46549d3886f10f619ec3d987d700b60db4535962106963fec569405b87ea0adc23683570696528c0ea80e700b64394344405b90aa20ac083811700b60c5a0a5c22f01ba0d5c10585f10daa1b8cb3c89c715aa1b9c8ca93a7047e0d2c437868524ca1ecc0ea81fd0296569418b8761043108be06e8357041617c436a86e32cf22b54373834b22c9086617f93cc841718bc8cb40e1a45237ec73d846d0d12075441580e083f317341de80af0e16595cb5841efa53610320edc2752bd21e820e9c34309b107362ad86790136106c1d18454839348ac0dcc7d7016506d61808434836718dc1da85890d4d06c63668669299506ae314820680ff01f403f91fc83530c1cb6541a380e2150c584419f870a5e6a0cdd3592361063e44b87312a91027633e86290b7e198404e8197049e42020c3c63d281905f62e28e2d0c3901c60be8c07169201c20bec38300e32d846028c01002e301c31a817d180617340c38b07066a08d4b6a8070830f3004603817d18061734602863516c21b54373886f0f6603747338ba92b5e23741b1417d980a18d45b086d50dce21dc4248124802f14446008c050c6e05f460186412ae6011c36e8b6107ae005c0c18ba906c20bec0c385690e5e39ec0a182391c7e540a0c3d0410966410c2c78f3883071b7421f9777220638fc27684af28d257dc89a40178dba0d3cad7843f2eee0cec19c8e3f09da36240f7801728d105f66008c0516c20324443834f2b5e4924583417985f639ea00cc06f0031000e001848e8297000c15e412d8006555a08ec00321b5046e00191088233000c9e9411780064d32089c0030e41041e001875681fb000c3a740e180061d52069c0030e4902e633086cd05d20f3a056d6770c1102ae2b085b281535ac404140a38c5a17ea050c6cd0d9e2e02049c09303fe07f46044093944e080c521408d99b6303a03bc0bf018234b203acc772ae631ba039c2e305d22c22038c2e304c65a2a037c06f04aa09847e5406f9f42402a02fd5190425007e08b91c48013556c1bb8a312ec20d4c00f805f1482296c87287d700122924776806e8013556c1bb8a3106a65d8452d90e50f9e20249dc80830b9a017c52086cf001219cc46a854302e60ed43318a57146e0cdca39406f946e198c02b405f8382002200fc009038229045288a312ab60ddc00f89ef07522924367835327fe002452d871f0cc6430c51b401f8d9e007c00486731462556c1bb8a5b237a05cc3318a368013017c52086cf14622804aad837706a65d44004805f1482007c2a18eed1491017e0048a312ab60ddc500930f0f9e0d4c1ae89ef00be295c36682350cd20df47fa82950106292413585cd08b1017e01580099462556c1bb8a01261e1f5c3e782e106a65d8451b866b0012295c02b8a4106ba27bc08385532c56073435486c280af1b3c8ee4009946e28c4aad837714024c3c3e785d708e200242a78a4080930d241dc400994ae0d744f780091401007ebc0801b86ba031a007c301249609ec8c38e6710fe0b2417a80931c55003631b839706aa21741c34009946e3a9452d400580b6015c13340038006002400288710036003c9a0819f0b9a003444987cf290211fc33d86a51219006e49c800f800600144389282801b00144388003001a450c007807300ea002400186d1287200143e7915b0d2e24e2007c0750012000c368800510e21ed40a38fe504ae) (ReplayFast.packedGroup 6 0x3b433d82e90126034a076c0171cce2f52069c0050dba1904b1380d327be20fc42e82b308c5034e00286410b7a4fb2059c18f29010236049801706ae1b6462b8397011a0d0c7338bd68127005c1ab86270c6e024c9b48c57072e001436e962718e6109c2eb8c5707ae14444aa8183148e51dc1b084fb2061025e3348661166902061a18a90800b025c0408017000a303c63c8b8f0c721b54373887110de21ec3df90690f661f5ca40942b08fe11b459a8e6717ae4b6482c87a5028d001600280730166001403980810c6a1b44373887710920ba45b18125022e19ec1b1800f1755001604080d30c6a020406986d10cc2466c33d80ed032e045c0408661002e1b448cd867b13a2020406686d10dce21dc3cd800510f61f5c8ad866123361a0c43790690ed611842c2884516a62ee41ab942b090e0dcc0ea812c822f40a460640ed810203343688845002e03b4a998bf120fe0e4c1cb8071027a5a1a076c0810da21b9c438884501da2b9c5b88349046a0caa076c081019a1b44330919b0d061b9c43d87d710de41a43b584610b0a0d5ca1596a306e6075447e80e90259034e0408c0b17165a2c43d87d701661264aac40b397160204b45887b0fae302c06980e517a5029e0ed820e812f0e0c040c081002e025c63a90cd2add025e04b8b3701da2f641a280a718f608d40408c3b0cce1b34640956505c602cc85192a70f6210c414d40ed802e0c04076926118b103b60538c7b012e2cdc11a80811876199c366854f1822558ca964097812e034e7338016812f005c04b844518b1025e5ec8c81010230ec0538c7b0cce153c3668096814f020461d80171a6e320462c956f0cc61b3caad8bd9012f05cc60840819902020463d86750b8e17b40408c7b002e0eac4d789868103045c5ec80d3002e029c3d489af02ee06ac0d68b3701da020404b8c110e3e0abcbb2826b1a4e12547ca889081db03b406941ab802e034c0bb81ab166e06b604d96650e3d06ae069870b02ee029c3d48b9118221c7c0d5872d01060204b58826b055d05de1d980a7107e0e4cb488083135e045c5ec83a31a4e05dc14092e282ef034c38582012d61045e08b8175166d045e33880a70f5220fc3308017068a421cab2823505c64c8c14d8393010203b610e871e814f559442e8661135e005c08b80ed0cf24e7424186a1015209d405389b081db2cdc0768bd90f9e4c3c608411781da2f641c9811704d605d459b8345046a4c8caa1911e82eb19b400b411790ba198400b8117166e026c33c82a905b202a4351411790ba19c40f040ed90ba26bc00b80d30e16045c0768097088205d43af91fd1a4e232411e4175935e005c140929907461c9a076c11702ea034c38580170ace26bc98581ad266a03b413f80d502ee5db2076c0d30e1621fc0768b36835b21fc59b841d01a61c2c4d78017035a0a040f0c0a91bc906b638f849b2b7a42f20bac3930cc2120c84586a10c2619ec0348082822f005c3309053166e045c14081750906547a0bac01708920c24abc411781a61c2c076c0a9263a3042054c67b0cfa02a2069d5b3002d02460b682b0802f07840698017005743a4386954e802f045c00b809103c2034cab9802b01da031c0ba86cd0c821b740d68b092a6619a40398c0f20f641f431b8d8117e209ac33d8d412edd06b6063835703622cbc10181c9166905d65738b6317120b84986820329b903b60ba8b8a81a7005c015811700e6034c6058c7918ee10445c540d3812600ac00b80d30d9a01cc048811701da2e346068b3318fa2a2c36c81fb08fe533411a867b0fa625b49c740ed802e03b459a8b8f0f3a303a076c017022e221c33e8b09045e082a069cb31181631e463b82071715024e316863718f9024654e8a7b002e299c170802b158619a436681e1022e54343ce94cd0ad22b14ab99177018d005e0f081eb2ae6190400b8ac7171e303c0768c72802f07040d681e103d655cc00b8427050a045c0488093018e19840e4807112c630240698a26812307840f59573018e06b433086cd022e2a740488a7a83d707ac5b18c0d181e100410c8baa83d706b40f0811703d62b1c63e8b8f148e1b5c1ab823f03fa0dbc86c8dfb0fa215a417c82fb109a2f5c804924924ee0f1436f851129e2419a0f5c1e1035a005c08b81eb0c5219f410590ed2876170a105c661076a37da0d2d069034907ae0d686610d9a005c0f08117158a2e3417483572b4653349ff8569254a5ca20d6c1e1005606b200bc1e10056005c0d6cac3171605d463b8c0b034f0d5c9dc8c7882eb17c43208075181603b69cc912f0f9a15a48348511295a466200bc017150e1b3408b80ed0cc20ed43e781eb02ea005c0768a87022e06943e58b63024a3032076ca87022e31cc5638c39171e03b43eb9399181d005e0f0871d25ee069c31381e102ea1b340158117048206b433083b50f9e005c0f5d0e50466077a00bcbf1002e008c60641df85d205cca668b52835b30e463e802318ad05061748140834f530c0f0417583c255cc543811702ea2aac5f88c391866080c0e4417583c21b34ab981170cce20e442e817501da1f5c0d38ac118e602e452141a783c205d40d38637070d069e5639399171d05d6ab98c09181e18dc43e867b03d5034e36687090f0a1ca440587b70ed207fc27d8127034e4c5cb21875102d6059c3b981ad03be))))) (q (q (q (ReplayFast.packedGroup 6 0xd4c43d87d706da045c092c8450119045e1748b3c81d318e408b81150bae2c04bc588f315e60ba436891430ed6466c8b7887b0d021a0c3eb90e52456165c074811d033220148bf808d81ba18e48669445024a04543658839022e0d842eb808d025a1b8c190901b2c361912096d77d2b5d04962eb88451635045e08b80cc811b21145be86d50119045e06e957f0c724314368808d8dce21ec3eb88730bae211458d81150d960014b14914b0a860234b0141158dc60c8485394eb01cf1b8c31c86d5108a033406e86e710e220fc07390cd06c204541908f72822b56bc99080ed8cce4fd2073c6d50c721b8c06e86e710de1ecc422823526d2039c07695af264224641b440eda74219cc37195790d8a0be436a86e710de1ecc1b083190472093cae28fe12c1643fc8b595e92df1039eabc82f906c20bbc9fe831904720c8430640e38cc21b5407182e90ed65a2c43d87d710de41a4066848306ae43841b985690461038e31d9630818713b41f285b4814f03740708b668037006c60f40638186020a00dc0e301ce2b5c08b806301c6045c0738ad7003600144e78be728b60d0c64890e5277219cc3e787d701061efc2e690cd030603b463385430e12429404d9257022a029a071c0e701c62b5a08bc12501ce2b5c4e7812d17ce0bc408b412da5320496aad80e715ae04f400d800518ce150caf18b4505c22f9ca2d8e212d51039e00d8005001207f4096955b17ce516c09280e721bd04b600d8c872d6a44bc5cf4125803600145f3945b27b6437a02bc3572169006eaad8be700ae2d1400d812d190d015e5f3805715ae04b4643979d26da1f3c0ba9301024a319a0bacbe7025a1c7c86190a480af307c071805704ee2f9c60f812d825a05d202bc1851892307c5a295cf022e0d241708be70dd60c041a7926106da319c3eb8056830b307c0c28c9105d20c3c60f8be7025a456a0c2c0e3183d05de22c8004822f307c08b8c87168a0c8ca2d8177219a578c4948c9082ef321c62485450a9e001463385071fbd045e00d8b4481c706146438b9f01c62f9c0bb811681c70614643818d000a156c25781170ad214dc0b680e30f79045e08b90d8831b321c0c2856d01c643620c3d36b0009061652b8349168a11141a18be7190e05dc383818d040a0a2449986d9173d018e03189cf013619e413d875f10c201eea6987270fe5018e03d870b00c655fc0028c490a8a324460f8183031d01eeabf8005183e01ec0c6818480f7324460f8c492afe00142a290a5030605b48668c67030e48e4207807b031f2d14494818d86ae2e7a03dc17b04f60a0c233865900f61734b274187983e312400285451042220c1a48e67168906166488c1f189215140c18929168a146cb62827b0a3e49dc19e84f3061240b40a893b083074334af141778b0a15a46e496b482eb456c1748c90825b0d0c3e687d72432107c62490a500ae319c9168b9e824b0ad45cf4117840a295a076cc1f02da57745cf401b983e0d4c1a4858505c253dc3e787cd20d203b462481172e76337c41c801b15ad045e60f83530d52578c38c84a70ad243e4b5a40ed8f9a41a43e787bf0fae307c1a983490b0a19ac2a580571072319c35486ad0e324a3c2b491e92d69038e102800881a7347468885f9082502c6174953d21c902be366901e812f1564002408d96de30bc23f80e501c501d633097a480e729fc03981fd141901ce070914310f61f5c3688a7f16ce0d2c932915d01622baa01fc90b0309005e08f8f26800b01cc00b866d007e303c04b8c0b0c6e001401f8c0f012e302c03a8c0917e2121400b807321a601c41cb8613181a19045b186d90cc2173460c844b2a0619ec8a68ffd06b24fac5d54075800a005cb2e8073800a00fc58480971816303ca9982ef00e618dc4438c0d0c823dc201fc03f015e034c629808d0be2001403a95730c822e2c1ab851107ae31e40c182e9148a0d8410284fb1e6a35c47f740af811a061c002409796920012046c00516920232049c2051e11023601f8b8b034e31da01fc093011a005c01f8e6716a5024e01f8b8f0d9a00fc5738669046a0d240468b532a5a0c0417080170c6e024c1a7833b248e05ec13595810f561ec442088670bc61a9c1c9842f09060a042248b70812700fc5738005110e2e3431b808d16a60c0474e82e10cd20d243b2867b0b9a02ba046c03f011a0d4c19183610d3a2b9a046c017000a4da401f965d018e02343308b8e811b00fc1a183230d9a077c5c7405185ca0d5c020950d0d0203b201fc093069202340398051012e00141ab86d90d9a005c01f94cd26e211b40c880ed21a64eb2076c34906da1f3c3d4932b0fa61cc441f863703664c8c0c692928127023404b8005166a02cc33e867b1666173404983011d3a02ba049c08d000a025c59a80b30cfa2ccc31b807305de0d5c1b086411fe1014600b808d012e0014366867124a2421c03980930692434c0284093800a024c33d808d00e62cd433e8b330dba5ac4918826b2cae3f94b928af90dee429a049c08d012e01040598b34811b024c04681751871024e0028511012619841ab86cd277205cc059867b03f203b2069c00521a6005a049c017000a434c0028093002d02360028017011a434c049d65d018d023600b800521a6199c00b86cd011a05cc04983971cce2f12049c3572772199c36681730166) (ReplayFast.packedGroup 6 0xbbca05822329c61c3491983ed13ae2b2c1cd852b110e10ca111c3df07c227120cec50b09a6088c36f84a707be0672160c1a70cc606d215ec1350cc60492150c00903fa437a14bc2e50fae1ec417b8856835305fc14b81a9060257e4a774297852e0a8415441a383460ba40d3419f821e59aa04dc9eb149a4ffc516407b9a120c0433c85670136397c430807b2dba067a11ec125032a08f415e91292c1e2494b009256857b1f3404d81b5024a456c16c82c0857304b43328124856f542c18842b58c62306a159c2b1174218dc5cd42b18c6218b45ce4053a532014c6c842af8a36160a0c5c51b03150aae28d906e800b14dc00242a98a760012153c41f00090a8621180048537160400242998aee00120bfc17f00090a5e25a8004852b156c002428d8aaa00120d0c4af0009066eb08819a81d7199c0d0400381d6000a104c34323f5036e06d82088513048467242838d9a0baa13fc6612a91099e31b83128463161ca33400388c2000a104c15313a5037e2a18f5a8077037c01d41f98cfa13520f5c56d20d241d4192871a83c34c043e78274807f07e40f582091dda00142a381e10a0e12ac4d0803e841300fc0f5961b04cd00fe0fc81eb04fe099c2548e790106006c13f826703f207ac29f8209050612a4118834f25ca144c97c84d1074a349c01f428384fe082400d81f904ce12a404181eb0a26203497c8393082e184c2b484832652400213fd1e303f108c6bcb8b4c8413065c2a981a283f307ac1048eed046107ae0fc85dd03d509f609f84710f2d09e6176867f04f2057c0a98cd504a6335a13cc42b04be384a0a2c56d028909de05c800884eb32c4004406383fa002200ac01500c5006e00a801a8153005405440f1802a03c2004c0150011065600a819481e700540794021802a0082041c015010509b600a89dc84d30054b524267802a2aca131c0152e25091e00a975684830054bb5423d802a4e4211dc015214908c600a8a9a845f0054710421d802a5d1210cc0152e59083e00a97ae84170054a684209802a52a2103c0152b59080600a894e83f70054aec41f9802a53620f5c0152919078600a88ee83bf00544bf41db802a140a0e6c015176906d600a8c248367005461841ad802a2dea0d5c0151641069e00a8bfa834700546274197802a2b720c7c01514e1063600a8b6c830b00545c34183802a2cb20c0c015169505d600a8b3e827b00545894135802a2f0a096c0151605049600a8bec822f00545ae4115802a2f3a074c01512b9039e00a8af081c300545d240d5802a2a9a053c015152d027e00a8a84813b005455f4081802a31b202dd0bf20d251c48684027802a0e4c1cb801b1ede1724b8740158706020402d9709002a009c5d78c1b183a58e45b34081802a59ec8a1405b80b64da443d87d7013a5c2402d8015004e1b8cb3c80e101aa02045f2809f014d0386b848015004e3234b7b8be281ab21bc834802701aa567c96c8b9c81ab5c240138be5294a029e1748196813b0e0c013809d173a02741c18015004e323404e83832e12009cb4a8be4813b02741c19709002a009c57e8b40813b005436892ed10f61f5cb848027070653ec5f1930f183500ce43080328133045c585408f811e2d1c1748b0e811f0b841718c2080ef0b845b5407395de0ba4570405b8706009c02d863301c201cc053405b802a009c0708b9a802b005402d83050d821b1c1eb94bc80b71b8cabc40158706016c03b802716360f5c371801526d255e4063830112aa1654313916e80ff0c847f040778706478c33885cd00fe016c3718077092e586c04789412e8e55e203bd7090ce2016c3708383004e0f5c4bd867b23c601dc04c84f92cc258dc8ca4099804e31944da8b2680ef5c24338805b0dc20e0c1eb897b0cf649ec4379069004e34bc83685692c6e370c9d1800480cb19c44a089930929016e0da805b00ee112c04c85cd2cae0914346806481330e0c01383d70dc25304b6b407780b60e0c37191e3011e397c38f809b01ce3afc339807705ea0ab2047c005004e038453f8b810da2517a02dcebf0b9a016c22c8099013a060202dc383004e530433986e3011e19ec8ca863b2c7a035402d95f281ab1b8c794961b0e3d023e1c180e90d7e009c365808f01c2029c5ab8b9d16ea58243318172811f173433986550842108c03282752c2e3afc371855b1e521c7c107857b01aa023c99f40e98b9a0194b2b964681cf173403f80bf019e09d453a40e39b86001206ec673054e04d4155402788ae18e407480dd004e211414280e30da22de44c68bf90dce0d5c438886f10f646549d387bf0f661f5c2368e67178257740a395df20b2456c0e7820881c703740138e6701d2211407180e716bd038e06e80271cce450c43d87d710e2198407480dd004e21143658fd5274e15a40718b4f0686456c41c82d914e62df2071c7d70bae039407140e981ba009c73386e301d218e436886e710e20e5c2a786672d2e5c82074c0e92b5e18e403883430d96450c437887b10e641a43eb82eb06da001416c80dd004e4e6c2b48a7281d3175c074807116a2038c5e640e98c7224641bb40cda27e0ff203bc0bd00ed02760e68279096e00ca046d61b0009009e0468125004d023604685850199023631c81150bae03a4bc18b11161645bc04691e3013a068cb0d8b0e81d303a431c81152286)) (q (ReplayFast.packedGroup 6 0x1f5441b80c918c6568c0fe80152ae6011a00ac00900e20d5c0648c630b9a1b7c2b681a3034230ac36483bb05f213dc00a409d9692002203ac6cd00e20d2c03a866105d2533405c8a0880eb027402380090e3a1b340388b85147e07f4b2290d500e90376004850f0dbe1c7414681a1053250b204ec07104061b341a580d5170a4364b2285690ada027206ac07104060d2c0e4409d81c601d203fd30d2a45013e0048f2b1a9e1bec6b681591d61005e9dc962f182500466b08d3b0d323562000c09d002e000412580110c1a5004b0540018012005c00886410452013c0004017813a005a027d01b04a63dca00bc009002201fc00b954d0a22584432090191e4e013c8538377015228b45268a0f14b20d0c2c795a2815308fc50293b91421027eb7d8acb086614ac0d29448802f01fcb0880cf013a004400b8174813b429c1b04011a14e01fc4e5809d005656bc008809e814f04c43a98b6a813f0024853864128065a84288809f2c9e10dc1f695c8813f002432096a10a223dd204ed54d001101de1718076812305fc96e408d80121464180871d223216ea041c301229d0206004871d278101fe98a800880d306bc10b406380120d842348641073d00fe00485110c825352017c009042e33341df82e301320ba45378f2d00561b7c03881271c660c2c782825d049e0ccc7a38f1103421844a05402782c60da2004c02b0011008610e81a080371734b244015a95e4d5c8d740098122002401f8015010206d40cb86cf0036003c03181248037024400480150102065c0da826903c10056004803f0122005403882e92ab60454013817322b619ec35695e30f9e08848084015801200fc04886cf002a03541058173014e003c12394cd013d005600480150042002413181cd012200fc00d86cf1072224c0178083040e5122017c009007e1b3c04887090f8e173406e826b2d1a063200dc6cf039a04f41078d7f0106173401782350eee006a017c6cf10d642fc38487b125ea41f401781a704d6128c0b78a890a4900be38487b125ea41f40d3826b02ed005604893010029009e0388009013a0d2c01f8091022a07ec174820d02e500563e782e904e900260c8809100120054aad8115024a045c367820705d2009c10c812d2112538402885430a9e19ec00d8135054e48fa013c09100120054aad8117024a081c064808305d203a408a808d03da19ec013866d02690056004955b039900260488323040e0d8400481b503be01c40c686cf05f6005403481a7005e083c177807e805f081c0648083011a00bc33d8026805f032404186d9005e48a2046c6270c6e17a400d402f8e2e225c3988893107e18fc351801b049e03b2013c67324620d84103832129e600bc1c08027202501a6064808306460244034866d043101a636c886b111e44a433d80e72d1900561918207036a0634064808305f61b6403887070a86153c0d38671054e1734034865b0cf609ac49540098122002407081850d9e05cc2a1854f01e206b2004c0a90012031c190808d0366150c00a408d818e151400ac08d0029002617d834306460d84103809100120c84654883920aa1ed40fb811f0db24b8448b40a986460d8410380910152039410782ef1e9903961a18323074e006c11e83b50f9e0392054c0c7015219e497f83212eea53ca054c20f0152060402082091fca19ec04180e784d64452054c34329c23f9413586710151018e03181d281230244120809101ce1c1411d800f05820af41b080e10db20d4c2e3856b01ba36441fc826b2d1a3f943e087b7028e093c12a8d0e812307040738703010208bc0da800f047a00240928197024e07f40ca919321be1f3c04b81a1054e0aa43be809083830804073865f0042088c04b81a1038245d4388871f0532001424b850d2651070632f81c084470084092819702de06d40cb8021024a0654150812122ea060498787cf0f7e576c0704021801e00820e0c5c7054e038c8ec8f59113e08b40e04201874e556c657826d130d068e2b4856d01c5039e07381a30482556c6578201130d068eaad86610036198c1d382bd034e566c13581a281cf088c1078665027a197c38280e729c202a41358fe500420ae2111c6610036171c331800f01ba09acbd182bd034e068e0d18fe50359087615581c683c7487400241c183423e3a0c7c679012e114a0c1c27b06cd04deb4d977680a7025c153844c8043014c01080e106420052010c053048e083c04180210d9e04dc332813d0822039a010c053010600ac04e8183004201c433e8063115504de1078083007e091c4298731136d014e18081370b8a3e3ca3281a103c60c04337805305024e0a09bc22f0056578c00d83010dc21734a3286c90342078c135803f048e083c0e08137031e09dc09e4137807e091c09b41e38602088a0e0c1812a4a06d20d5c957226d05d67938d4b122e057c3c98e4881e7078cb35402b805603cc48395130106006c46583930382478c12085092cf2433c01f82472d8103ce1648509094e3ddc01581c123c6090428480832a52006cb3c85bf219e00fc079821d0cfa221c0ba81ab0576039a079c01b0b7e1b3443594950f9603cca9a867d07720602164c509094e55b493f90ef0056544c3229679076d088e7ca966b067d067681c83f7280500ae6cd86df0a16129c869819d079600ac26181c1042e) (q (ReplayFast.packedGroup 6 0x31c03380db007a1db42cf403d8012013400980db111a02fc090820500e2037c01e824b048a1b740d090ea807b44fc01e40918122501a06dd13f022a0da4234803d804e03cc1f18f8904ae3d5a009c001061601342c2803d00265ddc234940700d2036c4469147227e012c06092dd02fe15b41578eaf1f8a3d04802815b01ad036e2c2804d007a004ca03806900020c2cbbb810301b605740b28e6e81b700f4009804d01b603c2081c585009a00f4009940700d2000418597771a2a3384680815b01b503c62348001061634547ab825500d63db206dc009007a004c23480010616013407986432baa08d492589f713fd01ae92582ee807b0134035803d001102960048025009a4a6405280db09ee004c6568e4f1efa03c408686bd020640ba086c3f9068240f407b8290820712ec08140f181e2051a081c07106ee282451d83430bb608c206dc04d022a002405292992b5e1444004806d0b0a0da472c8127234a42b48e183ed0939029694c80a501b6040c0738d4304ba3452081c00902061444801410380120004130825b02061bec7c241038012144482440db809a004c0b740a5a5320134052801300d5029694c804d0b0a036c96980fb014a56bc08181051e7d040e00483690b0a07fc8d28fe7052a037c0af85111ad1029600480012072393c6ac8f330de61bec26d815f04e2029207dc0fb0335036e94c804d020a40e472c8d692dd63ab2052c3691f7204346ac404f911a4a62026c00906c211a418097772b120d3c2c2800125322234026804f09ee036c31386f10dee190408184ef034215b47c380a51ad5040e1b0929908d20c04a47856903ea06dc1579259248a1c440bf89d70cbe14ac85c843281b7271443a81f524b1013e0048361253256244468469009e00de2888036809f002400086270df6039c0528f84804b002400080250206043c08a83612b120c0494c974d0106223406d804f0c4e1bec16f80e6809f013c01b4115821e3df47dc802704a640f2087c009000211a41b090391efa01ac37d9435052240f2035c06b1ab1043612c903c820b1444004410380120d3c0819657248e272c28c95731f0a092ca0a8249017e400c00e825d04b6425c073410380120d3c01380370a32272c94c80f31eae3e2412b82591eda44fc68a40f381e63f1c12f825d1a5244fc1f140f384a609441278d6d227e401a027d299017a0c04ba68083111a0bb402781591a2a094c69440379f0a3f0c1299048804f002400086270df619047c28fc304a2093c073900307da44fc07b91a325320672012c027004a00dc06d834f06d23f24a03808d01d3043c0d780f301b9036e00480e901b6356401ecf7d227e22347f680bf04ba093c81e803d1f71036e00480e9009a0d84ac48469011a22346948a0b1a2a094c11f80db1ad903a6004804d00d60d84ac48469011a282c0528f5704b208fc7c480db8c822932052c25b04a247ac7cf406b80d60022026c00922aa01346ac806b9efa096c128825f1fda3ee481e8641282901361b09589010500de090815d02b6013401b80e906c2562408b404d801204547818d01017e03dc78f825d049e3d0c787803d8c82092a01bd1551a2a00dc23480831a5203ec9d440378012000468a830b13960d44ad786df1692530411a93fd20f23f54b748035872e358a012c009004e050c27b929906c200d401b80f102ae05744e58ccb0dbe530c1f684b3004a07a402f403786c20da47278105006e40bc0ed880f102a1d7439f95e124ce029477281891be200f403596e71ab100de25d812f07de140201ac361009a369c1b48f331c9e00d46ac806d01b637c201ac361009a0da472781051e660ddc6d38035127e00dc0b6806b0e721cfc3ae878d02924ab4b98942b22b2577206bc31506d62812026c15702b638c2013c10d024a4a640868125025a009c87890991d46387402695af09763aaa013c10d024a04b401381e5238a040c09a80f11c9e35640ed8037102220543ca873f025601ac0c880d7042504d600486df16920da44e583512b5e5304ab994c32806594c09a8ccb1a52049c25d823f234a358c05385610ad24bf209ac1631c71009e7518e1d004e3382092c009025a45548e580bd1d4639f467089cb04b60944ab98e95282a3a22086c12d09ee04d405e8125027a04343c991ff22d616d44e5816f9ab23df412d8fec827b39bc7518ce102ca0da2092c0092caa44fc4468ea31cfa3a5405f89cb049e55cc1258e88817b00041858d0908d25d347448e7d024a093c12880bf017a030474a96f919c104d627b813525320024036812d027a051c4e5932d23a616d49288ec91b7246920a3c11f1e6504f6004806d06d20ddc7518f331c9e487496881c32df6279cab9839c826b04b409a8d5919c2332c680921d02c2501c1b44135825a13dc09e9299026a487401a413d82ca058c718403586d23ccc727893f1dca00dc0e78193006904d67518cbb06d104b61b09589060211a4bbb8e89253204964468e7d04a2338208bc30102ae05740ad811503ce58143dd805f19950456680888d1c61017e84c80f500bd03c60748ea321e2472c6ac81631c9d03a60ab815d02b6393c6ac91551e65039e00480011ada1bec6b440538ce2014a072c40b2f422dd2070cd7b212101d603a80c70a8e037203ac075013a2e046328a3b001201c41a5835721ca) (ReplayFast.packedGroup 6 0xd2c1ab85f12c2e016412480b706c22f3400984fb020a3eea02cc9ed13a20dda009ca95026a0662001c67d00b2000c4ff805d002603f403c8b3c81fb08140b740138c5a004a02ec62d0ce2004e58f80230025000e02c862d000619cc11f83570be210547df8d971e190166001940d06ae19f42f8867b168619cc11f8415016e0d845f28fbf1ea60974104401380562caa001c04d0cf619f400186d7047e06341ab85f116862954b0b82490056319405b836117ca3eec10482fb09f637ec64281fd026a0fd2001c5bf0c4e0d5c36b823f0006016402e96cc8007065c11f835700060c5c0a186cd0b7e066c17d82ff05fa08fc0c6862706ae1a1434386d70056004c2ff884b10a2212440487d7112e0db41b7942b05ce07dc0ea81190ad2041c0a9815b040a20b42ba92e70186011a009c1430002063431383c509da13c42b481a121b24dc4a1581d102320b9c449889503fa056407e881b0f3209943b8823724ba33c429340038d9a16fc0cb819b05fa08fc000818d06ae1a1434386d70be21ed43dc87350f6e20fc424889b0fa24024a15836d06de0f142b482e703aa041c7e987ed005613ac0d082832b6e000c0098627078e0ffc1f883790bc2096c692824d1a69066e36b88690f6a56920cbc001031a0d5c36b84a10d7208fcad28e7b0f7215a442496c9201103662b68186816f4fac74c86a504f649643628f94815702f4259407d80fa0194b7782d1209a32f405b84751bd60364055419586d256bc27d89ca817f334467381571ae5000605f800083270c2c000418da776000201ec03d000106262af8671021901d603a8a6480cb0214032417d814a475a0b5c06d22aa4272032c00102d601920bac295255105ae01e810280cb019405280e701b21c2c10b8d7102d606ec156416b814a039c06c8d71042e0194bb88439014a039c06c82170b9a002c7638d3f12610196015806481db036410b870d02d501960768071014a039c06c821700d20194b0892c500624d640ba8189145e2dac60e84fb046a05f4b408f7e8313029407380d900624d6410b82e3031228ac27d817d29823fba0c4c2e302ef08d431b8f7082eb5844962803126b2085c4fa8b0d162213ec31b817d27fa4102076c0a501ce03640349611258a00c406381f701da05d403f8b2716560624572407f869201fc5c08c6506ae1994652905481db029407380d900d20194b0892c5018e07dc0769611258a0d240189359042e05dc27d8ccd13e227fc4fd818986ae18dc7f8417786920d0c0be817727fa3fba0bec469044a03d400c40ed814a039c03480ed031205f458d41898d9e537c82a835700e505f6a4984fb02de198434d8d83201505be57781a321b103b636782e106ea1f3c41c930d0cca05bc0d18b1a80d31c2c9664065814a039c06c9611258a00c49ac8217018e07dc02386cf00ca01a40c480ed014a039c06c92b32aa219ec0be877481db2cf404c94e106ae53343488ff080d34c641a48469044a2ba407a83571731019605280e701b2031c0239611258a085c763803126b228a45858c1705c6019498c8469044a0c04a0380f52eee01a402a4065814a039c06c8c170cca0b8c3678729108202746098637046a03b46538ff117e6120c03289ca83132e5c57486652a0105d61709692803b02942048175014a039c4aa83850e164b34b2b8245003a17441e1843d0cb506163879024830327b487289e481c70004330865f16d619b45418a11027a00ac0fe8b97042e2e14199812709f60a9c04b80e303421c44154829b007a07641b88e3280af036402b417785c20ba4580413783e204dc1b041758c3e1a2cb3e417185c601ca01cd0ff05de089c1c6803882df360c5ce9371183905b606c85b682d7472c7f34031ab12483a014c0310052007424a4167805a00a400e88af0502195a06dc0db0001053e03a8aba8293068427740f387da0fac07941478056004a0a0c20509f601c2004c141001105161de800880f301e4004413da1da002209ad65d001104be8e98008825b530c004412ba6260022092d2510011045eab98008822b554c004410fa8d60022086d28d0011042695280088207470c00440f3a13e0022078c5190011039e37e800881b71bdc00440d98e3a002205fc6f1001102f636f8008814b1b7400440958a2e0022042c641001101363218008807b1be400440399cbe072c3888095054500deaa28b84806b01d455e402780ea2ae2012c07514f1004e0048025000201340528013007a00d401c802706d240e47be86fb04be40f2013c00908d2009c01b40399ab2345407383690c4e02f201ac009007a004c0008121009a00e410281ff00e2037c0428d591a2a039c6b486270de61be401a80bd88d203ca01ac0090c4e000468a830b234a097407982951a865054388946d07b65ba47ea80352981021601c8159017a00242c280c7009a004c01c820502b20454090807101be07fc01e80db234a202414a88310b3615a428881a103c63ab201cc009007a004c0008121009a1614063859f106220cc404876902ce05ac05f80db207232b47be8f330df200e410b9217032206f40dd8ee50e2237c40eb81090cbe03649298293010a1d1c3a187610ede053c0b88145064d036e00481212b5e130426384a107261b7c2888f772816009c20640bf88d2501c03493d6807b004c090804d0b0a)))) (q (q (ReplayFast.packedGroup 6 0xb641708aef06ae041cac4812d25120264102839e808304b401782ef0082391c03f8d0908d2064c02d8f230a5604e40998063014a173c1ec88b90c420e24a77407f805e045a031c02f05de0104031846905a60432031c02b1c8e016c7918fa3061a050403f405b80ca58448aa87c8808300bca06805b183a2e745a180410cf6000c60c8c8c80b75034017812d0c5a045c18084692eee016c01f8c2080b700ac063805b005608140578b2b168e13ec09f405b8056031cb9f8b3d172e1dd41a494cc805f04b401582ef281a018c038978302a6543c27d814b0056543cbc18071018e0414081802f1cba3b1c09c813303263e340b384a10342468426080df0ada0a3c403869915c207ac02d979282cf02f445c414b8056018c038940d05de5e0c0a9950f09f6360c314869f011e037c0828103034200bc386814a82a700ac03880c702a625c460984fb00fe0ad40528105027e0f5c7228acb1ec2173c2508621234211a42ca4153805601c431b8177161613ec03fc1052015018e01580c7281a018c367807f0cc2054c172834908e2533442e801b04fd054ea06806300fe0bbc174802b0cc21b3c063811b15d2240c1ab94cd0c6e02e405981f92632391c534867b167611a42e79648823700ac33086cf018e13ec1028ee729be074c1a580d514ba2b7c14a81a881ab081427d86610db20d5c4998373004615bc2b887cf0fa21f34244883f10121da43db9069098e13040b4948107320e5435a86b9094a1a0c34a85df2162087c08d407f8d9e360c02e8aeb211a2ce41ab84fb277204fc5a0405d8056031c3328349299a0174a6f40638056031c177940d1d22011c10280d517025c04593841100fe318cac4928900c503560158047040a031c06a863707aa02bc0e48a651c8e00c40d7970303260cea0a5c1051eee3f9c8d7413f80ca04147738e3303423dda08ec2e327f9046610b852b073d045e1b0810d81a6041e1779125023e03f48aa8f011e32097479c40fd9c86394c12e8e3681a75dec8d6409582fe49da043c17f052a071a002c0bd07a6001202ccd5d19ba4ab4663404d85de110c143839a8047081415f92728037008c00d867b016d006e01184691a120c04001867b009a006c5d08b6b173a2bbc08b96490d9a0d2411a866900b254b200dc34f248e09ac16184690602000c33d8681012a034c36686610c6e006c4978aed069208d4a969581052e1eac3d6884710ce1e643e9932320b657d409f922b085e2214402811c809b008c2348d090602000c33d808702e2025402680d380362e6a04ac01b16d1013631b801b15da0d24026408797422dac5ce8aef022e59240d880598ba214fc0638095056e133a011c00306c2008c177805917422dac5088b5b15de01941a980771e32045c1028b9680b3008ca7582ef06c2000c33d817100b2500c1b494c1014a019404281170d9a18dc4e58f2304360814bb78b5e80b301645cd8b67141a019408b8f1900bb08145c940598c6e3fc40428b6915da013687282350f9e1f4c19589370ce22dda011c0030cf60134011902916d101368148b9a8047008c1b086cd0cc219cc8148b590566500c0b98343016214fc388810d007a036c5ca85932081008e8148ba0802700ac06340038cf61b5c33e80030026189c0c680db00b2019c0268b6b173a1b3402e808716b60d4c1a1837d15de19cc388802b170a008c5bc907901c6025c90d8b96810f28445b58301016e5ddc1798aef00ee59dc905405d8d9a000c33e801316d6036c33d805c80b3004c06d80030cfa19ec02c804d07ca2dac5ce86cd00bb2844043920b15de02dc9548b5b0a7e0d4c1a1905501c65e8202cc0590026000c33e85f10cf601345b58b9d046a2bbcb0b80b704920d845ad8a1106a603f402e40a780562e1202cc0a70026000c33e85f10cf601345ce80fd00b2034c12682490cbe08aa07ec0030cfa004c5b5804d173a036c03683ff010e482c5778d8d2551021e001867d00262dac0c685f103ee07f41028087172e4cb409240a7800619f450840939a1601b41ff83f907da36fc7b68f6727ce3da203cc02b00e101766ab85f91a45016668385f91a21004ea068013000619f45ce4013825a00ac33e80130006031c5c28b9700b201245778a11040a13ec72b834f2492029a02cc5690ada068405e8105020613bc38681e28027000c33e8b6a8007000c33e86d70be219ec11f801306c25a045d982fb12d21ed441f805d00b2584c1248c1d2c2e505c588405980b23efa02ec83f145e17c40c6800101b6013460e86cd0b7e505c4348b11094219cc388940b00563eec03884fb09460a3460b4013945e19ec18084692eee004c0c68001009a02dc60e8b11080e505c1e2883d217e00ac27684f100e215a4afb84a1034249142a18520802708fc00980598c5a027460e40138056041409680711f9613ec60b400380060d2414283570cfa0b84177937106da1e7411f82090fa21edc42680130c4e027452a8be508d23e6c09695892512024c6424013847e0d5c18b81430ad21b5c0a583c5020a13b2001c67d0cf6000c009823f00ba19bc5a185bf0c5a016202ed40f06025ddc487885902ce02f408282d529dd01665a1940f06025ddc23489ff10b21c2c387867103522c7c081818d000200ac8309477072e128c1378fc102ae3a1a009c67d0cf6000c11f802b0686) (q (ReplayFast.packedGroup 6 0x1c6668015001604dc90e940706d202f4b2980651e3204b4b2b806d2caa070c04e804c8017001c00584692cae0da41b08015004e01b41528fd1199a27fc7f88637281a27ea013c00b004300542348361000e0da48924015805611a4b2b90ff22d60bbca0a914d23220b1c0528065030a00b4740802121d5002e0158007001643fc8b58d9705de503400a836906024914923829f0c460a741629299019a48340468fc910ea4e7c15780bd020a0b540c781ee802b002c177801500da0ca4a004015801650346cb80070029007618886c52a050056813803f0859002e003800b138a01b44469589003a00549d58ccd0069005600e800b000e27144469589007e005200ec02b0016001c4e2888d01f2051c8aa839f2b120304025914706d2024404682af1f9250342c885991f1600741f5817d0859002e94c800a803b403c7e78eb501ae3d2a005c03f06c2001c1b4837700160d0c00e80a914b2283c17494e11fe23f9433d9307085900761b0800706d23efc7cd842d26c6333200ac42d1211002e0038a2f140a03245164007802a048401e801502424a6400a801d024e048400380d3234a04b40138fe7020a002a013c70d0205002e090800b01ce009c01c8288804f18dc31894c100d2500a005c1210195001e0968007002a00740938121004e13ec0818a9f001600e603690ac804f0054090800b00da047c013400ba24a001c00a801d024e35c401c800b1549009e0818105215a085c79a4007802a007409481270246048401382e90016001c0328037007a00d494c89c5018a4694a01806d2dce18c46f185eb1fee3e8c7b894c1097a0e54024839702261d0c045403da5320d8201bc06528660c4201ac28b1fe1001e013800b003a1b3c00a8121006e00d41b0800700560ba401e8cc3243a07142b08567139606547ea820508ca3c8c1a4805b27f900f603682cd020500de01382e90016005400e812702424a641b091a51e32047c892400b802a0074093812122d6365c17793630016453401e803925320c448d286c5060a05443cf86310c6e540c5694027804e00d401b8039007b04b46b84039802a0484005914d22d600e413c860702a100e68b590ff00da03dc09d80390385001e01e8007173100f600a812106224494a19895500da0b34079403781a60d848928015024201b4096803c806b02ec00a4007823e001a013c01502424a640158027002a00740938a830d9e2a5483182091fca538456c826b0cf604b406394cd0cbe5ac2013c015003a049c54183570db20b640138a9520c60bec096852b023208e46fd402788d204b408c401d805601c401382e9006a00ac01382d9002a007403882e9170a0d5c7338361179a00dc0af820502c2047c02380f11ab500de01582fb00e20d0c1ab86d92aee37ec001823918d201940034027805604b40138071008e08140638015024200749b18041006e02840e98e6716a10106015812d004e01c40238205002a0484005835706e61f348349623052a0104027806502d600c41248b98809f061c1b08f18808304847f38d971eaa46ac6b88e6a804f00ac0388047040a0054090801d26c6085c0128035004e18dc1ea83571b2e3ce200ec12d003900be090802e803b02f400e402f82aa058c9c3401d805e0054090801d00da00f68568102805f00ac0388047040a031c74882ef00ea085c01a8c9f0cca52c200ec02b00e2011c1028e9105de0054090801d09ee058c9c380e701da33e200ec02b1d220bbc0388047040a005400e83012eee04140aa401d8056031c74882ef00e256bc1b097031fde32948448f19007a197cad09087042d006679a893301b20d8200ac02f001e04b4015801500e2010427d8361003200bc027805b281a530403194030056041408183d71cba1c2c06692c32c0e5424121801c80c700ac038949f0262068c7ea405b8c6e18c4a60969d2805013e08281031ca2410438580cd219101061b08019005e272c5b280c9182a019431f8c130c6e3ce4729811f224a02248b58792802b00540cc89cb005600bc00c80470d9e031c17493b9008259d4b4e93d5076230fa020c02b008e1b3c1a180c7277243940b987cd0cc241a45c98c8306f640a200ac02b018e0d8400c8205009e56bc04e802b00820d0caef87cf0f9a1f541da9069106e2e0400a90d0808300ac5a88bc9019218dc0208bca809f13ec1028019020a040c3868ee7027e068400285690b3a20bc41d90690fae50aca3795df16b101060328f38803300bc00c823300320c04bbb84690082271487f916b1b2e0d9c14f82270c46491407f929900b63c74046803d2a3a14aa020c46906020104ac4804e808300bc19c811f04e6500407e9155000d0066017836101a60064892806d023e03f48aa83dd073d00660698361003250d489f8e3c803345ac16c8019008204b4af5404181a60d8402d812d0081016e67e8f3904be3c02020c205172e06641a1820929c2322433d8c18803300ac0178071025a305c27d80191ae245ac6cb818301a6041479a8e51023e1e4c78e4019805601c40968c1709f600bc0208469020a040c00c870b07f901060158071025a305c27d836101a6449408f810501fa455479a402f8056503401780411d22360c03f830108d25ddc02d8b11025a2dacbc18c17046a13ec16c8105007e01bc214808e80b700bc020807f08d2) (ReplayFast.packedGroup 6 0x3fc2398793093e0bbc4e1809e802f002c2c280b7026e4874a03802b1a76004409b800b0b0a02dc90e9407005613dc06c80070002594c0548a2d05d22962008c1370016161405b921d280e00ac96984f701b213ec06d807919fa58449ac80fb0d1e34ec6b082e90006016a005c09d016e13dc06c80bd00160084008921d026e501c4e596531a460c3400e8d3b049e0ba400b8c14803b04dc8b58d7101c1004605b84f701b2002c01080111b2e35c465d9773032601da008c011016e13dc06c800b004200741b080b709ee03640058021002200744e580f91e3a03f410b831f011d007623480a5042e1862008c0b709ee03640058021003a00c465e952b2c2235c49ac82170496007c00889cb042a040400180be8023002c00e8d712a5602dc27b80d9197a5844125801f0062008407e80111911007605b84f701b2002c0108045003a32ec0c980731b2e5dcc03bc06b139501ce05b84f701b2002c0108045003a01cc30c815b08d20b4c4e58cfc808b02dc27b80d90016008406780d122d64cec347824b003e1862010ca4d01de28a200fc00b016e13dc06c921d026e501c4e58d2300220c32005c0070c4e02dc27b80d9008a002c010801f025601cc90e8137003a501c06780d10afa1a3c2da816d245e0fc41f28561051a02d467e8d3b19de35546ae96851aad01ce05b84f7000e189c05e80d919a6058430c846905a6502c66e84a100ee024200ec09d016e13dc90e813702a21e4ca03808b003a0244a608fd5072e33fc0b08cc8803f0114010800b003e02dc27b95fb01b2337466c809927b9007e0f28793003e0c42010c07322d6365c177800b000e189c05b84f701b204ac010803f012602d466e80e18f26007205ac091234a128c0938076812745ac6cb8301280e067c1884077813a500ca6083e71fa900fe09a82ee804300fc06e400b813a02f405b84f70286056c005834f00420bbc039812b1976064c06b924b020501ce177813501c1008600580b702ae050c27b80d9020e02640108cc100aa0c5406f807700e6000c05f807d230d008605b800b020e0d3c01080e9280d008604e8007298202d401093fd046a024a05ac13d2715026604e823908d2092401b940329820264a0981bb016a4ff2083c09d02b6050c05e84f7025632ec4eb819308d2035c081c09129823f541cb83a0801702dc0ad814309ee0364005810301fa0b4c75040fd820603e405b84f701b2343c1278d232c9603f2081c0b709ee03646cb964f01fb000c6b0400b828602dc27b80fd06c23c7487a810301f20bbc8b5800a8207343c05b84f701b2023c127813d1a4634647f940fd816e050c27b80d9018603e4007808e81f302dc27b8d3b2bf602b2061cd9706ce188c78e4045813a02f405b84f701b2076c408880f0f2a1d74022846906025ddc06180f9015228b452c807114a60ba40c48a3501ae0e5c6aa8d971a7902a605b84f701b202a4691948f239e000c69840f9813a032c0038627016e13dc06c95d503ba03dc895814d0b7e0bfc085823f0db6000c35d40c3813a02dc27b80d919ae030c07b823f140a006c5088ce705d2593c66c40f7945a0d5c50740c3816e13dc06c8cdd0152365c5168fff14b1011604e80cb000e189c05e80b709ee03641b0836906ee011466e96531a4602a45168a59141e294c1a18661016205ccad184830a7e01662b4804c808b0da41b08007016e13dc0a1926719de0114061921700b101161b48361000e02f405b84f70afa0a64297818b055613c40c8813307be331c0228d5481e702740038627000600e438a8a0d1f4a284205bc105016d03be04e8a4b141603b63168038816f03cc06c80ef01e634ac0768d6701b235cc2fc80f905de365c05b80f681f325cc079c0d908d20b4cb2580f881db0364076824905a6592c9db861481db027407680d901e6306c03c800707be35941cb8bf712e60bbc6cb90ff22d6593c060813d23f21852079c09d1a56036411f80f281f3356c6b98003280503dea018d5a81db03640768d5b05a6365c4b940ed81da0c0423497771a56338c18a809d01b203ce00d8d7301df593c4b940ed81b2034ca0182e91a8a593c0018d7281cf00e450840df96d20ba45d0403f807e05d2015c02b0329036e0158140804b00ac01240a18056028206cc03f0289011e015804681af00aca3b40cd807e4aa2065c02b2eb1031e01f9768818b00ac08840c1807e424a05dc03f2c3d029601f95b2813300ac6be4091805656ba046c03f0229022e01591b4811300ac616407f8056053a03ac02b18c901c60158a3c80df00ac504406980562e0a032c02b1651018e0158c6280b700ac634404f80562e02026c03f0b6501260158b50808300ac5e5403f81b6001a01cc003047e0d5ca409229112a1adc6c940358cca0d2417086d7000635fc4db88ab0a7e216c0fb816d20d22282016c9b7264e363a013c6610c62462a010c11d01a5007600e8ba31c5e058c67e401d9ab65d8c79a4015800206341ff83ed22aa22340468d888017001c06d92a9001602d41949090801703bc0df8212800f008400a8007001604dc90e940706d22714813916b281a10b43c9801c804300ac003800b026e4874a03836900da595487881c31c4a027409696fb13da06044f480c703710056b2b8015004e008403682a4804f00540058137243a501c0038369224a))) (q (ReplayFast.packedGroup 6 0x5e0028007001a0ffc0a383f9010a003c00b8c21090a2fdc02980a506662a8a00bc005013a001c1f68019010a0044007859d106a20bc39890692856006c13f8ba0801b001400383ed010a00442c2800d002e00662b4856d0342043a00bc6d701e604c451740118022005c04e8a0c802f0274008808d003e2e6a008c09d011a00440198a528023001404e800707da0ffc082808d017a051c0088c1b183a0324242834f29822fd4a0380a50805004600784fb000e189c04686d90b0a004c1ab8039040a24cc2b6802a801f027403c800f009e02341ab8063277201d2007c08d001e01c4316806a801f001403c82050b0a004c00780af00fe0194003924f07fe016c0448485028d003e03c858500061b5cabb800f002e00442b68715112a21340989137014d005e03c80ed00490046002806d052a05ac043400f80f203b4024400980ce0016046809d002e0064003862700121b3c002800b94b2294c33080f7145a283c005853f0ac244c44f5400b945a002c1a480cd13f9002e17480f101624dc424180588013027403f819100c6016c3308079024a01a4028867300c9001600c8007002e002c0048c21000a06245fb4005813a306c31380f1001e004400280cd161e08d40758163097d003e04e8c1b0cc22da43678561051a2a8c8e48ea51762003c5874009802e1b3c00c801d01ba150c00485690212008c01483cf15b22a040b994cd1526003c5364029813a5ec433086631889002604e85430d9e009c09e855f011e29b4004937115162e6a013c5430d9e008c01483cf004e2a0453694cc8053027438280e52b465ec2013c6cf0046150c1e78ad902e6003c5494023813a037c174835715b2312cbd88790803b006400380f10016158400e857d004600fc01380ad04b633d2013c561243a1e4c0e24023813a00642b08007003a00040789207004650f4202818901ad008e00c80170ac200142a181250cbe1b3c0fb81d3042255ec0048349000e007400080f107a2139c271940b00460ba433982ef15fe020c02a402393aa2fa40418861005239da004c0070c4e03c402b800917410076078804d02da0f94055400581e20a640d08004803302740138013002e006403c805b00c6011c10286cd015e19840e98065001e010200cc09d000e063431380270026005c367801919063054644866101720ba40b98acd03320c040529777042a30fc061802f2cee0dcc1cb97210f9d006604e8027002e002c27d80191836308400e80a515460ccc133809701822c3a00ec09d1842306c27d8007031a189c5fb8397231e12144188147077626e41f283f12676057c2b484ed0f26395200cc09d002e004c013820509f6001c0c68627003a0484093801905d2008c5cd8a81003602bc4328aed0cda2dda011c2050db20d5c49980230ad215b424281a1000a0a5404b8ab08033009c1028007031a004c00b8ba115b21b641ab8019006e00c46b8957c803b005c0098027040a13ec0038001031a3b9c0d0940b006a2e8436c8357126615a41f48137003a55f201ac01309f60814773802b015e1b3c33082e9039205cc08d80d516b259a41808094805702740d08205000e06345cd8c8d0db20d5c1748933004615a42428005012e3112013c017001b02740098a4d019628b4529807114b219840b980f7001a0dda00bc00b002e00ac019802701ce28ba019c09d14562954aea93b88057027421680178016005c04e86d700060ac400f8027006600ac04e80a716d60ac411a825115de5614425883f2602363c541866d16f100cebd0866901c62bba015c09d003e16fc003818d05621b5c00180610bbe028c069883d078a0c04bbb90690e2a15a427640278dae000c3308027136e217442f883f109a386c95a402784aa096c4ba401f813a001c0c682b101422d9c5ce93b905d20d3ca60924915d600d402e4017813a000c0058007031a08fc00b8027183a007c20080c9028605640ae8baf069e11a4923804300fa3f32013c01700f208fc0038627000644dc0d5884b109a20fc42f8d8f004e2c445fc813d0cda030404b8c1706662a92013c66112ea096c4db401f813a002c00b823f000e06340018c1d080203245d7834f08d20c04bbb92471d163a340b2964f00fa275a00bc23f000652041ab8039112a226c13087b70fae0c5c0ac83728023128425182990009002e04e801f0016161405b84f701b2004411c84690496592c01596111ac2011467e801b06ee163c0bc4011803e005c05b84f701b200cc0088a2d14b203dc1748d3a8023027405b800b09ee00cc00880a92baa000c0378a05145e04c42c6802680df001c00086d701e615a42b6814880d701e4038803900dd00ce0038001003e005c008800b0b0a02dc27b80db13ae085c022802b06023424a03817b00520b540194045816e002c27d8079003e005c00884f701b234ec07e82e900b5007e00b800b0b0a02dc27b80d905a65624907801f01b6275a00fc09d0016161405b84f701b20b4c1b0834f0026032c0548a2d14b201c45298661001b0034a65809b146a01ec4fe40179b2e02dc0058585002e00ac180806a802f027405b84f701b25054008800b0b0a001c6b886272ee633f4054858f0b3228b452c8a0f14a619848e34011813a002c2c28013016e13dc06c921d026e501c969802b0022005c07d8cfd0b1e16646ae8d5903e6) (q (ReplayFast.packedGroup 4 0x2001c00707da0012000c001000600145b2808d000e041460a83ed182e50f4064801113950006046809d00120014001800d0016011c0098001000e189c01c8b93172e09f4174866115d200b49278b7280235ddc00a9298801b027400180010016003400980070c4e00e45c98b97017229f2006c0030041002e002809d000203c4003862707fe002c006853f0abe0a3401c802501ca128c00b8033140e00445084017800e189c01c8025003e16fc00b812701720fea00bc09d000e189c01c80e5004a2a0c53b801185d200b2005c00501e2001c1ff83ed0ac204bc05d943d00bd0006001800500da000400880f1000e002c1ff83f907da15840a38081025e00f484c8861280640d46f9803b2061002e002809d00fe1b3c00880f1000e189c1ff83ed001a157c1468017004e002a00bc0f10ad202ac2da4011813a000c0098c83149a004456680b91911004604e80030026320c10a81b11676011c3678b951912198405981730cf627440cc4001813a002400180070c4e000400980471906085464486cf04fa19840b99131167606647338acc8003001400383ed000213dc007d43d06220014b2a8081009638fc2b080c4801b001406380f5025d000e002800707da0044007800d0032005c00186d702621c5444a8899109a20dc89b859d16d5) (ReplayFast.packedGroup 0 0x2f40018105001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36197 : (runProg 6 (evenMask 217) (s36197,get4 s36197 0) p36197).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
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
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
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
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h76 h82 h84 h90 h91 h94 h96 h100 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s36197 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3691,Z7717,(R u1 Z3 1)⟩,⟨Z772,(R Z4782 u76 76),Z772,Z772⟩,⟨(R u100 Z1864 100),(R Z5611 u96 96),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2638,Z7023,Z2638,Z2638⟩⟩,⟨⟨Z247,Z3873,Z247,Z247⟩,⟨(R u117 Z1067 117),(R Z4961 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2023 71),(R Z5835 u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 Z2833 63),Z7216,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z386,Z4227,Z386,Z386⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5232 u120 120),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R (R Z2264 u36 36) u43 43),Z6788,(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,⟨(R Z3121 u122 122),(R Z7402 u82 82),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z638,Z4515,Z638,Z638⟩,⟨(R u65 Z1692 65),(R Z5467 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u107 Z2440 107),Z6889,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3455,(R Z7537 u82 82),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3739,(R Z7743 u28 28),(R u65 Z24 65)⟩,⟨(R u1 Z817 1),(R (R Z4823 u76 76) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u117 Z1911 117),(R (R Z5644 u96 96) u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2663,Z7051,Z2663,Z2663⟩⟩,⟨⟨Z296,Z3955,Z296,Z296⟩,⟨Z1112,(R Z4985 u96 96),Z1112,Z1112⟩,⟨Z2083,Z6325,Z2083,Z2083⟩,⟨(R Z2899 u64 64),(R Z7253 u28 28),(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z440,(R Z4330 u91 91),Z440,Z440⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96),Z5266,(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96),(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96)⟩,⟨(R Z2318 u61 61),(R Z6808 u28 28),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3317,Z7440,Z3317,Z3317⟩⟩,⟨⟨Z669,Z4584,Z669,Z669⟩,⟨(R Z1738 u36 36),(R (R Z5500 u91 91) u120 120),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2482,Z6921,Z2482,Z2482⟩,⟨Z3522,Z7584,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3778,Z7792,(R u1 Z42 1)⟩,⟨Z943,(R Z4866 u76 76),Z943,Z943⟩,⟨Z1957,(R Z5735 u120 120),Z1957,Z1957⟩,⟨(R u100 Z2700 100),Z7103,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4022 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),Z5029,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2159,Z6735,Z2159,Z2159⟩,⟨(R u121 Z2957 121),(R Z7322 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4369 u96 96),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1499 u125 125),Z5298,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 Z2351 62),Z6833,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3359,Z7480,Z3359,Z3359⟩⟩,⟨⟨Z696,Z4668,Z696,Z696⟩,⟨Z1758,(R Z5539 u120 120),Z1758,Z1758⟩,⟨(R u57 Z2515 57),(R Z6950 u82 82),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3593,Z7608,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3829,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z989 20),(R Z4924 u96 96),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u7 Z1987 7),Z5772,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2783 62),Z7185,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z339 7),Z4079,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u20 Z1193 20),(R (R Z5209 u91 91) u96 96),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u107 Z2224 107),Z6759,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7357 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z559,(R Z4431 u96 96),Z559,Z559⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R Z5433 u91 91) u96 96),(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,⟨(R u126 Z2390 126),Z6855,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3425,(R Z7510 u82 82),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4736 u76 76) u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1848 100),Z5570,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2584,Z6989,Z2584,Z2584⟩,⟨Z3641,(R Z7688 u28 28),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3708,Z7727,(R u1 Z12 1)⟩,⟨Z780,(R (R Z4803 u76 76) u91 91),Z780,Z780⟩,⟨(R u100 Z1868 100),(R Z5625 u96 96),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2644,Z7030,Z2644,Z2644⟩⟩,⟨⟨Z270,Z3877,Z270,Z270⟩,⟨Z1079,Z4968,Z1079,Z1079⟩,⟨Z2050,(R Z5844 u120 120),Z2050,Z2050⟩,⟨(R Z2848 u53 53),Z7222,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u1 Z398 1),Z4235,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R Z5239 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 (R u100 Z2270 100) 107),(R Z6794 u82 82),(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7412,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z647,Z4531,Z647,Z647⟩,⟨(R u65 Z1700 65),(R Z5481 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2456,Z6894,Z2456,Z2456⟩,⟨Z3470,(R Z7559 u82 82),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3754,(R Z7754 u28 28),(R u65 Z29 65)⟩,⟨(R u65 Z851 65),(R (R Z4831 u76 76) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1925,Z5710,Z1925,Z1925⟩,⟨Z2667,Z7063,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z307 7),(R Z3983 u76 76),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R Z1126 u94 94),Z5002,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2115 121),(R Z6533 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2933 57),Z7263,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z455,(R Z4340 u91 91),Z455,Z455⟩,⟨(R Z1469 u61 61),Z5272,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2323,Z6813,Z2323,Z2323⟩,⟨Z3323,(R Z7446 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z676,(R Z4639 u120 120),Z676,Z676⟩,⟨Z1743,(R Z5511 u96 96),Z1743,Z1743⟩,⟨Z2489,Z6927,Z2489,Z2489⟩,⟨Z3528,(R Z7589 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3784,Z7844,(R u65 Z62 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z4881 u76 76),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1966,Z5741,Z1966,Z1966⟩,⟨(R u117 Z2748 117),(R Z7128 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4030 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1163 71),Z5034,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2175,Z6740,Z2175,Z2175⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7329,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z514,Z4380,Z514,Z514⟩,⟨(R u62 Z1515 62),Z5305,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u62 Z2360 62),Z6838,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3376,Z7485,Z3376,Z3376⟩⟩,⟨⟨(R Z703 u94 94),(R Z4683 u120 120),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1788 u36 36),Z5545,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2541 121),Z6967,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3611,Z7627,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3835,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R (R u20 Z996 20) u28 28),Z4930,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u7 Z1995 7),(R Z5780 u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2790 62),(R Z7192 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z343 7),Z4103,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u20 Z1200 20),(R Z5215 u91 91),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u107 Z2234 107),Z6766,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7371,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4442 u96 96),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5438 u91 91) u96 96),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2401,Z6874,Z2401,Z2401⟩,⟨Z3434,(R Z7515 u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u71 Z740 71),(R Z4745 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1852 100),(R Z5578 u120 120),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R (R Z2608 u82 82) u122 122),(R Z6995 u28 28),(R (R Z2608 u82 82) u122 122),(R (R Z2608 u82 82) u122 122)⟩,⟨Z3647,Z7697,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3726,Z7732,(R u1 Z16 1)⟩,⟨Z799,(R (R (R Z4810 u76 76) u91 91) u120 120),Z799,Z799⟩,⟨Z1893,(R Z5630 u96 96),Z1893,Z1893⟩,⟨Z2648,Z7038,Z2648,Z2648⟩⟩,⟨⟨Z288,Z3881,Z288,Z288⟩,⟨Z1088,Z4973,Z1088,Z1088⟩,⟨(R Z2055 u36 36),(R Z5860 u120 120),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2879,Z7240,Z2879,Z2879⟩⟩,⟨⟨(R u65 Z421 65),Z4247,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R Z5244 u96 96) u120 120),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨(R u107 (R u100 Z2276 100) 107),(R Z6799 u82 82),(R u107 (R u100 Z2276 100) 107),(R u107 (R u100 Z2276 100) 107)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z7419,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨Z652,Z4547,Z652,Z652⟩,⟨Z1706,(R Z5486 u91 91),Z1706,Z1706⟩,⟨Z2463,Z6898,Z2463,Z2463⟩,⟨Z3501,(R Z7568 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3759,Z7772,(R u65 Z33 65)⟩,⟨(R Z859 u82 82),(R (R Z4836 u76 76) u96 96),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1937,Z5715,Z1937,Z1937⟩,⟨(R u20 Z2673 20),Z7077,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R u7 Z314 7),(R Z3995 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1132 7),Z5007,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6717 u82 82),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z2940 57),Z7285,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z466 u26 26),(R Z4350 u91 91),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R Z1473 u61 61),Z5286,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2336,Z6817,Z2336,Z2336⟩,⟨Z3335,Z7455,Z3335,Z3335⟩⟩,⟨⟨Z680,Z4650,Z680,Z680⟩,⟨(R u100 Z1750 100),(R Z5516 u96 96),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2500,Z6931,Z2500,Z2500⟩,⟨Z3534,(R Z7593 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3792,Z7851,(R u65 Z68 65)⟩,⟨(R u20 Z973 20),(R Z4887 u76 76),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1973,Z5761,Z1973,Z1973⟩,⟨(R u117 Z2761 117),Z7141,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4042 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1171 71),Z5040,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2185 u122 122),Z6747,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7337,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4396,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1554,(R Z5421 u91 91),Z1554,Z1554⟩,⟨(R u62 Z2367 62),(R Z6844 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3385,(R (R Z7491 u28 28) u82 82),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z710 7),(R Z4698 u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u107 (R u100 Z1793 100) 107),Z5559,(R u107 (R u100 Z1793 100) 107),(R u107 (R u100 Z1793 100) 107)⟩,⟨(R u121 Z2548 121),Z6976,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3616,Z7634,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3859,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1049 u53 53),Z4935,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2010 71),Z5818,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7198,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4195 u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5220 u91 91),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u107 Z2239 107),Z6772,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3106,Z7384,Z3106,Z3106⟩⟩,⟨⟨Z620,(R Z4448 u96 96),Z620,Z620⟩,⟨(R Z1630 u64 64),(R Z5456 u91 91),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u63 Z2411 63),Z6879,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3443,(R Z7520 u82 82),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4769 u76 76) u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1856 100),(R Z5600 u96 96),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2613,Z7004,Z2613,Z2613⟩,⟨Z3663,Z7703,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R Z7737 u28 28),(R u65 Z20 65)⟩,⟨(R Z808 u96 96),(R Z4818 u76 76),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u117 Z1900 117),(R Z5636 u96 96),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2659,(R Z7043 u28 28),Z2659,Z2659⟩⟩,⟨⟨Z292,Z3885,Z292,Z292⟩,⟨Z1101,(R Z4980 u96 96),Z1101,Z1101⟩,⟨(R u100 Z2069 100),Z6245,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2888,Z7247,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4318 u91 91) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1363 u28 28),Z5261,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u100 Z2285 100),(R Z6803 u82 82),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7435,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z656,Z4567,Z656,Z656⟩,⟨Z1732,(R Z5492 u91 91),Z1732,Z1732⟩,⟨Z2472,Z6911,Z2472,Z2472⟩,⟨Z3510,(R Z7578 u28 28),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,Z7787,(R u1 Z38 1)⟩,⟨Z917,(R Z4861 u76 76),Z917,Z917⟩,⟨Z1948,(R Z5729 u120 120),Z1948,Z1948⟩,⟨(R u20 Z2681 20),(R Z7090 u82 82),(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4006 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),Z5015,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2136,Z6725,Z2136,Z2136⟩,⟨(R u57 Z2947 57),Z7298,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4359 u91 91) u120 120),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5292,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2345 u125 125),(R Z6829 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3351,Z7459,Z3351,Z3351⟩⟩,⟨⟨Z687,(R Z4662 u120 120),Z687,Z687⟩,⟨(R u100 Z1754 100),Z5534,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2505,Z6941,Z2505,Z2505⟩,⟨Z3577,Z7600,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3825,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z980 20),(R (R Z4895 u76 76) u120 120),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1977,Z5766,Z1977,Z1977⟩,⟨(R (R u117 Z2769 117) u125 125),Z7163,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4063 u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1182,(R Z5048 u120 120),Z1182,Z1182⟩,⟨(R u107 Z2217 107),Z6753,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7341,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z551,(R Z4411 u120 120),Z551,Z551⟩,⟨(R u63 Z1566 63),(R Z5426 u91 91),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u126 Z2382 126),Z6851,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3413,(R Z7497 u82 82),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z719 7),Z4704,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u107 Z1805 107),Z5564,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2576,Z6981,Z2576,Z2576⟩,⟨Z3620,Z7654,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3863,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u117 Z1056 117),(R Z4956 u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2018 71),(R Z5825 u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z2818 126),(R Z7204 u82 82),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4211,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1235,Z5227,Z1235,Z1235⟩,⟨Z2254,Z6782,Z2254,Z2254⟩,⟨Z3116,Z7391,Z3116,Z3116⟩⟩,⟨⟨Z629,(R (R Z4459 u96 96) u120 120),Z629,Z629⟩,⟨(R u1 Z1663 1),(R (R Z5461 u91 91) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2429,Z6885,Z2429,Z2429⟩,⟨Z3449,(R Z7531 u82 82),Z3449,Z3449⟩⟩,⟨⟨Z761,(R Z4777 u76 76),Z761,Z761⟩,⟨(R u100 Z1860 100),(R (R Z5605 u96 96) u120 120),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2632,Z7010,Z2632,Z2632⟩,⟨Z3675,Z7711,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3692,Z7723,(R u1 Z4 1)⟩,⟨Z774,(R (R Z4799 u76 76) u91 91),Z774,Z774⟩,⟨(R u100 Z1865 100),(R Z5612 u96 96),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2640,Z7024,Z2640,Z2640⟩⟩,⟨⟨Z267,Z3874,Z267,Z267⟩,⟨Z1070,(R (R Z4963 u91 91) u120 120),Z1070,Z1070⟩,⟨Z2030,Z5838,Z2030,Z2030⟩,⟨(R u63 Z2834 63),(R Z7217 u28 28),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z387,Z4228,Z387,Z387⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5233,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R (R Z2267 u36 36) u43 43),Z6789,(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,⟨(R u62 Z3191 62),(R Z7406 u82 82),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z641,Z4523,Z641,Z641⟩,⟨(R u65 Z1694 65),(R Z5468 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2451 u127 127),Z6890,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3456,(R Z7538 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3741,(R Z7747 u28 28),(R u65 Z25 65)⟩,⟨(R u1 Z823 1),(R Z4824 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u117 Z1914 117),(R Z5645 u96 96),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2664,Z7056,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z302 7),(R Z3974 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1118,(R Z4986 u96 96),Z1118,Z1118⟩,⟨(R u57 Z2089 57),(R Z6357 u82 82),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2900 u64 64),Z7260,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z444,(R Z4331 u91 91),Z444,Z444⟩,⟨Z1447,Z5269,Z1447,Z1447⟩,⟨(R Z2319 u61 61),Z6809,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3319,Z7442,Z3319,Z3319⟩⟩,⟨⟨Z673,Z4623,Z673,Z673⟩,⟨(R u100 Z1739 100),(R Z5501 u91 91),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2485,Z6923,Z2485,Z2485⟩,⟨Z3524,Z7586,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3780,Z7794,(R u1 Z43 1)⟩,⟨Z956,(R Z4876 u76 76),Z956,Z956⟩,⟨Z1959,Z5736,Z1959,Z1959⟩,⟨(R u100 Z2706 100),Z7119,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4023 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1149 7),Z5030,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2160,Z6737,Z2160,Z2160⟩,⟨(R u121 Z2961 121),Z7323,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z493,(R Z4371 u96 96),Z493,Z493⟩,⟨(R u62 Z1504 62),(R Z5300 u120 120),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u62 Z2354 62),Z6834,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3372,Z7481,Z3372,Z3372⟩⟩,⟨⟨(R Z699 u94 94),Z4675,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1763,Z5540,Z1763,Z1763⟩,⟨(R u57 Z2516 57),(R Z6957 u82 82),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3594,Z7623,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3830,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u20 Z992 20) u28 28),Z4926,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u7 Z1990 7),Z5774,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2786 62),(R Z7188 u82 82),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4083,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u20 Z1195 20),(R Z5211 u91 91),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u107 Z2226 107),Z6760,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3071,Z7364,Z3071,Z3071⟩⟩,⟨⟨Z561,(R Z4437 u96 96),Z561,Z561⟩,⟨(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R Z5435 u91 91) u96 96),(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127)⟩,⟨(R u126 Z2391 126),Z6858,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3427,(R (R Z7512 u28 28) u82 82),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z733 71),(R Z4737 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1849 100),Z5572,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2586,Z6990,Z2586,Z2586⟩,⟨Z3642,(R Z7693 u28 28),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3710,Z7728,(R u1 Z13 1)⟩,⟨Z782,(R (R Z4806 u76 76) u91 91),Z782,Z782⟩,⟨(R u100 Z1869 100),(R Z5626 u96 96),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨Z2645,Z7033,Z2645,Z2645⟩⟩,⟨⟨Z272,Z3878,Z272,Z272⟩,⟨Z1082,Z4969,Z1082,Z1082⟩,⟨(R Z2052 u36 36),Z5845,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u117 Z2863 117),Z7223,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4242 u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u90 Z1317 90),(R Z5240 u96 96),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u107 Z2271 107),(R Z6795 u82 82),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 Z3201 126),(R Z7413 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z649,Z4535,Z649,Z649⟩,⟨(R u65 Z1701 65),(R Z5482 u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2458,Z6895,Z2458,Z2458⟩,⟨Z3471,(R Z7561 u82 82),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R Z7762 u28 28),(R u65 Z30 65)⟩,⟨(R u65 Z853 65),(R (R Z4832 u76 76) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1928,Z5711,Z1928,Z1928⟩,⟨Z2668,Z7071,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z3990 u76 76) u91 91),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1127 u82 82) u94 94),Z5004,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u121 Z2117 121),Z6577,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2936 57),Z7267,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4342 u91 91),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R Z1470 u61 61),(R Z5274 u120 120),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2325,Z6814,Z2325,Z2325⟩,⟨Z3326,(R Z7448 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z677,Z4641,Z677,Z677⟩,⟨Z1744,(R Z5513 u96 96),Z1744,Z1744⟩,⟨Z2490,Z6928,Z2490,Z2490⟩,⟨Z3530,(R Z7590 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3786,Z7845,(R u65 Z63 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4883 u76 76),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1969,(R Z5744 u120 120),Z1969,Z1969⟩,⟨(R u117 Z2755 117),(R Z7133 u28 28),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4031 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1165 71),Z5036,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2177,Z6743,Z2177,Z2177⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7332,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z515 u43 43),Z4383,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u62 Z1516 62),(R Z5310 u120 120),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u62 Z2362 62),(R Z6839 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3380,Z7486,Z3380,Z3380⟩⟩,⟨⟨(R Z704 u94 94),(R Z4684 u120 120),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1790 u36 36) u43 43),Z5546,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨(R u121 Z2542 121),Z6968,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3613,Z7628,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3839,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1023,Z4931,Z1023,Z1023⟩,⟨(R u7 Z1996 7),Z5781,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2792 62),Z7193,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4111 u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u20 Z1201 20),(R Z5216 u91 91),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u107 Z2236 107),Z6767,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7372,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4443 u96 96),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1614,(R (R (R Z5440 u91 91) u96 96) u120 120),Z1614,Z1614⟩,⟨Z2403,Z6875,Z2403,Z2403⟩,⟨Z3437,(R Z7516 u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z742 71),(R Z4746 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1853 100),Z5579,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R Z2610 u82 82) u122 122),(R Z6996 u28 28),(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩,⟨Z3649,Z7699,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3727,(R Z7733 u28 28),(R u1 Z17 1)⟩,⟨(R (R Z805 u76 76) u96 96),(R (R Z4813 u76 76) u96 96),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R Z1894 u53 53),(R Z5632 u96 96),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2649,(R Z7039 u82 82),Z2649,Z2649⟩⟩,⟨⟨Z289,Z3882,Z289,Z289⟩,⟨Z1093,Z4974,Z1093,Z1093⟩,⟨(R Z2056 u36 36),(R Z5866 u120 120),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2882,Z7241,Z2882,Z2882⟩⟩,⟨⟨(R u65 Z422 65),(R Z4314 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R Z5245 u96 96),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨(R u100 Z2279 100),(R Z6800 u82 82),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u63 Z3231 63),Z7421,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z653,Z4548,Z653,Z653⟩,⟨Z1712,(R Z5488 u91 91),Z1712,Z1712⟩,⟨Z2465,Z6899,Z2465,Z2465⟩,⟨Z3503,Z7569,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3760,Z7774,(R u65 Z34 65)⟩,⟨(R u20 Z868 20),(R Z4852 u76 76),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1942,Z5725,Z1942,Z1942⟩,⟨(R u20 Z2675 20),Z7078,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u7 Z315 7),(R Z3996 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),Z5010,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6718,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z2941 57),Z7288,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4351 u91 91),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1485,Z5287,Z1485,Z1485⟩,⟨Z2339,Z6818,Z2339,Z2339⟩,⟨Z3337,Z7456,Z3337,Z3337⟩⟩,⟨⟨Z682,Z4651,Z682,Z682⟩,⟨(R u100 Z1751 100),(R (R Z5518 u96 96) u120 120),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2501,Z6935,Z2501,Z2501⟩,⟨Z3572,(R Z7594 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3817,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z974 20),(R Z4889 u76 76),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1974,Z5762,Z1974,Z1974⟩,⟨(R u117 Z2764 117),Z7143,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4043 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),Z5042,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2186 u122 122),Z6749,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z3020 57),Z7338,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z547,Z4399,Z547,Z547⟩,⟨(R u63 Z1557 63),(R Z5423 u91 91),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u62 Z2368 62),(R Z6846 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3386,(R Z7492 u82 82),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z713 7),(R Z4699 u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1794 100),Z5560,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6978,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3617,Z7641,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3860,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1051,(R Z4952 u91 91),Z1051,Z1051⟩,⟨(R u71 Z2012 71),(R Z5820 u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7199,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4197,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5222 u96 96),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u107 Z2240 107),Z6773,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3107,Z7388,Z3107,Z3107⟩⟩,⟨⟨Z621,(R Z4450 u96 96),Z621,Z621⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5457 u91 91),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u63 Z2415 63),Z6880,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3445,(R (R Z7522 u28 28) u82 82),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z749 71),(R Z4770 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1857 100),(R Z5601 u96 96),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2619,Z7005,Z2619,Z2619⟩,⟨Z3670,Z7704,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R Z7739 u28 28),(R u65 Z21 65)⟩,⟨(R (R Z809 u76 76) u96 96),(R Z4819 u76 76),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1902,(R Z5638 u96 96),Z1902,Z1902⟩,⟨Z2660,Z7044,Z2660,Z2660⟩⟩,⟨⟨Z293,Z3886,Z293,Z293⟩,⟨Z1102,(R Z4981 u96 96),Z1102,Z1102⟩,⟨Z2071,Z6269,Z2071,Z2071⟩,⟨Z2890,(R Z7248 u28 28),Z2890,Z2890⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4319 u91 91) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1364 u28 28),Z5262,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2295,(R Z6804 u82 82),Z2295,Z2295⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7436,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z657,Z4571,Z657,Z657⟩,⟨(R Z1734 u36 36),(R Z5494 u91 91),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2475 u64 64),Z6913,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3512,Z7579,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3764,Z7788,(R u1 Z39 1)⟩,⟨(R u20 Z919 20),(R Z4862 u76 76),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1949,Z5730,Z1949,Z1949⟩,⟨(R u20 Z2684 20),(R Z7097 u28 28),(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4007 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),Z5016,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2151,Z6731,Z2151,Z2151⟩,⟨(R (R u57 Z2948 57) u61 61),Z7302,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z484,(R Z4362 u91 91),Z484,Z484⟩,⟨(R (R Z1496 u94 94) u125 125),Z5293,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2346 u125 125),Z6830,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3352,Z7460,Z3352,Z3352⟩⟩,⟨⟨Z689,(R Z4663 u120 120),Z689,Z689⟩,⟨Z1755,Z5535,Z1755,Z1755⟩,⟨Z2506,Z6942,Z2506,Z2506⟩,⟨Z3579,Z7601,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3826,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z982 20),(R (R Z4901 u76 76) u120 120),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u7 Z1981 7),Z5768,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7167,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u7 Z336 7),Z4067,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u20 Z1187 20),Z5049,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u107 Z2219 107),(R Z6754 u28 28),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u57 Z3033 57),Z7342,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z553,Z4415,Z553,Z553⟩,⟨(R u63 Z1571 63),(R (R Z5428 u91 91) u120 120),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u126 Z2384 126),Z6852,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3420,(R Z7498 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u7 Z720 7),(R Z4723 u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1845 100),Z5566,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2579,Z6983,Z2579,Z2579⟩,⟨Z3632,Z7655,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3864,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u117 Z1058 117),(R Z4958 u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2019 71),Z5826,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2825,(R Z7206 u82 82),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z368 71),Z4215,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1248 57),Z5228,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2255,(R Z6783 u28 28),Z2255,Z2255⟩,⟨Z3117,Z7396,Z3117,Z3117⟩⟩,⟨⟨Z631,(R Z4462 u96 96),Z631,Z631⟩,⟨(R u1 Z1666 1),(R Z5462 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2431,Z6886,Z2431,Z2431⟩,⟨Z3451,(R Z7532 u82 82),Z3451,Z3451⟩⟩,⟨⟨Z768,(R Z4778 u76 76),Z768,Z768⟩,⟨(R u100 Z1861 100),(R Z5606 u96 96),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2634,Z7012,Z2634,Z2634⟩,⟨Z3677,Z7713,Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3696,Z7724,(R u1 Z5 1)⟩,⟨Z777,(R (R (R Z4800 u76 76) u91 91) u96 96),Z777,Z777⟩,⟨(R u100 Z1866 100),(R (R Z5614 u96 96) u120 120),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2642,Z7026,Z2642,Z2642⟩⟩,⟨⟨Z268,Z3875,Z268,Z268⟩,⟨Z1076,(R Z4964 u91 91),Z1076,Z1076⟩,⟨Z2044,(R Z5840 u120 120),Z2044,Z2044⟩,⟨(R u63 Z2842 63),Z7218,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u1 Z389 1),Z4231,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5236 u96 96),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2268 u36 36),Z6791,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨(R u62 Z3192 62),(R Z7407 u82 82),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z644,Z4527,Z644,Z644⟩,⟨(R u65 Z1695 65),(R (R Z5470 u91 91) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2454,Z6892,Z2454,Z2454⟩,⟨Z3458,(R Z7557 u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3750,(R Z7750 u28 28),(R u65 Z27 65)⟩,⟨(R u1 Z828 1),(R (R Z4828 u76 76) u96 96),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1919,(R (R Z5650 u96 96) u120 120),Z1919,Z1919⟩,⟨Z2665,Z7059,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z304 7),(R Z3975 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1123 u82 82) u94 94),(R (R Z4988 u96 96) u120 120),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R u57 Z2093 57),Z6497,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z2903 u64 64),Z7261,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨Z447,(R Z4338 u91 91),Z447,Z447⟩,⟨Z1450,Z5270,Z1450,Z1450⟩,⟨(R Z2320 u61 61),Z6810,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3321,Z7443,Z3321,Z3321⟩⟩,⟨⟨Z674,Z4627,Z674,Z674⟩,⟨(R u100 Z1740 100),(R (R Z5506 u91 91) u120 120),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2487,Z6925,Z2487,Z2487⟩,⟨Z3525,Z7587,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3782,Z7804,(R u1 Z44 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z4877 u76 76),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1963,Z5738,Z1963,Z1963⟩,⟨(R (R Z2714 u84 84) u120 120),Z7124,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4026 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1158 71),Z5031,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2161,(R Z6738 u28 28),Z2161,Z2161⟩,⟨(R u121 Z2962 121),Z7325,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z496,(R Z4372 u96 96),Z496,Z496⟩,⟨(R u62 Z1509 62),Z5301,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 Z2356 62),Z6835,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3373,Z7482,Z3373,Z3373⟩⟩,⟨⟨(R Z701 u94 94),Z4676,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1765,Z5543,Z1765,Z1765⟩,⟨(R u121 Z2535 121),(R Z6961 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3595,Z7624,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3831,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u20 Z994 20) u28 28),Z4927,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u7 Z1992 7),(R Z5776 u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2787 62),Z7189,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z341 7),Z4091,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1197,(R Z5212 u91 91),Z1197,Z1197⟩,⟨(R u107 Z2232 107),Z6762,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3092 u64 64),Z7365,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z564,(R Z4439 u96 96),Z564,Z564⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5436 u91 91) u96 96),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u126 Z2393 126),Z6859,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3428,(R Z7513 u82 82),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4738 u76 76) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1850 100),(R Z5574 u120 120),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2598,(R Z6992 u28 28),Z2598,Z2598⟩,⟨Z3644,(R Z7695 u28 28),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3713,Z7729,(R u1 Z14 1)⟩,⟨Z783,(R (R Z4807 u76 76) u91 91),Z783,Z783⟩,⟨(R u100 Z1870 100),(R Z5627 u96 96),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2646,Z7034,Z2646,Z2646⟩⟩,⟨⟨Z285,Z3879,Z285,Z285⟩,⟨Z1083,Z4971,Z1083,Z1083⟩,⟨(R Z2053 u36 36),(R Z5854 u120 120),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u117 Z2864 117),Z7226,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4243 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R Z5241 u96 96),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨(R u107 (R u100 Z2273 100) 107),(R (R Z6796 u28 28) u82 82),(R u107 (R u100 Z2273 100) 107),(R u107 (R u100 Z2273 100) 107)⟩,⟨(R u126 Z3202 126),Z7414,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z650,(R Z4541 u120 120),Z650,Z650⟩,⟨(R u65 Z1703 65),(R Z5483 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2459,Z6896,Z2459,Z2459⟩,⟨Z3472,(R Z7562 u82 82),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3757,(R Z7765 u28 28),(R u65 Z31 65)⟩,⟨(R u65 Z854 65),(R (R Z4833 u76 76) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1931,Z5712,Z1931,Z1931⟩,⟨(R u20 Z2670 20),(R Z7072 u28 28),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z3991 u76 76) u91 91),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1128 u82 82) u94 94),Z5005,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R u121 Z2119 121),Z6581,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2937 57),Z7283,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z462,(R Z4343 u91 91),Z462,Z462⟩,⟨(R Z1471 u61 61),Z5275,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2332,Z6815,Z2332,Z2332⟩,⟨Z3328,(R Z7449 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z678,Z4643,Z678,Z678⟩,⟨Z1746,(R Z5514 u96 96),Z1746,Z1746⟩,⟨Z2498,Z6929,Z2498,Z2498⟩,⟨Z3531,(R Z7591 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3787,Z7846,(R u65 Z65 65)⟩,⟨(R Z969 u91 91),(R Z4884 u76 76),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1971,Z5745,Z1971,Z1971⟩,⟨(R u117 Z2757 117),Z7139,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4038 u76 76) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1167 71),Z5037,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2180,Z6744,Z2180,Z2180⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7334,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z518 u43 43),Z4391,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u62 Z1520 62),(R (R Z5418 u91 91) u96 96),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2364 62),(R Z6841 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3382,Z7488,Z3382,Z3382⟩⟩,⟨⟨Z705,Z4687,Z705,Z705⟩,⟨(R Z1791 u43 43),(R Z5548 u120 120),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6973,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3614,Z7629,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3854,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1044,Z4932,Z1044,Z1044⟩,⟨(R u7 Z1997 7),(R Z5786 u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2795 u53 53),Z7194,(R Z2795 u53 53),(R Z2795 u53 53)⟩⟩,⟨⟨(R u71 Z361 71),Z4115,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5217 u91 91),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u107 Z2237 107),Z6768,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3102,Z7373,Z3102,Z3102⟩⟩,⟨⟨Z599,(R Z4446 u96 96),Z599,Z599⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5441 u91 91) u96 96),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u63 Z2404 63),Z6876,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3439,(R Z7517 u82 82),Z3439,Z3439⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4748 u76 76) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1854 100),(R Z5584 u120 120),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R Z2611 u82 82) u122 122),Z7001,(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,⟨Z3651,Z7700,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3729,(R Z7734 u28 28),(R u1 Z18 1)⟩,⟨(R Z806 u76 76),(R Z4815 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1897 u53 53),(R Z5633 u96 96),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2655,Z7040,Z2655,Z2655⟩⟩,⟨⟨Z290,Z3883,Z290,Z290⟩,⟨Z1098,(R Z4976 u120 120),Z1098,Z1098⟩,⟨(R u100 Z2057 100),Z6145,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2884,Z7243,Z2884,Z2884⟩⟩,⟨⟨(R u65 Z424 65),(R Z4315 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1358,Z5258,Z1358,Z1358⟩,⟨Z2280,(R Z6801 u82 82),Z2280,Z2280⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7430,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z654,Z4559,Z654,Z654⟩,⟨Z1720,(R Z5489 u91 91),Z1720,Z1720⟩,⟨Z2467,Z6900,Z2467,Z2467⟩,⟨Z3505,Z7572,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3761,Z7778,(R u1 Z36 1)⟩,⟨(R u20 Z877 20),(R Z4854 u76 76),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1943,Z5726,Z1943,Z1943⟩,⟨Z2677,Z7080,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z3997 u76 76) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1137 7),Z5013,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2126 121),Z6719,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2945 57),Z7290,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z473,(R (R Z4357 u91 91) u120 120),Z473,Z473⟩,⟨Z1487,(R Z5289 u120 120),Z1487,Z1487⟩,⟨(R Z2342 u125 125),Z6821,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3339,Z7457,Z3339,Z3339⟩⟩,⟨⟨Z683,Z4654,Z683,Z683⟩,⟨(R u100 Z1752 100),(R Z5519 u96 96),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2502,Z6937,Z2502,Z2502⟩,⟨Z3574,(R Z7595 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z88,Z3823,Z88,Z88⟩,⟨(R u20 Z976 20),(R (R Z4891 u76 76) u120 120),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1975,Z5763,Z1975,Z1975⟩,⟨(R (R u117 Z2766 117) u125 125),Z7148,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4044 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1174 71),(R Z5044 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2187 u122 122),(R Z6750 u82 82),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z3022 57),Z7339,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z548,Z4400,Z548,Z548⟩,⟨Z1558,(R Z5424 u91 91),Z1558,Z1558⟩,⟨(R u126 Z2377 126),Z6848,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3388,(R Z7494 u82 82),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z714 7),(R Z4700 u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1797 100),Z5561,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6979,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3618,Z7652,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3861,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1053 117),(R (R Z4953 u91 91) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2013 71),Z5821,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z2815 126),Z7200,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4199,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),Z5224,(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R u107 Z2241 107),(R Z6779 u82 82),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3114,Z7389,Z3114,Z3114⟩⟩,⟨⟨Z625,(R Z4451 u96 96),Z625,Z625⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5458 u91 91),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2423 u43 43),Z6881,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3446,(R (R Z7527 u28 28) u82 82),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4771 u76 76) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1858 100),(R Z5602 u96 96),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2620,Z7006,Z2620,Z2620⟩,⟨Z3671,Z7705,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,(R Z7740 u28 28),(R u65 Z22 65)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z4820 u76 76),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u117 Z1903 117),(R (R Z5640 u96 96) u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2661,Z7048,Z2661,Z2661⟩⟩,⟨⟨Z294,(R Z3915 u91 91),Z294,Z294⟩,⟨Z1105,(R Z4983 u96 96),Z1105,Z1105⟩,⟨(R u100 Z2074 100),Z6273,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2891,(R Z7250 u28 28),Z2891,Z2891⟩⟩,⟨⟨(R u65 Z431 65),(R Z4325 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1365 u28 28),Z5263,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2310,(R Z6805 u82 82),Z2310,Z2310⟩,⟨(R u126 Z3302 126),Z7437,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z663,(R Z4579 u120 120),Z663,Z663⟩,⟨(R Z1735 u36 36),(R (R Z5496 u91 91) u120 120),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2477 u64 64),Z6919,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3515,Z7581,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3775,Z7789,(R u1 Z40 1)⟩,⟨(R u20 Z924 20),(R Z4863 u76 76),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1951,Z5732,Z1951,Z1951⟩,⟨Z2694,Z7098,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z320 71),(R Z4010 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1145 7),(R Z5018 u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2154,Z6733,Z2154,Z2154⟩,⟨(R u121 Z2955 121),Z7304,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4363 u91 91),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5295 u120 120),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2347 u125 125),Z6831,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3353,Z7464,Z3353,Z3353⟩⟩,⟨⟨Z691,Z4666,Z691,Z691⟩,⟨Z1756,Z5536,Z1756,Z1756⟩,⟨Z2507,Z6945,Z2507,Z2507⟩,⟨Z3589,Z7602,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3827,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z983 20),(R Z4922 u91 91),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u7 Z1984 7),Z5769,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7168,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),Z4068,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u20 Z1189 20),(R Z5054 u120 120),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u107 Z2220 107),Z6755,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u121 Z3046 121),Z7348,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z555,Z4416,Z555,Z555⟩,⟨Z1574,(R Z5429 u91 91),Z1574,Z1574⟩,⟨(R u126 Z2386 126),Z6853,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3422,(R Z7499 u82 82),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z722 7),(R Z4724 u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1846 100),Z5567,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2581,Z6986,Z2581,Z2581⟩,⟨Z3633,Z7657,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3866,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u117 Z1062 117),(R Z4959 u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u71 Z2021 71),(R Z5829 u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u63 Z2830 63),(R Z7210 u82 82),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z369 71),Z4221,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1250 57),Z5229,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2258,Z6784,Z2258,Z2258⟩,⟨(R Z3118 u122 122),(R Z7398 u82 82),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z632,(R Z4463 u96 96),Z632,Z632⟩,⟨(R u1 Z1672 1),(R Z5465 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u107 Z2434 107),(R Z6887 u82 82),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3452,(R Z7534 u82 82),Z3452,Z3452⟩⟩,⟨⟨Z770,(R Z4779 u76 76),Z770,Z770⟩,⟨(R u100 Z1862 100),(R Z5609 u96 96),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2635,Z7016,Z2635,Z2635⟩,⟨Z3689,Z7714,Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3707,Z7725,(R u1 Z7 1)⟩,⟨Z778,(R (R Z4802 u76 76) u91 91),Z778,Z778⟩,⟨(R u100 Z1867 100),(R Z5615 u96 96),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2643,Z7028,Z2643,Z2643⟩⟩,⟨⟨Z269,Z3876,Z269,Z269⟩,⟨Z1077,(R Z4966 u96 96),Z1077,Z1077⟩,⟨Z2046,Z5841,Z2046,Z2046⟩,⟨(R u63 Z2843 63),Z7219,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u1 Z392 1),Z4232,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1279 121),(R Z5237 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2269 107),(R Z6793 u82 82),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u62 Z3193 62),(R Z7409 u82 82),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z646,Z4529,Z646,Z646⟩,⟨(R u65 Z1698 65),(R Z5471 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2455,Z6893,Z2455,Z2455⟩,⟨Z3469,(R Z7558 u82 82),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3753,(R Z7753 u28 28),(R u65 Z28 65)⟩,⟨(R u65 Z849 65),(R (R Z4830 u76 76) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1924,Z5709,Z1924,Z1924⟩,⟨Z2666,Z7062,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z306 7),(R Z3982 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1124 u82 82) u94 94),(R Z4989 u96 96),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6525,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R Z2904 u64 64),Z7262,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z453,(R Z4339 u91 91),Z453,Z453⟩,⟨Z1461,Z5271,Z1461,Z1461⟩,⟨(R Z2321 u61 61),Z6811,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3322,(R Z7444 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z675,Z4631,Z675,Z675⟩,⟨(R u100 Z1741 100),(R Z5510 u96 96),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2488,Z6926,Z2488,Z2488⟩,⟨Z3527,(R Z7588 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3783,Z7823,(R u1 Z45 1)⟩,⟨(R Z966 u84 84),(R (R Z4880 u76 76) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1965,(R Z5740 u120 120),Z1965,Z1965⟩,⟨(R u117 Z2746 117),Z7126,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4027 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1161 71),(R Z5033 u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2162,Z6739,Z2162,Z2162⟩,⟨(R u121 Z2963 121),Z7326,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z499,Z4379,Z499,Z499⟩,⟨(R u62 Z1510 62),(R Z5304 u120 120),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 Z2358 62),Z6837,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3375,Z7484,Z3375,Z3375⟩⟩,⟨⟨(R Z702 u94 94),(R Z4681 u120 120),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1787 u36 36) u43 43),Z5544,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6965,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3596,Z7625,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z141,Z3832,Z141,Z141⟩,⟨(R (R u20 Z995 20) u28 28),Z4929,(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R u7 Z1993 7),Z5777,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2789 62),Z7191,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z342 7),Z4095,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u20 Z1199 20),(R Z5214 u91 91),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u107 Z2233 107),Z6763,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7367,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4440 u96 96),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R Z5437 u91 91) u96 96),(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,⟨(R u126 Z2394 126),Z6865,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3430,(R Z7514 u82 82),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z739 71),(R Z4744 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1851 100),Z5575,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R Z2607 u122 122),(R Z6993 u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3645,(R Z7696 u28 28),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3725,Z7730,(R u1 Z15 1)⟩,⟨Z788,(R (R Z4808 u76 76) u91 91),Z788,Z788⟩,⟨Z1871,(R (R Z5629 u96 96) u120 120),Z1871,Z1871⟩,⟨Z2647,Z7035,Z2647,Z2647⟩⟩,⟨⟨Z287,Z3880,Z287,Z287⟩,⟨Z1087,Z4972,Z1087,Z1087⟩,⟨Z2054,Z5855,Z2054,Z2054⟩,⟨(R (R Z2876 u120 120) u127 127),Z7239,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4244 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5242 u96 96),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u107 Z2274 107),(R Z6797 u82 82),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u126 Z3207 126),Z7418,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z651,(R Z4543 u120 120),Z651,Z651⟩,⟨(R u65 Z1704 65),(R (R Z5485 u91 91) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2461,Z6897,Z2461,Z2461⟩,⟨Z3475,(R Z7564 u82 82),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3758,Z7771,(R u65 Z32 65)⟩,⟨(R u65 Z856 65),(R (R (R Z4835 u76 76) u96 96) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1935,(R Z5714 u120 120),Z1935,Z1935⟩,⟨Z2671,Z7073,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z310 7),(R Z3994 u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1129,Z5006,Z1129,Z1129⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6713,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z2939 57),Z7284,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4349 u91 91),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R Z1472 u61 61),Z5285,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2334,Z6816,Z2334,Z2334⟩,⟨Z3333,(R Z7451 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z679,Z4644,Z679,Z679⟩,⟨(R u100 Z1749 100),(R Z5515 u96 96),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2499,Z6930,Z2499,Z2499⟩,⟨Z3533,(R Z7592 u28 28),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3789,Z7847,(R u65 Z66 65)⟩,⟨(R u20 Z971 20),(R (R Z4886 u76 76) u120 120),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1972,(R Z5750 u120 120),Z1972,Z1972⟩,⟨(R u117 Z2758 117),Z7140,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4039 u76 76) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1169 71),(R Z5039 u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2183 u122 122),Z6746,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7335,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z519 u43 43),Z4392,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1553,(R Z5420 u91 91),Z1553,Z1553⟩,⟨(R u62 Z2365 62),(R Z6843 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3384,(R Z7490 u82 82),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z707 7),Z4688,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1792 100),Z5549,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u121 Z2547 121),Z6974,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3615,Z7630,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z194,Z3858,Z194,Z194⟩,⟨(R Z1046 u53 53),(R Z4934 u120 120),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u71 Z2007 71),Z5817,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7197,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4116,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R Z5219 u91 91) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R u107 Z2238 107),Z6770,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3104,Z7383,Z3104,Z3104⟩⟩,⟨⟨Z609,(R Z4447 u96 96),Z609,Z609⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5454 u91 91),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u63 Z2409 63),Z6878,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3441,(R Z7518 u82 82),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z746 71),(R Z4749 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1855 100),(R Z5598 u96 96),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R (R Z2612 u82 82) u122 122),Z7003,(R (R Z2612 u82 82) u122 122),(R (R Z2612 u82 82) u122 122)⟩,⟨Z3661,Z7701,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3732,(R Z7736 u28 28),(R u65 Z19 65)⟩,⟨(R (R Z807 u76 76) u96 96),(R Z4816 u76 76),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1899,(R (R Z5635 u96 96) u120 120),Z1899,Z1899⟩,⟨Z2658,Z7042,Z2658,Z2658⟩⟩,⟨⟨Z291,Z3884,Z291,Z291⟩,⟨Z1100,Z4977,Z1100,Z1100⟩,⟨(R u100 Z2067 100),Z6209,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2885,Z7244,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z427 65),(R Z4316 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1362 u28 28),Z5260,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u100 Z2282 100),(R Z6802 u82 82),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7431,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z655,Z4562,Z655,Z655⟩,⟨Z1729,(R (R Z5491 u91 91) u120 120),Z1729,Z1729⟩,⟨Z2469,Z6906,Z2469,Z2469⟩,⟨Z3509,Z7575,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3762,Z7780,(R u1 Z37 1)⟩,⟨(R u20 Z880 20),(R Z4857 u76 76),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨Z1945,Z5727,Z1945,Z1945⟩,⟨(R u20 Z2679 20),(R Z7086 u82 82),(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z3999 u76 76) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),Z5014,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2128 121),Z6720,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2946 57),Z7295,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4358 u91 91) u120 120),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1490,Z5290,Z1490,Z1490⟩,⟨(R Z2344 u125 125),Z6822,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3341,Z7458,Z3341,Z3341⟩⟩,⟨⟨Z685,Z4655,Z685,Z685⟩,⟨(R u100 Z1753 100),Z5532,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2503,Z6940,Z2503,Z2503⟩,⟨Z3575,(R Z7596 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3824,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z977 20),(R Z4892 u76 76),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1976,(R Z5765 u120 120),Z1976,Z1976⟩,⟨(R (R u117 Z2767 117) u125 125),Z7158,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z334,Z4055,Z334,Z334⟩,⟨(R u71 Z1175 71),Z5045,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2188 u122 122),Z6751,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7340,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z550,Z4403,Z550,Z550⟩,⟨(R u63 Z1560 63),(R Z5425 u91 91),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u126 Z2380 126),Z6849,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3390,(R Z7496 u82 82),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z716 7),Z4703,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u107 (R u100 Z1799 100) 107),(R Z5563 u120 120),(R u107 (R u100 Z1799 100) 107),(R u107 (R u100 Z1799 100) 107)⟩,⟨Z2560,Z6980,Z2560,Z2560⟩,⟨Z3619,Z7653,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3862,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1054,(R Z4955 u91 91),Z1054,Z1054⟩,⟨(R u71 Z2016 71),Z5823,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z2816 126),(R Z7202 u82 82),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4203 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),Z5225,(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨Z2242,Z6780,Z2242,Z2242⟩,⟨Z3115,Z7390,Z3115,Z3115⟩⟩,⟨⟨Z628,(R (R Z4458 u96 96) u120 120),Z628,Z628⟩,⟨Z1659,(R Z5459 u91 91),Z1659,Z1659⟩,⟨(R u107 Z2428 107),Z6884,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3447,(R (R Z7529 u28 28) u82 82),Z3447,Z3447⟩⟩,⟨⟨Z758,(R Z4774 u76 76),Z758,Z758⟩,⟨(R u100 Z1859 100),(R Z5603 u96 96),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2623,Z7007,Z2623,Z2623⟩,⟨Z3672,Z7710,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3738,(R Z7742 u28 28),(R u65 Z23 65)⟩,⟨(R u1 Z814 1),(R Z4821 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1905 117),(R Z5641 u96 96),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2662,Z7049,Z2662,Z2662⟩⟩,⟨⟨Z295,Z3947,Z295,Z295⟩,⟨Z1106,(R Z4984 u96 96),Z1106,Z1106⟩,⟨(R Z2080 u120 120),Z6305,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z2897,(R Z7252 u28 28),Z2897,Z2897⟩⟩,⟨⟨Z436,(R Z4327 u91 91),Z436,Z436⟩,⟨(R Z1366 u28 28),(R Z5265 u120 120),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2316 u61 61),Z6807,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),Z7439,(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨Z664,Z4583,Z664,Z664⟩,⟨(R Z1736 u36 36),(R Z5497 u91 91),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2480 u64 64),Z6920,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3519,Z7583,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3776,Z7791,(R u1 Z41 1)⟩,⟨(R u20 Z926 20),(R (R Z4865 u76 76) u120 120),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1954,Z5733,Z1954,Z1954⟩,⟨(R u100 Z2695 100),Z7102,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4011 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1146 7),Z5019,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2157,(R Z6734 u82 82),Z2157,Z2157⟩,⟨(R u121 Z2956 121),Z7320,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4364 u91 91),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5296,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2348,Z6832,Z2348,Z2348⟩,⟨Z3355,Z7479,Z3355,Z3355⟩⟩,⟨⟨Z693,Z4667,Z693,Z693⟩,⟨Z1757,Z5537,Z1757,Z1757⟩,⟨(R u57 Z2509 57),(R Z6948 u82 82),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3591,Z7603,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3828,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z986 20),Z4923,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u7 Z1986 7),(R Z5771 u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2772,Z7179,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z338 7),(R Z4071 u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1191,(R Z5208 u91 91),Z1191,Z1191⟩,⟨(R u107 Z2222 107),Z6757,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7350,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z557,(R Z4427 u96 96),Z557,Z557⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5432 u91 91) u96 96),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u126 Z2388 126),Z6854,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3424,(R Z7503 u82 82),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z723 7),(R Z4734 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1847 100),(R Z5569 u120 120),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2582,Z6988,Z2582,Z2582⟩,⟨Z3635,Z7663,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3868,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u117 Z1064 117),(R Z4960 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2022 71),Z5830,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2831,(R Z7211 u82 82),Z2831,Z2831⟩⟩,⟨⟨(R u71 Z370 71),Z4223,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1251 57),Z5230,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2261,Z6785,Z2261,Z2261⟩,⟨(R Z3120 u122 122),(R Z7400 u82 82),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z635,(R Z4464 u96 96),Z635,Z635⟩,⟨(R u65 Z1689 65),(R Z5466 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u107 Z2438 107),Z6888,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3454,(R Z7535 u82 82),Z3454,Z3454⟩⟩,⟨⟨Z771,(R (R Z4781 u76 76) u120 120),Z771,Z771⟩,⟨(R u100 Z1863 100),(R Z5610 u96 96),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2637,Z7019,Z2637,Z2637⟩,⟨Z3690,Z7716,Z3690,Z3690⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36197 ok36197)
