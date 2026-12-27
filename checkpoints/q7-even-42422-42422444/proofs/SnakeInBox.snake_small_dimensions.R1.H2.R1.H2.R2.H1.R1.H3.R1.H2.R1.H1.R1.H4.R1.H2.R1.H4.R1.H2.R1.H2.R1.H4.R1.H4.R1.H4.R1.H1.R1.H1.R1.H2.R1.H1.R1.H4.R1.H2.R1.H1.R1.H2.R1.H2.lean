import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s29079 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3219847) (lf 90117) (lf 90117)) (node (lf 12953329823) (lf 7822284272944942678060) (lf 12953329823) (lf 12953329823)) (node (lf 48933703852101) (lf 7305604282303086018568) (lf 48933703852101) (lf 48933703852101)) (node (lf 1957999) (lf 7674737355146901635140) (lf 1957999) (lf 1957999))) (node (node (lf 614411) (lf 100064618659894) (lf 614411) (lf 614411)) (node (lf 11068532865973856059404) (lf 12214648886) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1080978823360086160) (lf 7010429357724455305228) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 991351)) (node (node (lf 10134659219) (lf 7822194192156302082076) (lf 10134659219) (lf 10134659219)) (node (lf 11437260579116744491030) (lf 116561655005256) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8120901705) (lf 1044926383752790048) (lf 8120901705) (lf 8120901705)) (lf 3178773)) (node (node (lf 10671595675) (lf 94564845453352) (lf 10671595675) (lf 10671595675)) (node (lf 106115288670369) (lf 8412697198885266473044) (lf 106115288670369) (lf 106115288670369)) (node (lf 6913024035) (lf 909828291610361904) (lf 6913024035) (lf 6913024035)) (lf 3293511))) (node (node (node (lf 1597573) (lf 100064618266635) (lf 1597573) (lf 1597573)) (node (lf 1417349) (lf 116559775957036) (lf 1417349) (lf 1417349)) (node (lf 1044945627757707400) (lf 7231889363602151653384) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 131957436268718) (lf 1071984267951456326) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 647185) (lf 14227767307) (lf 647185) (lf 647185)) (node (lf 7449468971) (lf 8634058111277509328950) (lf 7449468971) (lf 7449468971)) (node (lf 14430134467) (lf 828759097855049740) (lf 14430134467) (lf 14430134467)) (lf 1693419988264583256)) (node (node (lf 14295408787) (lf 7379562406379015110684) (lf 14295408787) (lf 14295408787)) (node (lf 12953526455) (lf 8634040106774604464200) (lf 12953526455) (lf 12953526455)) (node (lf 990912328639266970) (lf 882793493800976416) (lf 990912328639266970) (lf 990912328639266970)) (lf 3473693)) (node (node (lf 51129505521677) (lf 13422362664) (lf 51129505521677) (lf 51129505521677)) (node (lf 14161584323) (lf 1026938369630568534) (lf 14161584323) (lf 14161584323)) (node (lf 15638241477) (lf 936845485422542896) (lf 15638241477) (lf 15638241477)) (lf 3359063))) (node (node (node (lf 4630618117) (lf 100064618266664) (lf 4630618117) (lf 4630618117)) (node (lf 100066766635142) (lf 8412679162496524402732) (lf 100066766635142) (lf 100066766635142)) (node (lf 5436465227) (lf 1071957875511640072) (lf 5436465227) (lf 5436465227)) (lf 141303419363505)) (node (node (lf 1695879) (lf 16644104312) (lf 1695879) (lf 1695879)) (node (lf 62125695688745) (lf 900825485436059712) (lf 62125695688745) (lf 62125695688745)) (node (lf 990909030104334484) (lf 828753600833699860) (lf 990909030104334484) (lf 990909030104334484)) (lf 7449862207)) (node (node (lf 10256777044239291965446) (lf 116558702215196) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4362575901) (lf 119860995244116) (lf 4362575901) (lf 4362575901)) (node (lf 6376054863) (lf 8191147093527231856678) (lf 6376054863) (lf 6376054863)) (lf 3162411)) (node (node (lf 990879889489084564) (lf 116555078336552) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125907571875973) (lf 9150639028225121796196) (lf 125907571875973) (lf 125907571875973)) (node (lf 1117024664621449416) (lf 909834889216999492) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3424613))) (node (node (node (lf 581639) (lf 900814492534374444) (lf 581639) (lf 581639)) (node (lf 15772000427) (lf 9150666019036560490540) (lf 15772000427) (lf 15772000427)) (node (lf 16040714443) (lf 1044943974328483848) (lf 16040714443) (lf 16040714443)) (lf 958547)) (node (node (lf 9731940489) (lf 1053962166686400519) (lf 9731940489) (lf 9731940489)) (node (lf 132504104607917) (lf 9150539929242110165056) (lf 132504104607917) (lf 132504104607917)) (node (lf 135804116066455) (lf 855785094336987158) (lf 135804116066455) (lf 135804116066455)) (lf 3178761)) (node (node (lf 12416376969) (lf 9150566931048665137180) (lf 12416376969) (lf 12416376969)) (node (lf 864796144030826654) (lf 136354072559706) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6376103969) (lf 891803991590617126) (lf 6376103969) (lf 6376103969)) (lf 3277119)) (node (node (lf 10805829783) (lf 136347495743528) (lf 10805829783) (lf 10805829783)) (node (lf 113812943986883) (lf 828739306377019400) (lf 113812943986883) (lf 113812943986883)) (node (lf 1062978719843958954) (lf 15570763864) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3375473)))) (node (node (node (node (lf 155655) (lf 3441021) (lf 155655) (lf 155655)) (node (lf 12953329809) (lf 864785693300752428) (lf 12953329809) (lf 12953329809)) (node (lf 114912455614661) (lf 1044923083607244808) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129856929839) (lf 8191291225207982391364) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1663115) (lf 12885426187) (lf 1663115) (lf 1663115)) (node (lf 15906218155) (lf 8043735279319965663286) (lf 15906218155) (lf 15906218155)) (node (lf 1728595) (lf 7674512144379207122956) (lf 1728595) (lf 1728595)) (lf 974951)) (node (node (lf 14161207443) (lf 774704904660156444) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091751) (lf 13422608456) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765570287955625000986) (lf 882806692772347936) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3211543)) (node (node (lf 10671579283) (lf 1026920777309929512) (lf 10671579283) (lf 10671579283)) (node (lf 869299194036617376) (lf 9150566961834990714964) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15772442819) (lf 127555698294832) (lf 15772442819) (lf 15772442819)) (lf 3244363))) (node (node (node (lf 1204363) (lf 774704900767711243) (lf 1204363) (lf 1204363)) (node (lf 125355869618308) (lf 11543560236) (lf 125355869618308) (lf 125355869618308)) (node (lf 12175256455500754599946) (lf 7305703361494888349704) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131407344681134) (lf 1044957172897398858) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 647215) (lf 14630871130) (lf 647215) (lf 647215)) (node (lf 11879702699) (lf 8634103147273783115830) (lf 11879702699) (lf 11879702699)) (node (lf 8043744303020015894674) (lf 936849886958714892) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1153058410315186360)) (node (node (lf 1220741) (lf 8043645193033766928412) (lf 1220741) (lf 1220741)) (node (lf 136902151184567) (lf 8855419050058031251528) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241869909) (lf 1044949473497317408) (lf 6241869909) (lf 6241869909)) (lf 3211553)) (node (node (lf 85837127663781805736280076) (lf 1026930672914726952) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15235342531) (lf 1053959967663243350) (lf 15235342531) (lf 15235342531)) (node (lf 13208400242012121219142) (lf 1071953475720118320) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3440987))) (node (node (node (lf 1122437) (lf 327687) (lf 1122437) (lf 1122437)) (node (lf 162730942472230) (lf 981879283612598316) (lf 162730942472230) (lf 162730942472230)) (node (lf 5302214727) (lf 8191210127429340741640) (lf 5302214727) (lf 5302214727)) (lf 132507057660081)) (node (node (lf 7600842271574581133446) (lf 981901276059746388) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 62125695672337) (lf 117660629778496) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232775720983) (lf 891794095985967124) (lf 52232775720983) (lf 52232775720983)) (lf 210014103650366)) (node (node (lf 14429642899) (lf 10469818396) (lf 14429642899) (lf 14429642899)) (node (lf 4362592311) (lf 131955623329876) (lf 4362592311) (lf 4362592311)) (node (lf 778271) (lf 882806693175001126) (lf 778271) (lf 778271)) (lf 3326251)) (node (node (lf 1302559) (lf 1053959967663112232) (lf 1302559) (lf 1302559)) (node (lf 1026930679425286276) (lf 1117024657037197414) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13355938164705535475754) (lf 936857586492899398) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3359079))) (node (node (node (lf 1630343) (lf 981879285827190828) (lf 1630343) (lf 1630343)) (node (lf 8633859947400709554314) (lf 864791190858891318) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8781650092566125297862) (lf 1044949471886704648) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 811091)) (node (node (lf 10805715081) (lf 1053967664244621323) (lf 10805715081) (lf 10805715081)) (node (lf 1080969475564880044) (lf 8412697187890150195264) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1108003719927611542) (lf 999900282413105174) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3293449)) (node (node (lf 12416458889) (lf 1053928081826037788) (lf 12416458889) (lf 12416458889)) (node (lf 35738356162593) (lf 136354743648356) (lf 35738356162593) (lf 35738356162593)) (node (lf 6241853473) (lf 1044949473899970598) (lf 6241853473) (lf 6241853473)) (lf 3408193)) (node (node (lf 12819095707) (lf 7084369473998944649260) (lf 12819095707) (lf 12819095707)) (node (lf 7896134315035445444742) (lf 1044912088490803208) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315742821) (lf 130857454469230) (lf 7315742821) (lf 7315742821)) (lf 3482023)))) (node (node (node (node (lf 286739) (lf 3359103) (lf 286739) (lf 286739)) (node (lf 1400995) (lf 109962706092076) (lf 1400995) (lf 1400995)) (node (lf 114912455614601) (lf 7305658325498614562824) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449960527) (lf 7674755370644922777670) (lf 7449960527) (lf 7449960527))) (node (node (lf 9887652990688889487364) (lf 1026926274868150283) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1062946280693907596) (lf 9150539923744552026166) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5704933395) (lf 8781316788803793485836) (lf 5704933395) (lf 5704933395)) (lf 7986798647)) (node (node (lf 1243008891726479364) (lf 7084369465202851627036) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 135802102669463) (lf 7896161336625625464904) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610379350171) (lf 999900283084193824) (lf 122610379350171) (lf 122610379350171)) (lf 3162395)) (node (node (lf 8043492070650799079562) (lf 900825483422728232) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1153027619828400288) (lf 1053958868151615572) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 13134604257418382426180) (lf 1044939578966261808) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3211601))) (node (node (node (lf 1597587) (lf 10470088732) (lf 1597587) (lf 1597587)) (node (lf 56628540203047) (lf 7896161321232462676012) (lf 56628540203047) (lf 56628540203047)) (node (lf 129207314800843) (lf 855785093397463048) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657386792662171696) (lf 1071984268622544976) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1302673) (lf 1106022) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 1116992771199909942) (lf 11745452199) (lf 11745452199)) (node (lf 102762974726248130400632900) (lf 1071957875780075532) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 893021)) (node (node (lf 117108525670533) (lf 8855301932278463594524) (lf 117108525670533) (lf 117108525670533)) (node (lf 2039993) (lf 9150611991234194735176) (lf 2039993) (lf 2039993)) (node (lf 6241820701) (lf 1044957170078826528) (lf 6241820701) (lf 6241820701)) (lf 3227943)) (node (node (lf 121506840682651) (lf 15301640232) (lf 121506840682651) (lf 121506840682651)) (node (lf 1613893) (lf 8634103167064992415834) (lf 1613893) (lf 1613893)) (node (lf 136905372803301) (lf 891817192172601406) (lf 136905372803301) (lf 136905372803301)) (lf 3318163))) (node (node (node (lf 13221601413) (lf 116553870016523) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 1026915279886385196) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 7674728314962298044424) (lf 7449731143) (lf 7449731143)) (lf 141303419117745)) (node (node (lf 3288473613) (lf 1117009264881107028) (lf 3288473613) (lf 3288473613)) (node (lf 91880723694654925561987088) (lf 128655746220096) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 103367511432038939215151126) (lf 1071984264596013076) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 141303889133760)) (node (node (lf 118208171532435) (lf 7896161312436369653788) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228309023) (lf 14362132566) (lf 4228309023) (lf 4228309023)) (node (lf 122610245099679) (lf 101166210547750) (lf 122610245099679) (lf 122610245099679)) (lf 3506477)) (node (node (lf 6375612447) (lf 1080983764853276712) (lf 6375612447) (lf 6375612447)) (node (lf 1630279) (lf 1071947978631921702) (lf 1630279) (lf 1630279)) (node (lf 131407546245291) (lf 1071965575314260038) (lf 131407546245291) (lf 131407546245291)) (lf 3359083))) (node (node (node (lf 79791760605864921497911300) (lf 900819990092513334) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926672416811) (lf 7896107283534492270646) (lf 59926672416811) (lf 59926672416811)) (node (lf 7583965257) (lf 8781650052977196253192) (lf 7583965257) (lf 7583965257)) (lf 2023651)) (node (node (lf 14027071633) (lf 963856087935942684) (lf 14027071633) (lf 14027071633)) (node (lf 3691405331) (lf 9150566950839874437184) (lf 3691405331) (lf 3691405331)) (node (lf 48934106603593) (lf 936831191771381782) (lf 48934106603593) (lf 48934106603593)) (lf 3244301)) (node (node (lf 101165137297544) (lf 819749693805658152) (lf 101165137297544) (lf 101165137297544)) (node (lf 11806208975238779502624) (lf 131957099724906) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1585318752055590944) (lf 1044931881982099498) (lf 1585318752055590944) (lf 1585318752055590944)) (lf 3522881)) (node (node (lf 14966841503) (lf 7896026213243641315372) (lf 14966841503) (lf 14966841503)) (node (lf 963883583311200390) (lf 1044916486537379848) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7315693613) (lf 1044943977952362558) (lf 7315693613) (lf 7315693613)) (lf 3375481)))) (node (node (node (node (lf 1106053) (lf 3473791) (lf 1106053) (lf 1106053)) (node (lf 15235113123) (lf 900814490319781932) (lf 15235113123) (lf 15235113123)) (node (lf 128106595131529) (lf 8191102041038283653128) (lf 128106595131529) (lf 128106595131529)) (node (lf 110620845065368920025317422) (lf 1044949476047454278) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 702640716170477700) (lf 963880280480464968) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4228259887) (lf 8855401025763917086774) (lf 4228259887) (lf 4228259887)) (node (lf 14698586323) (lf 7231871351402665394188) (lf 14698586323) (lf 14698586323)) (lf 136356019486902)) (node (node (lf 1220755) (lf 8043600157037493141532) (lf 1220755) (lf 1220755)) (node (lf 1107989974287311014) (lf 8855392028460266979400) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 120410684874907) (lf 855771896036704288) (lf 120410684874907) (lf 120410684874907)) (lf 3293467)) (node (node (lf 15944730714125) (lf 981890277923356712) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033746499) (lf 8412697199984778100822) (lf 5033746499) (lf 5033746499)) (node (lf 15638241507) (lf 7674737344151785357360) (lf 15638241507) (lf 15638241507)) (lf 3391829))) (node (node (node (lf 872488965) (lf 1026906483658555403) (lf 872488965) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 8634031084182186917932) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1053962173398212746) (lf 936849886690279432) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 141303419363561)) (node (node (lf 1433739) (lf 15704612970) (lf 1433739) (lf 1433739)) (node (lf 16040452263) (lf 109964048269376) (lf 16040452263) (lf 16040452263)) (node (lf 121510330671253) (lf 127552744783884) (lf 121510330671253) (lf 121510330671253)) (lf 2105581)) (node (node (lf 30238650327059) (lf 7896107269240841109532) (lf 30238650327059) (lf 30238650327059)) (node (lf 1556634) (lf 8855491107652069310536) (lf 1556634) (lf 1556634)) (node (lf 121510666338460) (lf 828759099599880230) (lf 121510666338460) (lf 121510666338460)) (lf 3408169)) (node (node (lf 88521223348365) (lf 16643981352) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907571876035) (lf 9150639022727563657306) (lf 125907571876035) (lf 125907571876035)) (node (lf 136355549880548) (lf 999903583229689918) (lf 136355549880548) (lf 136355549880548)) (lf 3490145))) (node (node (node (lf 1105927) (lf 136347495235591) (lf 1105927) (lf 1105927)) (node (lf 11745468587) (lf 1053936877919060012) (lf 11745468587) (lf 11745468587)) (node (lf 14966989007) (lf 7453376393276635529224) (lf 14966989007) (lf 14966989007)) (lf 9445818464107209818288)) (node (node (lf 5435957257) (lf 117656804704342) (lf 5435957257) (lf 5435957257)) (node (lf 106114751783085) (lf 8043735284817523802176) (lf 106114751783085) (lf 106114751783085)) (node (lf 118211661586583) (lf 1044926383081701398) (lf 118211661586583) (lf 118211661586583)) (lf 3318163)) (node (node (lf 10134659209) (lf 8412697168098940895260) (lf 10134659209) (lf 10134659209)) (node (lf 12953575583) (lf 125358956118106) (lf 12953575583) (lf 12953575583)) (node (lf 122610177917086) (lf 7674701309857208188966) (lf 122610177917086) (lf 122610177917086)) (lf 3244337)) (node (node (lf 4228112407) (lf 1080989262411497512) (lf 4228112407) (lf 4228112407)) (node (lf 98531217785703672605851654) (lf 12348989528) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 129207851638955) (lf 999913478834339920) (lf 129207851638955) (lf 129207851638955)) (lf 3342701))) (node (node (node (lf 1138699) (lf 981884780365135879) (lf 1138699) (lf 1138699)) (node (lf 11068316686594672508940) (lf 116560447045686) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 132505178595529) (lf 6124985642184786214924) (lf 132505178595529) (lf 132505178595529)) (lf 991349)) (node (node (lf 1543675923) (lf 6715389547731715719196) (lf 1543675923) (lf 1543675923)) (node (lf 34638307680295) (lf 1080969471202213952) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526426882121) (lf 882806692369694746) (lf 66526426882121) (lf 66526426882121)) (lf 3244303)) (node (node (lf 10404098780955983101962) (lf 954857684640038952) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115691389089) (lf 963886875335639124) (lf 106115691389089) (lf 106115691389089)) (node (lf 6913040483) (lf 1044949474168406058) (lf 6913040483) (lf 6913040483)) (lf 3162439)) (node (node (lf 4362346525) (lf 8855256905078282829868) (lf 4362346525) (lf 4362346525)) (node (lf 40136939708425) (lf 7305586267904576503816) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726061) (lf 1044949475510583358) (lf 15906726061) (lf 15906726061)) (lf 3473785))))) (node (node (node (node (node (lf 155653) (lf 3375485) (lf 155653) (lf 155653)) (node (lf 10805813393) (lf 7896071249239915102252) (lf 10805813393) (lf 10805813393)) (node (lf 44535120437257) (lf 693629115311538184) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856929895) (lf 891820484265033796) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1155211) (lf 900825487650652224) (lf 1155211) (lf 1155211)) (node (lf 11068532865974057410572) (lf 128655075131446) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 131955422773392) (lf 7231790286609372577804) (lf 131955422773392) (lf 131955422773392)) (lf 8121147495)) (node (node (lf 10403094675) (lf 7895981168451274506268) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578662) (lf 117661166649416) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1794139) (lf 828759099197227040) (lf 1794139) (lf 1794139)) (lf 3195157)) (node (node (lf 10537361555) (lf 1116987273641295912) (lf 10537361555) (lf 10537361555)) (node (lf 141300197695665) (lf 981901273845153876) (lf 141300197695665) (lf 141300197695665)) (node (lf 15772459235) (lf 936849889374634032) (lf 15772459235) (lf 15772459235)) (lf 3342663))) (node (node (node (lf 1204359) (lf 109960223064075) (lf 1204359) (lf 1204359)) (node (lf 1876141) (lf 117659287601196) (lf 1876141) (lf 1876141)) (node (lf 1044949476249747592) (lf 7305676339897124077576) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1080995317913600174) (lf 8191291228506517274698) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 385035) (lf 14362402902) (lf 385035) (lf 385035)) (node (lf 4228243495) (lf 8855419040162426601526) (lf 4228243495) (lf 4228243495)) (node (lf 14430134419) (lf 7674638245168773726220) (lf 14430134419) (lf 14430134419)) (lf 206716307144792)) (node (node (lf 10537312389) (lf 105563585773596) (lf 10537312389) (lf 10537312389)) (node (lf 1515703) (lf 8855401035659521736776) (lf 1515703) (lf 1515703)) (node (lf 999919527894007962) (lf 8191237162221244547104) (lf 999919527894007962) (lf 999919527894007962)) (lf 3490077)) (node (node (lf 33537050976269) (lf 954873077803057192) (lf 33537050976269) (lf 33537050976269)) (node (lf 15235326147) (lf 8634103164865969160278) (lf 15235326147) (lf 15235326147)) (node (lf 15906676933) (lf 1044949474571059248) (lf 15906676933) (lf 15906676933)) (lf 3490135))) (node (node (node (lf 4630683653) (lf 100059182333963) (lf 4630683653) (lf 4630683653)) (node (lf 100067236438150) (lf 963864885103083564) (lf 100067236438150) (lf 100067236438150)) (node (lf 5436465223) (lf 7305766411889671651336) (lf 5436465223) (lf 5436465223)) (lf 132507191877809)) (node (node (lf 1433759) (lf 16643981323) (lf 1433759) (lf 1433759)) (node (lf 35737416605737) (lf 8855337980866691924032) (lf 35737416605737) (lf 35737416605737)) (node (lf 120960574849172) (lf 1044926382947483668) (lf 120960574849172) (lf 120960574849172)) (lf 210014640652382)) (node (node (lf 84023517546408279781031942) (lf 117658213859356) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4094009373) (lf 125358553464916) (lf 4094009373) (lf 4094009373)) (node (lf 778327) (lf 1044931881713664038) (lf 778327) (lf 778327)) (lf 3195179)) (node (node (lf 990879889489084556) (lf 1053958868151468072) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125908377182341) (lf 9150666049822886068324) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925227) (lf 107764488273988) (lf 1925227) (lf 1925227)) (lf 3457381))) (node (node (node (lf 1122439) (lf 11543085063) (lf 1122439) (lf 1122439)) (node (lf 11745452195) (lf 105565330604086) (lf 11745452195) (lf 11745452195)) (node (lf 14966972615) (lf 909801897425715208) (lf 14966972615) (lf 14966972615)) (lf 974947)) (node (node (lf 10805715085) (lf 1053962168632688730) (lf 10805715085) (lf 10805715085)) (node (lf 132503030833297) (lf 8412679173491640680512) (lf 132503030833297) (lf 132503030833297)) (node (lf 1108007568553951430) (lf 891813891356016662) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3211529)) (node (node (lf 10805747849) (lf 1026906483793362972) (lf 10805747849) (lf 10805747849)) (node (lf 1581121) (lf 15301656676) (lf 1581121) (lf 1581121)) (node (lf 6376071249) (lf 1044943976341749798) (lf 6376071249) (lf 6376071249)) (lf 3309887)) (node (node (lf 12819112095) (lf 1080992560946429992) (lf 12819112095) (lf 12819112095)) (node (lf 118210990497987) (lf 7305541231908302716936) (lf 118210990497987) (lf 118210990497987)) (node (lf 1071985919098699946) (lf 130854232637528) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3408241)))) (node (node (node (node (lf 155659) (lf 3473789) (lf 155659) (lf 155659)) (node (lf 864779649745649808) (lf 8633941012189639344172) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 128106595147973) (lf 6272640657369000624136) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584211047) (lf 1044949475913236548) (lf 7584211047) (lf 7584211047))) (node (node (lf 1155085) (lf 12886040640) (lf 1155085) (lf 1155085)) (node (lf 130303739125901) (lf 8412670160794827784246) (lf 130303739125901) (lf 130303739125901)) (node (lf 5839167571) (lf 666609716570521612) (lf 5839167571) (lf 5839167571)) (lf 974935)) (node (node (lf 14161240211) (lf 8633850931400998748188) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091735) (lf 128656283091016) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765570287955624935450) (lf 891813892027105312) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3227927)) (node (node (lf 120407194820755) (lf 100062403674152) (lf 120407194820755) (lf 120407194820755)) (node (lf 1153027620231119024) (lf 8634103163766457532500) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15772442787) (lf 1071957878195994672) (lf 15772442787) (lf 15772442787)) (lf 3293515))) (node (node (node (lf 1335435) (lf 774704907143184412) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 128654404042796) (lf 1368103) (lf 1368103)) (node (lf 12175328513094792527882) (lf 7674638242969750470664) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1974385) (lf 1071984268219891786) (lf 1974385) (lf 1974385))) (node (node (lf 81605370723245044590002182) (lf 15301640199) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 8855464076158700388406) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 101164465717260) (lf 1744981) (lf 1744981)) (lf 140754200477880)) (node (node (lf 14295408773) (lf 8412580074508629049372) (lf 14295408773) (lf 14295408773)) (node (lf 16711622839) (lf 1026930673049174088) (lf 16711622839) (lf 16711622839)) (node (lf 6241869853) (lf 999887084515426336) (lf 6241869853) (lf 6241869853)) (lf 3244321)) (node (node (lf 85837127663780156267462668) (lf 1117002666804314152) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14161633475) (lf 8855491115348650704982) (lf 14161633475) (lf 14161633475)) (node (lf 13208400242012121219110) (lf 1044957171152568368) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3473755))) (node (node (node (lf 13221568645) (lf 1105960) (lf 13221568645) (lf 13221568645)) (node (lf 162730472685576) (lf 8634058105779951190060) (lf 162730472685576) (lf 162730472685576)) (node (lf 6375989323) (lf 1044939576281907208) (lf 6375989323) (lf 6375989323)) (lf 141303419314385)) (node (node (lf 1187857) (lf 1026937269984591883) (lf 1187857) (lf 1187857)) (node (lf 35737416572945) (lf 119859653066816) (lf 35737416572945) (lf 35737416572945)) (node (lf 48934106488855) (lf 936830092259754004) (lf 48934106488855) (lf 48934106488855)) (lf 17249018097)) (node (node (lf 12282224791) (lf 128653330300956) (lf 12282224791) (lf 12282224791)) (node (lf 4362592303) (lf 136353669906516) (lf 4362592303) (lf 4362592303)) (node (lf 6376087639) (lf 891813892429758502) (lf 6376087639) (lf 6376087639)) (lf 3391789)) (node (node (lf 2214846491) (lf 1117010363385823272) (lf 2214846491) (lf 2214846491)) (node (lf 8412670170696942895236) (lf 9150666053121420951658) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13355938164705535279146) (lf 108863999901766) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3408231))) (node (node (node (lf 1122313) (lf 1026915279751708683) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 9150449851752004452406) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 999873890375893000) (lf 1712209) (lf 1712209)) (lf 811059)) (node (node (lf 11879456905) (lf 1080989262411497479) (lf 11879456905) (lf 11879456905)) (node (lf 1080961229026328720) (lf 981890278728876096) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1108007568553853078) (lf 127555698081814) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3326217)) (node (node (lf 828750302433935496) (lf 1080949679992913948) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 35738221944865) (lf 15704342630) (lf 35738221944865) (lf 35738221944865)) (node (lf 5973352481) (lf 127554489614374) (lf 5973352481) (lf 5973352481)) (lf 3440961)) (node (node (lf 14966579355) (lf 7379517379178834346028) (lf 14966579355) (lf 14966579355)) (node (lf 927851487757353094) (lf 7305577260705321746440) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7315742765) (lf 7674728344649111994430) (lf 7315742765) (lf 7315742765)) (lf 3359091)))) (node (node (node (node (lf 548883) (lf 3383707) (lf 548883) (lf 548883)) (node (lf 1859747) (lf 7822320301741961707564) (lf 1859747) (lf 1859747)) (node (lf 128106595147913) (lf 7453232278088559411208) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449960495) (lf 8191264204709729747014) (lf 7449960495) (lf 7449960495))) (node (node (lf 95118293082253) (lf 1053947873035026443) (lf 95118293082253) (lf 95118293082253)) (node (lf 1433647) (lf 8043744286519220420662) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 7453178237092054122508) (lf 6107619411) (lf 6107619411)) (lf 16712130775)) (node (node (lf 10182981046450943836164) (lf 7379517370382741323804) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135802505322663) (lf 8043735289215570313288) (lf 135802505322663) (lf 135802505322663)) (node (lf 121510733373595) (lf 127555698163744) (lf 121510733373595) (lf 121510733373595)) (lf 3195163)) (node (node (lf 1286173) (lf 12885426216) (lf 1286173) (lf 1286173)) (node (lf 1597507) (lf 1080980466318491732) (lf 1597507) (lf 1597507)) (node (lf 1603345246266892386) (lf 7305793455477668479024) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3244369))) (node (node (node (lf 1597603) (lf 10469212171) (lf 1597603) (lf 1597603)) (node (lf 88858040197222780681601030) (lf 8043735273822407524396) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129207314768067) (lf 882806691161735176) (lf 129207314768067) (lf 129207314768067)) (node (lf 1657386792661942320) (lf 127558247759960) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1433745) (lf 835595) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 8855491097756464660534) (lf 12819226795) (lf 12819226795)) (node (lf 102762974726248130400632852) (lf 8191210129628363997196) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 892989)) (node (node (lf 14295474325) (lf 9150449837458353291292) (lf 14295474325) (lf 14295474325)) (node (lf 16711688377) (lf 1053952271081848904) (lf 16711688377) (lf 16711688377)) (node (lf 14832853205) (lf 1071984265401319456) (lf 14832853205) (lf 14832853205)) (lf 3260711)) (node (node (lf 86322065875085) (lf 835624) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042054213) (lf 9150612001129799385178) (lf 55531042054213) (lf 55531042054213)) (node (lf 132506789388489) (lf 909831590682116158) (lf 132506789388489) (lf 132506789388489)) (lf 3375457))) (node (node (node (lf 1220741) (lf 117656804573224) (lf 1220741) (lf 1220741)) (node (lf 10994466657705893576714) (lf 8634103141776224976940) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449862223) (lf 882780299661443080) (lf 7449862223) (lf 7449862223)) (lf 9445818464107210014928)) (node (node (lf 5435957261) (lf 1117009265149542484) (lf 5435957261) (lf 5435957261)) (node (lf 91882494582086001678942224) (lf 131954281152576) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 103367511405016791359471638) (lf 828750302432985110) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3187075)) (node (node (lf 118209782145171) (lf 8412670146501176623132) (lf 118209782145171) (lf 118209782145171)) (node (lf 11732417495893667069982) (lf 128657222615126) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122610177982670) (lf 999900283486847014) (lf 122610177982670) (lf 122610177982670)) (lf 3522861)) (node (node (lf 2080595991) (lf 1117012562409111592) (lf 2080595991) (lf 2080595991)) (node (lf 47833655337027) (lf 101166881873968) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407411962059) (lf 999910180299456586) (lf 131407411962059) (lf 131407411962059)) (lf 3391851))) (node (node (node (lf 9740205152083120300038) (lf 12214919222) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 33538124898317) (lf 900819987877920822) (lf 33538124898317) (lf 33538124898317)) (node (lf 5436416017) (lf 5534689831825006821388) (lf 5436416017) (lf 5436416017)) (lf 2023635)) (node (node (lf 14027202705) (lf 981870486713860124) (lf 14027202705) (lf 14027202705)) (node (lf 1515669) (lf 8855464081656258527296) (lf 1515669) (lf 1515669)) (node (lf 66526426882133) (lf 127553415872534) (lf 66526426882133) (lf 66526426882133)) (lf 3293453)) (node (node (lf 101165808402568) (lf 864785690750451752) (lf 101165808402568) (lf 101165808402568)) (node (lf 1441187619047604256) (lf 136355146301546) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1585318751787155488) (lf 101166478983210) (lf 1585318751787155488) (lf 1585318751787155488)) (lf 3547567)) (node (node (lf 1318945) (lf 8043600165833586163756) (lf 1318945) (lf 1318945)) (node (lf 1646665) (lf 6124994647185017716744) (lf 1646665) (lf 1646665)) (node (lf 13429734148749317144620) (lf 1044946176975650878) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3408249)))) (node (node (node (node (lf 1138821) (lf 3506559) (lf 1138821) (lf 1138821)) (node (lf 1417379) (lf 8633977040986658373676) (lf 1417379) (lf 1417379)) (node (lf 128107132035209) (lf 1044926382142177288) (lf 128107132035209) (lf 128107132035209)) (node (lf 132507192090831) (lf 999907975236354118) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 774698310208405636) (lf 109960223309896) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449485359) (lf 9150548930943806783542) (lf 7449485359) (lf 7449485359)) (node (lf 14295916739) (lf 8191102043237306908684) (lf 14295916739) (lf 14295916739)) (lf 2039929)) (node (node (lf 14295408787) (lf 819740900933943324) (lf 14295408787) (lf 14295408787)) (node (lf 1107989974287310998) (lf 9150539933640156676168) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 999920078253867210) (lf 8191210140623480274976) (lf 999920078253867210) (lf 999920078253867210)) (lf 3326235)) (node (node (lf 18143888187405) (lf 1026926274868150312) (lf 18143888187405) (lf 18143888187405)) (node (lf 6644359235) (lf 981902373356781654) (lf 6644359235) (lf 6644359235)) (node (lf 15369789637) (lf 891809489148756016) (lf 15369789637) (lf 15369789637)) (lf 3424597))) (node (node (node (lf 1409359877) (lf 1053928081825431563) (lf 1409359877) (lf 1409359877)) (node (lf 100617059360931) (lf 8855392013067104190508) (lf 100617059360931) (lf 100617059360931)) (node (lf 1053962173196812426) (lf 101164197281800) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 132507192074449)) (node (node (lf 1695883) (lf 16107044871) (lf 1695883) (lf 1695883)) (node (lf 16040583343) (lf 7822320312737077985344) (lf 16040583343) (lf 16040583343)) (node (lf 120960574963908) (lf 1071984264059142156) (lf 120960574963908) (lf 120960574963908)) (lf 2105565)) (node (node (lf 47832447049751) (lf 900805694226759708) (lf 47832447049751) (lf 47832447049751)) (node (lf 12752076954) (lf 9150639012831959007304) (lf 12752076954) (lf 12752076954)) (node (lf 1826911) (lf 7305703377987562766374) (lf 1826911) (lf 1826911)) (lf 3424553)) (node (node (lf 121506840682645) (lf 963886874261880872) (lf 121506840682645) (lf 121506840682645)) (node (lf 125908377182403) (lf 1053967664244637796) (lf 125908377182403) (lf 125908377182403)) (node (lf 131957033566408) (lf 127556101013566) (lf 131957033566408) (lf 131957033566408)) (lf 3514795))) (node (node (node (lf 73735) (lf 136348502523944) (lf 73735) (lf 73735)) (node (lf 129204361732267) (lf 1080958476085936172) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040730831) (lf 7674737322161552801800) (lf 16040730831) (lf 16040730831)) (lf 9445818464106941382832)) (node (node (lf 3288604689) (lf 1117010364392734806) (lf 3288604689) (lf 3288604689)) (node (lf 132503030849709) (lf 8412670166292385923136) (lf 132503030849709) (lf 132503030849709)) (node (lf 135804653068487) (lf 828759098526138390) (lf 135804653068487) (lf 135804653068487)) (lf 3350935)) (node (node (lf 12416376981) (lf 981870487519576092) (lf 12416376981) (lf 12416376981)) (node (lf 106115691372703) (lf 14630568026) (lf 106115691372703) (lf 106115691372703)) (node (lf 122609909481630) (lf 855775194571587622) (lf 122609909481630) (lf 122609909481630)) (lf 3309873)) (node (node (lf 6375596055) (lf 1117018059967332392) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821732469624815622) (lf 130854232694894) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1071986469458690250) (lf 127557308973136) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3285391))) (node (node (node (lf 106507) (lf 981884783385329718) (lf 106507) (lf 106507)) (node (lf 11068532865974057410602) (lf 117659958689846) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 132505178546321) (lf 6272559594774731063308) (lf 132505178546321) (lf 132505178546321)) (lf 958565)) (node (node (lf 1812111379) (lf 7084324429206577840156) (lf 1812111379) (lf 1812111379)) (node (lf 30239992635415) (lf 8855491103254022799424) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973385289) (lf 999900282681540634) (lf 5973385289) (lf 5973385289)) (lf 3260687)) (node (node (lf 85232590831888008332066826) (lf 963864884028997672) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 141300197744825) (lf 8634040113371674230868) (lf 141300197744825) (lf 141300197744825)) (node (lf 7181475939) (lf 855785096081817648) (lf 7181475939) (lf 7181475939)) (lf 3211591)) (node (node (lf 10625612834976808796176) (lf 9150404810258172526636) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 48933703852103) (lf 675614716802023432) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175177957) (lf 999903577189843006) (lf 16175177957) (lf 16175177957)) (lf 3506553))))) (node (node (node (node (node (lf 286725) (lf 3391869) (lf 286725) (lf 286725)) (node (lf 12953329821) (lf 8043645201829859950636) (lf 12953329821) (lf 12953329821)) (node (lf 48933166948361) (lf 828750301493461000) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584211051) (lf 1044943978355015748) (lf 7584211051) (lf 7584211051))) (node (node (lf 1269899) (lf 12885426183) (lf 1269899) (lf 1269899)) (node (lf 11879686315) (lf 131953610063926) (lf 11879686315) (lf 11879686315)) (node (lf 1080978823360086160) (lf 7305577262904345001996) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 8121147479)) (node (node (lf 14161191059) (lf 8043555121041219354652) (lf 14161191059) (lf 14161191059)) (node (lf 11437512780695877238806) (lf 119860189937736) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909840411) (lf 1044931881311010848) (lf 52232909840411) (lf 52232909840411)) (lf 3227925)) (node (node (lf 120407060603027) (lf 12214255656) (lf 120407060603027) (lf 120407060603027)) (node (lf 141300197695649) (lf 8634058127770183745620) (lf 141300197695649) (lf 141300197695649)) (node (lf 15369789635) (lf 101166881636400) (lf 15369789635) (lf 15369789635)) (lf 3162443))) (node (node (node (lf 1335431) (lf 85770966990876) (lf 1335431) (lf 1335431)) (node (lf 15369347205) (lf 119858310889516) (lf 15369347205) (lf 15369347205)) (node (lf 1044949476249731208) (lf 765686709349597192) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1080995317913600174) (lf 1044949476315889738) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 385055) (lf 14362001419) (lf 385055) (lf 385055)) (node (lf 7449468967) (lf 9150566945342316298294) (lf 7449468967) (lf 7449468967)) (node (lf 14698569923) (lf 8191147079233580695564) (lf 14698569923) (lf 14698569923)) (lf 141303956300009)) (node (node (lf 1286293) (lf 7822284264148849655836) (lf 1286293) (lf 1286293)) (node (lf 16711622839) (lf 9150548940839411433544) (lf 16711622839) (lf 16711622839)) (node (lf 1810525) (lf 1044942876427452448) (lf 1810525) (lf 1810525)) (lf 3522845)) (node (node (lf 85835946946058649289785356) (lf 963880277192015912) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 13624729795) (lf 8855464093750886432854) (lf 13624729795) (lf 13624729795)) (node (lf 1062977070778040516) (lf 999895880608448560) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3359067))) (node (node (node (lf 9463472261) (lf 105557411561479) (lf 9463472261) (lf 9463472261)) (node (lf 819750800901554310) (lf 9150548925446248644652) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6376005711) (lf 7674701293364533772296) (lf 6376005711) (lf 6376005711)) (lf 132507057856721)) (node (node (lf 1695903) (lf 963886877550231636) (lf 1695903) (lf 1695903)) (node (lf 62125695672361) (lf 9150485886046581620800) (lf 62125695672361) (lf 62125695672361)) (node (lf 1761367) (lf 1044931880505704468) (lf 1761367) (lf 1761367)) (lf 210014640652350)) (node (node (lf 10671546515) (lf 119857237147676) (lf 10671546515) (lf 10671546515)) (node (lf 1564735) (lf 14227914836) (lf 1564735) (lf 1564735)) (node (lf 6376054815) (lf 8781442903887011250214) (lf 6376054815) (lf 6376054815)) (lf 3244331)) (node (node (lf 990878240020267148) (lf 1117009263874179112) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1026937276696404162) (lf 1080992560946430054) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 61030076604459) (lf 999906881764573252) (lf 61030076604459) (lf 61030076604459)) (lf 3506533))) (node (node (node (lf 1237127) (lf 11543085067) (lf 1237127) (lf 1237127)) (node (lf 15772016811) (lf 8043645207327418089526) (lf 15772016811) (lf 15772016811)) (node (lf 16040714439) (lf 1044946173351772168) (lf 16040714439) (lf 16040714439)) (lf 974931)) (node (node (lf 11879456909) (lf 1053962166686400523) (lf 11879456909) (lf 11879456909)) (node (lf 132504104607889) (lf 8634040102376557953088) (lf 132504104607889) (lf 132504104607889)) (node (lf 999917328870719638) (lf 936849887629803542) (lf 999917328870719638) (lf 999917328870719638)) (lf 3227913)) (node (node (lf 12416458901) (lf 8634103132980131954716) (lf 12416458901) (lf 12416458901)) (node (lf 35738356260913) (lf 128658162139236) (lf 35738356260913) (lf 35738356260913)) (node (lf 6376071201) (lf 1044946175365038118) (lf 6376071201) (lf 6376071201)) (lf 3350935)) (node (node (lf 14966595743) (lf 1117021358502264872) (lf 14966595743) (lf 14966595743)) (node (lf 118211393167559) (lf 630578720528236552) (lf 118211393167559) (lf 118211393167559)) (node (lf 1941613) (lf 127558248497246) (lf 1941613) (lf 1941613)) (lf 3441009)))) (node (node (node (node (lf 286731) (lf 3506557) (lf 286731) (lf 286731)) (node (lf 2886000675) (lf 8855301941074556616748) (lf 2886000675) (lf 2886000675)) (node (lf 110514274869385) (lf 828753600028393480) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584211023) (lf 999906875724726340) (lf 7584211023) (lf 7584211023))) (node (node (lf 80999653353768227677749252) (lf 981890280943468608) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879686285) (lf 954863183406465078) (lf 11879686285) (lf 11879686285)) (node (lf 6107603027) (lf 8191020978444014092300) (lf 6107603027) (lf 6107603027)) (lf 974903)) (node (node (lf 945840594210685075) (lf 8855211860285916020764) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 135802505339063) (lf 131954818023496) (lf 135802505339063) (lf 135802505339063)) (node (lf 12765561280206010400794) (lf 936849888300892192) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3277079)) (node (node (lf 14698143899) (lf 1053942375476805672) (lf 14698143899) (lf 14698143899)) (node (lf 1153027620231119008) (lf 8855464092651374805076) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1053967672365564066) (lf 855780692129726512) (lf 1053967672365564066) (lf 1053967672365564066)) (lf 3342667))) (node (node (node (lf 1597579) (lf 819740897712504843) (lf 1597579) (lf 1597579)) (node (lf 56628003282983) (lf 131952938975276) (lf 56628003282983) (lf 56628003282983)) (node (lf 99740291233317385788735498) (lf 792708307113869320) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856716849) (lf 999913472794493008) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1187979) (lf 15301640203) (lf 1187979) (lf 1187979)) (node (lf 12819243183) (lf 9150611981338590085174) (lf 12819243183) (lf 12819243183)) (node (lf 48933972369477) (lf 999900281742016524) (lf 48933972369477) (lf 48933972369477)) (lf 136905708339384)) (node (node (lf 1745045) (lf 864776897207730204) (lf 1745045) (lf 1745045)) (node (lf 1581241) (lf 8634103157169387765832) (lf 1581241) (lf 1581241)) (node (lf 761941) (lf 127554086961184) (lf 761941) (lf 761941)) (lf 3277089)) (node (node (lf 88521223397525) (lf 14227767336) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235375299) (lf 9150666042126304673878) (lf 15235375299) (lf 15235375299)) (node (lf 13208400238163494748198) (lf 1071984266475061296) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3490139))) (node (node (node (lf 10000375941) (lf 327691) (lf 10000375941) (lf 10000375941)) (node (lf 1333091880732508168) (lf 8855419034664868462636) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 7449731147) (lf 7305793433487435923464) (lf 7449731147) (lf 7449731147)) (lf 141303419314353)) (node (node (lf 1140957193) (lf 116557293076564) (lf 1140957193) (lf 1140957193)) (node (lf 62126769446953) (lf 125357211287616) (lf 62126769446953) (lf 62126769446953)) (node (lf 52232641372183) (lf 8191291198819703324692) (lf 52232641372183) (lf 52232641372183)) (lf 17249018049)) (node (node (lf 14429708439) (lf 131951865233436) (lf 14429708439) (lf 14429708439)) (node (lf 4362592287) (lf 119861129461846) (lf 4362592287) (lf 4362592287)) (node (lf 6376087583) (lf 909828290939273254) (lf 6376087583) (lf 6376087583)) (lf 3440941)) (node (node (lf 2214846487) (lf 1026940568519524392) (lf 2214846487) (lf 2214846487)) (node (lf 1026937276495052932) (lf 666609718516678668) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13355929156955920744490) (lf 999907981276201030) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3424615))) (node (node (node (lf 9740061023700435124228) (lf 1080958476085461003) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 33538393350187) (lf 109963377180726) (lf 33538393350187) (lf 33538393350187)) (node (lf 5436465225) (lf 127552476348424) (lf 5436465225) (lf 5436465225)) (lf 679987)) (node (node (lf 14026940553) (lf 10469310492) (lf 14026940553) (lf 14026940553)) (node (lf 1080969475564880016) (lf 8634058116775067467840) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 9076798001593970114710) (lf 1071957876451164182) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3178765)) (node (node (lf 87970997764232) (lf 8855491083462813499420) (lf 87970997764232) (lf 87970997764232)) (node (lf 1441187619047702576) (lf 16107044966) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1585318752055656528) (lf 1044957170481479718) (lf 1585318752055656528) (lf 1585318752055656528)) (lf 3473729)) (node (node (lf 12819095703) (lf 100067101294636) (lf 12819095703) (lf 12819095703)) (node (lf 963880284776317062) (lf 7674512142180183867400) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7584194661) (lf 1044942878440718398) (lf 7584194661) (lf 7584194661)) (lf 3391859)))) (node (node (node (node (lf 548899) (lf 3408255) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 7896107278036934131756) (lf 11476983971) (lf 11476983971)) (node (lf 128107132035269) (lf 7674593206973476683784) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449927759) (lf 1044946177512521798) (lf 7449927759) (lf 7449927759))) (node (node (lf 95118293049477) (lf 13422878792) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719403) (lf 8412679167994082541622) (lf 3288719403) (lf 3288719403)) (node (lf 5839151123) (lf 828750301761896460) (lf 5839151123) (lf 5839151123)) (lf 16712130743)) (node (node (lf 1243039678052057092) (lf 100066027552796) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 135802505322647) (lf 8412670170690432434248) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245066907) (lf 1071957877122252832) (lf 122610245066907) (lf 122610245066907)) (lf 3244315)) (node (node (lf 18143888236565) (lf 954868679756480552) (lf 18143888236565) (lf 18143888236565)) (node (lf 4765294659) (lf 8855491114249139077204) (lf 4765294659) (lf 4765294659)) (node (lf 1603345245797105732) (lf 7674728336952530599984) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3342673))) (node (node (node (lf 7158066364012550996100) (lf 10470121500) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 8412670155297269645356) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 981897982089117834) (lf 891813890416492552) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1657386792527724592) (lf 130857453863000) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 1695889) (lf 15704342535) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 9150639002936354357302) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726248130400518164) (lf 882782498684698636) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 761917)) (node (node (lf 14295408773) (lf 109961632350236) (lf 14295408773) (lf 14295408773)) (node (lf 12819194011) (lf 1080973869248725064) (lf 12819194011) (lf 12819194011)) (node (lf 14832853149) (lf 6494019617145101828134) (lf 14832853149) (lf 14832853149)) (lf 3309863)) (node (node (lf 121506572230805) (lf 15704342568) (lf 121506572230805) (lf 121506572230805)) (node (lf 11953940559313576148996) (lf 1117012562409209946) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136904835899593) (lf 936853188446388286) (lf 136904835899593) (lf 136904835899593)) (lf 3408225))) (node (node (node (lf 13221666949) (lf 119852807553035) (lf 13221666949) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 8855464070661142249516) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448523) (lf 1044942874816839688) (lf 14027448523) (lf 14027448523)) (lf 9445818464107210014896)) (node (node (lf 2214731785) (lf 981902375571374166) (lf 2214731785) (lf 2214731785)) (node (lf 91882494649641645491191824) (lf 136352327729216) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 122609976631495) (lf 6494001593950499291158) (lf 122609976631495) (lf 122609976631495)) (lf 3195139)) (node (node (lf 7896026205551422750854) (lf 8855392004271011168284) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953575607) (lf 131955757547606) (lf 12953575607) (lf 12953575607)) (node (lf 1004422578034032798) (lf 127555698212902) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3178801)) (node (node (lf 4228112411) (lf 125351171489832) (lf 4228112411) (lf 4228112411)) (node (lf 56630687899719) (lf 1071953476190060592) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407411962027) (lf 127556906319946) (lf 131407411962027) (lf 131407411962027)) (lf 3441003))) (node (node (node (lf 13490069641) (lf 954863185621057590) (lf 13490069641) (lf 13490069641)) (node (lf 33538393350157) (lf 8633977046484216512566) (lf 33538393350157) (lf 33538393350157)) (node (lf 7583965201) (lf 5682263784414951669772) (lf 7583965201) (lf 7583965201)) (lf 1859795)) (node (node (lf 7674638256168252833928) (lf 85768752398364) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1507476) (lf 9150611986836148224064) (lf 1507476) (lf 1507476)) (node (lf 5973401673) (lf 828753601236353050) (lf 5973401673) (lf 5973401673)) (lf 3162383)) (node (node (lf 101165808386184) (lf 900814488306286632) (lf 101165808386184) (lf 101165808386184)) (node (lf 1441187618913386528) (lf 136355548954736) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1585317652275527712) (lf 127555698245674) (lf 1585317652275527712) (lf 1585317652275527712)) (lf 3195205)) (node (node (lf 2214846493) (lf 8412535047308448284716) (lf 2214846493) (lf 2214846493)) (node (lf 44535120453701) (lf 828744803935240200) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175177963) (lf 936853182003937342) (lf 16175177963) (lf 16175177963)) (lf 3424633)))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 1204357) (lf 1204357)) (node (lf 15369347235) (lf 8855337969871575646252) (lf 15369347235) (lf 15369347235)) (node (lf 1044949476249747652) (lf 8781397851398063046664) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 132507192090799) (lf 127556637098054) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 774704907278172292) (lf 1117002667811340360) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3154468903) (lf 8412697182392592056374) (lf 3154468903) (lf 3154468903)) (node (lf 14295916691) (lf 1044926382410612748) (lf 14295916691) (lf 14295916691)) (lf 1693419988264583256)) (node (node (lf 10537312403) (lf 8855256896282189807644) (lf 10537312403) (lf 10537312403)) (node (lf 1107986675685179542) (lf 8043744296414825070664) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 999920078253867162) (lf 1044939577892519968) (lf 999920078253867162) (lf 999920078253867162)) (lf 3375389)) (node (node (lf 33537319477269) (lf 105559961894952) (lf 33537319477269) (lf 33537319477269)) (node (lf 13356277955) (lf 8634058128869695373398) (lf 13356277955) (lf 13356277955)) (node (lf 130307766132933) (lf 8191246178216592326704) (lf 130307766132933) (lf 130307766132933)) (lf 3473749))) (node (node (node (lf 4630585349) (lf 1080949679992307723) (lf 4630585349) (lf 4630585349)) (node (lf 819750800901554310) (lf 9150539918246993887276) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634058124478159274122) (lf 999900281473581064) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 132507192074417)) (node (node (lf 1302663) (lf 16107233392) (lf 1302663) (lf 1302663)) (node (lf 1450033) (lf 7896107289032050409536) (lf 1450033) (lf 1450033)) (node (lf 120960574963860) (lf 7674566191972782178324) (lf 120960574963860) (lf 120960574963860)) (lf 1941725)) (node (node (lf 10256632915856606773254) (lf 8855337961075482624028) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1392794) (lf 9150666034429723279432) (lf 1392794) (lf 1392794)) (node (lf 6376087639) (lf 7453277330577507614758) (lf 6376087639) (lf 6376087639)) (lf 3457321)) (node (node (lf 121506840682637) (lf 981901273039798312) (lf 121506840682637) (lf 121506840682637)) (node (lf 125908377215173) (lf 1080989262411513956) (lf 125908377215173) (lf 125908377215173)) (node (lf 136355080077512) (lf 1071961177267748926) (lf 136355080077512) (lf 136355080077512)) (lf 3375461))) (node (node (node (lf 188423) (lf 819749693805658119) (lf 188423) (lf 188423)) (node (lf 11611234467) (lf 8855491092258906521644) (lf 11611234467) (lf 11611234467)) (node (lf 13893198023) (lf 891787498916200456) (lf 13893198023) (lf 13893198023)) (lf 9445818463007429755056)) (node (node (lf 5436088337) (lf 1117010364661170262) (lf 5436088337) (lf 5436088337)) (node (lf 132504104607919) (lf 8634031095177303195712) (lf 132504104607919) (lf 132504104607919)) (node (lf 122609976533143) (lf 7305703369191469744150) (lf 122609976533143) (lf 122609976533143)) (lf 3449251)) (node (node (lf 10805764233) (lf 8634058096983858167836) (lf 10805764233) (lf 10805764233)) (node (lf 12819292335) (lf 128657491050586) (lf 12819292335) (lf 12819292335)) (node (lf 1004422578034032798) (lf 1044939578295173158) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3359031)) (node (node (lf 6375858207) (lf 128649974825000) (lf 6375858207) (lf 6375858207)) (node (lf 98531217821735768226848774) (lf 5460866824533992112136) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1071986469458690218) (lf 1071971072872398928) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3309935))) (node (node (node (lf 221195) (lf 981884780365135883) (lf 221195) (lf 221195)) (node (lf 11068532859376786292748) (lf 119858981978166) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 131955422773448) (lf 6493920523659648335884) (lf 131955422773448) (lf 131955422773448)) (lf 958549)) (node (node (lf 1812127763) (lf 7379472334386467536924) (lf 1812127763) (lf 1812127763)) (node (lf 34638307581975) (lf 9150639008433912496192) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120901717) (lf 828753601639006240) (lf 8120901717) (lf 8120901717)) (lf 3293455)) (node (node (lf 10404368998033136959498) (lf 981879282806915112) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115691323553) (lf 8855401042256591503444) (lf 106115691323553) (lf 106115691323553)) (node (lf 7181492323) (lf 882806693846089776) (lf 7181492323) (lf 7181492323)) (lf 3227975)) (node (node (lf 10805829789) (lf 7379562415175108132908) (lf 10805829789) (lf 10805829789)) (node (lf 44535120453641) (lf 8191029983444245594120) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175177901) (lf 127556100227134) (lf 16175177901) (lf 16175177901)) (lf 3539321))))) (node (node (node (node (node (lf 548869) (lf 3416479) (lf 548869) (lf 548869)) (node (lf 106113677893777) (lf 8412580083304722071596) (lf 106113677893777) (lf 106113677893777)) (node (lf 48933703852041) (lf 7305631303900850290696) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129856929871) (lf 936856480538820676) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1400971) (lf 12886007872) (lf 1400971) (lf 1400971)) (node (lf 11611234445) (lf 136351656640566) (lf 11611234445) (lf 11611234445)) (node (lf 131955422724240) (lf 7453151215494289850380) (lf 131955422724240) (lf 131955422724240)) (lf 8121147447)) (node (node (lf 10403111059) (lf 8412490002516081475612) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503480342) (lf 125357748158536) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12765570287955625001034) (lf 855785095008075808) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3162391)) (node (node (lf 14698127515) (lf 981884780365135912) (lf 14698127515) (lf 14698127515)) (node (lf 141300197630113) (lf 8855419056655101018196) (lf 141300197630113) (lf 141300197630113)) (node (lf 15369789603) (lf 999900284157935664) (lf 15369789603) (lf 15369789603)) (lf 3195211))) (node (node (node (lf 1597575) (lf 85764591550475) (lf 1597575) (lf 1597575)) (node (lf 1876101) (lf 125355869110316) (lf 1876101) (lf 1876101)) (node (lf 1663051) (lf 7231916385199915925512) (lf 1663051) (lf 1663051)) (node (lf 131957436039342) (lf 8781587038866296668234) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 647199) (lf 14630469643) (lf 647199) (lf 647199)) (node (lf 7449600047) (lf 1026920777444524086) (lf 7449600047) (lf 7449600047)) (node (lf 14698569875) (lf 1044931879968833548) (lf 14698569875) (lf 14698569875)) (lf 140754200477928)) (node (node (lf 14295474325) (lf 7896071240443822080028) (lf 14295474325) (lf 14295474325)) (node (lf 12953526455) (lf 981894676775387208) (lf 12953526455) (lf 12953526455)) (node (lf 761947) (lf 1044943975939096608) (lf 761947) (lf 761947)) (lf 3178785)) (node (node (lf 85837127663781805736280084) (lf 981894675969933352) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14161600707) (lf 9150611998930776129622) (lf 14161600707) (lf 14161600707)) (node (lf 61029808136231) (lf 127555160703024) (lf 61029808136231) (lf 61029808136231)) (lf 3391835))) (node (node (node (lf 10000343173) (lf 109960223064104) (lf 10000343173) (lf 10000343173)) (node (lf 26940786663433) (lf 8412697176895033917484) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449747535) (lf 855758701897170952) (lf 7449747535) (lf 7449747535)) (lf 132507057856689)) (node (node (lf 1695919) (lf 963886877818667092) (lf 1695919) (lf 1695919)) (node (lf 62126769446957) (lf 116561118134336) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232775721031) (lf 7674737328758622568468) (lf 52232775721031) (lf 52232775721031)) (lf 210014640521278)) (node (node (lf 12282159251) (lf 125354795368476) (lf 12282159251) (lf 12282159251)) (node (lf 35738356211759) (lf 128657088397396) (lf 35738356211759) (lf 35738356211759)) (node (lf 778319) (lf 855785095410728998) (lf 778319) (lf 778319)) (lf 3309867)) (node (node (lf 990879889489035404) (lf 1026938369496236072) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 954873085387358340) (lf 1117021358502264934) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 13355938164705535475786) (lf 127556503666756) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3539301))) (node (node (node (lf 1368199) (lf 11543863340) (lf 1368199) (lf 1368199)) (node (lf 15771984035) (lf 8412580088802280210486) (lf 15771984035) (lf 15771984035)) (node (lf 16040845519) (lf 936823495189987336) (lf 16040845519) (lf 16040845519)) (lf 974899)) (node (node (lf 14026940557) (lf 1117012562409111559) (lf 14026940557) (lf 14026940557)) (node (lf 864788446912544912) (lf 9150548936441364922432) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1108007568553951382) (lf 101165136805910) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3260681)) (node (node (lf 12416360585) (lf 8855464061865049227292) (lf 12416360585) (lf 12416360585)) (node (lf 35738356260897) (lf 131956697071716) (lf 35738356260897) (lf 35738356260897)) (node (lf 6376005665) (lf 936839987864404006) (lf 6376005665) (lf 6376005665)) (lf 3375425)) (node (node (lf 10671579287) (lf 1117024657037197352) (lf 10671579287) (lf 10671579287)) (node (lf 118211393151171) (lf 8190984947447971807240) (lf 118211393151171) (lf 118211393151171)) (node (lf 7584194667) (lf 1071978769453793374) (lf 7584194667) (lf 7584194667)) (lf 3457393)))) (node (node (node (node (lf 548875) (lf 3539325) (lf 548875) (lf 548875)) (node (lf 1368227) (lf 9150449846254446313516) (lf 1368227) (lf 1368227)) (node (lf 128107132035271) (lf 7231871349203642138632) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449960551) (lf 127556502880324) (lf 7449960551) (lf 7449960551))) (node (node (lf 9887580933094851559428) (lf 981890277923356683) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 15906250925) (lf 8634031089679745056822) (lf 15906250925) (lf 15906250925)) (node (lf 5704933443) (lf 1044916486805815308) (lf 5704933443) (lf 5704933443)) (lf 7986798679)) (node (node (lf 1220629) (lf 9150359765465805717532) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 136352864600136) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610379350219) (lf 101165807894560) (lf 122610379350219) (lf 122610379350219)) (lf 3293463)) (node (node (lf 14698111123) (lf 1116992771199516712) (lf 14698111123) (lf 14698111123)) (node (lf 1153027620231053472) (lf 9150611997831264501844) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1876069) (lf 8191210149419573297200) (lf 1876069) (lf 1876069)) (lf 3178833))) (node (node (node (lf 1335443) (lf 864776894657298443) (lf 1335443) (lf 1335443)) (node (lf 56628540153895) (lf 136350985551916) (lf 56628540153895) (lf 56628540153895)) (node (lf 129206509461699) (lf 8781442887394336833544) (lf 129206509461699) (lf 129206509461699)) (node (lf 1657386792662171728) (lf 127557308186704) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1187975) (lf 15301959780) (lf 1187975) (lf 1187975)) (node (lf 16040468655) (lf 1080963973644075062) (lf 16040468655) (lf 16040468655)) (node (lf 48933972254741) (lf 127555697999884) (lf 48933972254741) (lf 48933972254741)) (lf 140754200363192)) (node (node (lf 10537312389) (lf 8633941003393546321948) (lf 10537312389) (lf 10537312389)) (node (lf 16711688377) (lf 8855464086054305038408) (lf 16711688377) (lf 16711688377)) (node (lf 761885) (lf 1071944679627096096) (lf 761885) (lf 761885)) (lf 3162407)) (node (node (lf 88521223397517) (lf 14630469672) (lf 88521223397517) (lf 88521223397517)) (node (lf 8338874188302428700867) (lf 1026940568653824090) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13208400242012120989734) (lf 882809992917844030) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3539291))) (node (node (node (lf 1155205) (lf 116557292929064) (lf 1155205) (lf 1155205)) (node (lf 162730942472200) (lf 9150566939844758159404) (lf 162730942472200) (lf 162730942472200)) (node (lf 6375989319) (lf 7453367386077380771848) (lf 6375989319) (lf 6375989319)) (lf 132506789224625)) (node (node (lf 2214731789) (lf 1053958870097805396) (lf 2214731789) (lf 2214731789)) (node (lf 62125695639569) (lf 12885737536) (lf 62125695639569) (lf 62125695639569)) (node (lf 103367511432038939215151174) (lf 127553281654804) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17248952513)) (node (node (lf 14429905047) (lf 136349911810076) (lf 14429905047) (lf 14429905047)) (node (lf 4228309039) (lf 125358687682646) (lf 4228309039) (lf 4228309039)) (node (lf 122610245099727) (lf 936849888703545382) (lf 122610245099727) (lf 122610245099727)) (lf 3457325)) (node (node (lf 4228128799) (lf 1053962166686400552) (lf 4228128799) (lf 4228128799)) (node (lf 1026937276696404100) (lf 792724801734443046) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 13355938164155175485482) (lf 127556637884486) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3457383))) (node (node (node (lf 9740205138888510980100) (lf 864791188308672523) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055131661) (lf 7822320307239519846454) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843434569) (lf 1071931485487562760) (lf 62127843434569) (lf 62127843434569)) (lf 13651122103079349665842)) (node (node (lf 11879587985) (lf 954848888546983964) (lf 11879587985) (lf 11879587985)) (node (lf 1080969475564863632) (lf 8855419045659984740416) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 5973401685) (lf 855766398478565398) (lf 5973401685) (lf 5973401685)) (lf 3195149)) (node (node (lf 101165808402580) (lf 9150666010240467468316) (lf 101165808402580) (lf 101165808402580)) (node (lf 1441187619047702560) (lf 16643981414) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1585318752055656480) (lf 828759099868315690) (lf 1585318752055656480) (lf 1585318752055656480)) (lf 3506497)) (node (node (lf 14966579351) (lf 7822239236948668891180) (lf 14966579351) (lf 14966579351)) (node (lf 963883583378350214) (lf 666607517547266056) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 7584194605) (lf 7674737351848366751806) (lf 7584194605) (lf 7584194605)) (lf 3252619)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 8412616112101741101100) (lf 15235080355) (lf 15235080355)) (node (lf 114912455598217) (lf 747672310840082440) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449927727) (lf 936857580050448454) (lf 7449927727) (lf 7449927727))) (node (node (lf 6346382602072256233604) (lf 954873081225707592) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719399) (lf 8634040096878999814198) (lf 3288719399) (lf 3288719399)) (node (lf 14430150867) (lf 828753600296828940) (lf 14430150867) (lf 14430150867)) (lf 16577650871)) (node (node (lf 10537312403) (lf 7822239228152575868956) (lf 10537312403) (lf 10537312403)) (node (lf 855785096552431766) (lf 8634031099575349706824) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 122610245001371) (lf 7674701306558673305632) (lf 122610245001371) (lf 122610245001371)) (lf 3277083)) (node (node (lf 18143888236557) (lf 963875879145439272) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033730115) (lf 9150666041026793046100) (lf 5033730115) (lf 5033730115)) (node (lf 1603345246266892356) (lf 882802289893998640) (lf 1603345246266892356) (lf 1603345246266892356)) (lf 3375445))) (node (node (node (lf 1089541) (lf 981870486713761803) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952419553286) (lf 954857685848326188) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1053955576127045770) (lf 909828288926007304) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132507192107241) (lf 1071984269562069086) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1302667) (lf 15704342539) (lf 1302667) (lf 1302667)) (node (lf 12819226791) (lf 9150666024534118629430) (lf 12819226791) (lf 12819226791)) (node (lf 117112149942421) (lf 1044949472155140108) (lf 117112149942421) (lf 117112149942421)) (lf 1711431637323710524)) (node (node (lf 1237015) (lf 7822320292945868685340) (lf 1237015) (lf 1237015)) (node (lf 1556650) (lf 1117002666804559944) (lf 1556650) (lf 1556650)) (node (lf 14832803997) (lf 828755801064947750) (lf 14832803997) (lf 14832803997)) (lf 3326247)) (node (node (lf 121506572230797) (lf 16107044904) (lf 121506572230797) (lf 121506572230797)) (node (lf 117111478853827) (lf 8855491117547673960538) (lf 117111478853827) (lf 117111478853827)) (node (lf 136905372803273) (lf 104465953390654) (lf 136905372803273) (lf 136905372803273)) (lf 3440993))) (node (node (node (lf 1613957) (lf 125351036780555) (lf 1613957) (lf 1613957)) (node (lf 10994736874783047434250) (lf 9150611975841031946284) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14027448519) (lf 8781532959386884407304) (lf 14027448519) (lf 14027448519)) (lf 8892402629997261095088)) (node (node (lf 3288473609) (lf 1026938369496236043) (lf 3288473609) (lf 3288473609)) (node (lf 91882494649641645491159056) (lf 7896161332227578953792) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 122609976631447) (lf 828753600967917590) (lf 122609976631447) (lf 122609976631447)) (lf 3285391)) (node (node (lf 10805764245) (lf 8412679153700431380508) (lf 10805764245) (lf 10805764245)) (node (lf 12953575599) (lf 136353804124246) (lf 12953575599) (lf 12953575599)) (node (lf 122610177982622) (lf 1071957877524906022) (lf 122610177982622) (lf 122610177982622)) (lf 3211569)) (node (node (lf 6375596059) (lf 1053967664244621352) (lf 6375596059) (lf 6375596059)) (node (lf 98530627489893313900199942) (lf 104465953628222) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407411765419) (lf 114361558040656) (lf 131407411765419) (lf 131407411765419)) (lf 3457387))) (node (node (node (lf 900799099506311300) (lf 963870384875814966) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 59926672416781) (lf 9150485880549023481910) (lf 59926672416781) (lf 59926672416781)) (node (lf 12396716465226540187664) (lf 5903624713299868942348) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 16510632146)) (node (node (lf 1204243) (lf 1116978477548240924) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 1053947873035337792) (lf 1499191) (lf 1499191)) (node (lf 8120901719) (lf 855785094605422618) (lf 8120901719) (lf 8120901719)) (lf 3211535)) (node (node (lf 1269787) (lf 11543085096) (lf 1269787) (lf 1269787)) (node (lf 106115691389105) (lf 8412679184486756958292) (lf 106115691389105) (lf 106115691389105)) (node (lf 1859683) (lf 1071957877793341482) (lf 1859683) (lf 1859683)) (lf 3227973)) (node (node (lf 2214830097) (lf 819749697026965548) (lf 2214830097) (lf 2214830097)) (node (lf 48933166964805) (lf 7231799291609604079624) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906726117) (lf 8191291221909447508030) (lf 15906726117) (lf 15906726117)) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 9060024331) (lf 1335429) (lf 1335429)) (node (lf 1876131) (lf 9150485875051465343020) (lf 1876131) (lf 1876131)) (node (lf 936859236700815496) (lf 828755799051681800) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 131957436268750) (lf 1044957172628963398) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 253969) (lf 14228185172) (lf 253969) (lf 253969)) (node (lf 4228243499) (lf 981884781170737206) (lf 4228243499) (lf 4228243499)) (node (lf 14698602707) (lf 1044928581433901068) (lf 14698602707) (lf 14698602707)) (lf 206716307161204)) (node (node (lf 117108525670547) (lf 9150404801462079504412) (lf 117108525670547) (lf 117108525670547)) (node (lf 1107989974220062870) (lf 8412679177889687191624) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 999920078253801626) (lf 7674728328156437577760) (lf 999920078253801626) (lf 999920078253801626)) (lf 3391773)) (node (node (lf 33537319477261) (lf 1116998268757737512) (lf 33537319477261) (lf 33537319477261)) (node (lf 13624713411) (lf 9150566962934502342742) (lf 13624713411) (lf 13624713411)) (node (lf 15906709733) (lf 1044946176036126768) (lf 15906709733) (lf 15906709733)) (lf 3490133))) (node (node (node (lf 1409392645) (lf 94560953106443) (lf 1409392645) (lf 1409392645)) (node (lf 95668720124038) (lf 8043744281021662281772) (lf 95668720124038) (lf 95668720124038)) (node (lf 1695823) (lf 127555697967112) (lf 1695823) (lf 1695823)) (lf 141303419363537)) (node (node (lf 1433735) (lf 16107044875) (lf 1433735) (lf 1433735)) (node (lf 35737416622121) (lf 8412616123096857378880) (lf 35737416622121) (lf 35737416622121)) (node (lf 117112082825364) (lf 8191075026037589147668) (lf 117112082825364) (lf 117112082825364)) (lf 17181802716)) (node (node (lf 10256777031044682629126) (lf 9150485866255372320796) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362575917) (lf 117661971955796) (lf 4362575917) (lf 4362575917)) (node (lf 778331) (lf 7674638259462424887334) (lf 778331) (lf 778331)) (lf 3522857)) (node (node (lf 720662262378037388) (lf 1026937269984591912) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 117111478853765) (lf 8855491123045232099428) (lf 117111478853765) (lf 117111478853765)) (node (lf 136355549880520) (lf 891820490707484740) (lf 136355549880520) (lf 136355549880520)) (lf 3391845))) (node (node (node (lf 319495) (lf 819749693805658123) (lf 319495) (lf 319495)) (node (lf 129204227498147) (lf 9150638997438796218412) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966972619) (lf 8191246156226359771144) (lf 14966972619) (lf 14966972619)) (lf 958563)) (node (node (lf 5436219409) (lf 1026940568519524363) (lf 5436219409) (lf 5436219409)) (node (lf 106114751766673) (lf 8855392024062220468288) (lf 106114751766673) (lf 106114751766673)) (node (lf 135804653068439) (lf 8191147084731138834454) (lf 135804653068439) (lf 135804653068439)) (lf 3482023)) (node (node (lf 12416458903) (lf 8855419025868775440412) (lf 12416458903) (lf 12416458903)) (node (lf 12819292319) (lf 131956025983066) (lf 12819292319) (lf 12819292319)) (node (lf 6376104025) (lf 882796792335859750) (lf 6376104025) (lf 6376104025)) (lf 3424567)) (node (node (lf 10805829787) (lf 131948912361512) (lf 10805829787) (lf 10805829787)) (node (lf 98531217821735768159698950) (lf 6124949611188743929864) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1071986469458493610) (lf 122058139484248) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3342703))) (node (node (node (lf 352267) (lf 1026920777309929483) (lf 352267) (lf 352267)) (node (lf 90673421238059478307651596) (lf 125356540198966) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912791167120) (lf 828743704692031500) (lf 114912791167120) (lf 114912791167120)) (lf 2023543)) (node (node (lf 3422740499) (lf 94568469331996) (lf 3422740499) (lf 3422740499)) (node (lf 65425170161703) (lf 9150666030031676768320) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526426865737) (lf 747685504979615776) (lf 66526426865737) (lf 66526426865737)) (lf 3326223)) (node (node (lf 87421711769747) (lf 1026915279751708712) (lf 87421711769747) (lf 87421711769747)) (node (lf 141300197744801) (lf 9150548947436481200212) (lf 141300197744801) (lf 141300197744801)) (node (lf 6913024067) (lf 891813893100847152) (lf 6913024067) (lf 6913024067)) (lf 3260743)) (node (node (lf 106113677910173) (lf 105564659515436) (lf 106113677910173) (lf 106113677910173)) (node (lf 48933166964745) (lf 828747002958528520) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676909) (lf 1044957172092092478) (lf 15906676909) (lf 15906676909)) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p29079 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x115c0644f9f81e63e7622c80c88ddb1bb40484f9b8c5a11da7ccc07f1e613e5e3bc86e08db3016c04086d91ef93e56389877a9f2713142ae4f91882a12027bac3991ee9395e33c8e569deb0a7477a4f8f81e63c5a7c6c77b0f0f20043c34f17810e0aa406442e385c603223bec05b1f191be60558f17027d1bd605586f50df21ffc3f786e10efa3e36037800707ad10f6044843c93bf277c30789e29f17019c15580c89f0f075403e8f868fa71f4c4038f89902a1b0a39ac2fd0e693e1e07e8f8585fa3cc27c1c0b505d93e0601c80909efb110402d83991ef93dfe02d8f7d87fa0f627bccf7901553dee3c784769ef31be437280708dff1bfc0554f7780b604fa7bac5c508593dce37a80aa9def3bdc11a47ed900e1fb43374f718c9e0bb27b7c6e50eb13db618480729ed7035412382970e693c86191831a9e0f0da416b473580b63c843d88735046600440028f069e43016c374870f1e411d863ed87609ed3193c1754f6784d60b9a787c01701563c3c36a47478f621d1a7b2c2af0c511dde3f787769ec718f473a47838eca1e0a376c6ed01551bde37b80aa9ec30abc32947038e0604427afcf4d06e93d7607282e69eb70ee47314f339e6607ea11ec20f04793d6637286f09eaf03f409e453d8a4e124c29e85089dd7019c775425380fe094a7aacf4504923d4e39e87f89e8b19e47a24f51867e0b0c1ba4f4f86460bd236ec6dd0e751bce3a387b10de53c9604180e5051a3c927a6c7f50ed53d2e34f8f498d6e1fcc40388048e7b1fa439e4165871605941c74f47865a0bd2775c2ab1dd5121e243856e9e8b1a0434f4f43902a1e9e40387a69e830b341b647f58fee1fd237ec6fd01553cfe08782f48f33201c3cc4f3d824a0bd279dc68b0a861b1a777c0e31ddd204640988111dc91c0e38188010dc53ce622d80c89e6f119c2ac46db81c21b6a399c05f0df61ccc055861504711d063ff87409e6b08342d382388e631fbc3984f338e561b963f786e49e5f017c1238f2e9e6301740558f17028510e604484389e5f00ec03646ef90021bba796c6c71cc31adc73088109e57394c3de4f25809e025a3a1c8010e853bc602f8f248e5f02ac04786ed8dea1ffc37646db8106011404b46d98f0602ac36d86fe8da71cbc39a86d30db21b843c08ef09e531be40554ef19de201c2793c7ef0ef93c9610682349e470e6426683de9e4301b4001813c9e3f012473e42d585aa02aa78ec0891e3711540644f199e2e02aa36bc6d701551c2e3f7870a9e2f1c2c3f786f88daf1b5c37d42d58dfa0b543adc6d90eb53bc600383d89ddf020c0dc8eee8e0f1ffc383471780da0c260558ef10dc108f615b8067061208f2386c7db0e2d1b5e36b870d02793c0e781872e9e2b074c09e4f138ffe1cba389c8010e251de63ff87789e2302ac3898f0f90021bda786c0db03f602ac77887269e1702c41734f098e1a1f6c3994f07827a01b4782c7071e071ffc3704f0183f604443948eff90021c0a77ec6d90e693bee40a8ef9900e1f4a77bc73501561b6437e4ef5841a08ca779c2d101561d54778c7ff0de93bbe02680969ddb019c15b8eeb841e08f23f3c067056e083c11f46df8dbe1f9a72ac6810d8a395434e4e6b809639aa72bc6811cad3ba628084711d59085e10b86769dcf053c18e4ee58d021b1a771c203038d1a3e34783d5099d394634a8e5086531a5436683290d553b860a784e89dbf3a2401a4edd8ade19f424587b70f3612ca76dc2cd14a93b66108804f04513b5e34686c69dab0494766475d90261d72769c0c70ab53b460f883609d9f043c766c33105e93b2e101812703813b2624b8ec78a6e049c25e46dd8dba1daa762c32d1d8704b417a4ec18d263afe3668ebd865e1aaa3cdc7f70f353aee02982289d731e5c3d2c8130f493ade3d288130fe13ad607782e69d6716dc35347a190261e82758c2e505ba0322757c6370d7d163601780310b19086610c82b504d13ab634e856d090f1fd43fb87b688fb11f405a84869d57169435e84ba9d531a341a483029d4f19f4278848b09613a9600e8031078d3a8e108833c9d430ce419e8e9f810e084415982689d3b137426a810c89d70e942754e9b816202d42ac4e9988c607bc26e85549d2f0fec63043eb80d20faa74ac77f1d271f6c3864e9183ca1562747c0bb018200d2746c67b0b2e3a2e35b87c10fee2022744c2130ced3a1e034845d07d13a1623380c89d0719c433a84e69d031b3435743a387420e8c33b4e7f815e02f41054e7d80c6106c03b4e7b88b2121273cc0c3041539de03180eb00ed39d6077838105d939ce08c821b006939c6157862689d7022422e843489cb13ac33984e49cdf02c42ac4e6d8aae1392734c089073e39a22abc45700d210241ce83ea8aa7155c06285529cd7018c076841700ed39a622a84349ccf115c20883e89ccb1adc1b68805100e1da2731c227043e00d2730c8131005397e33c869f0b2639763f987bf900e1efa72dc27b0d6e1d3c3f4880a9cb3149c2844e578d3e1b1472ac7f11ca7204c4084e5186561aaa085c10b0321393e27b84fd16f91a8633c86870d4139361a083431419392e498833f1219392624d849d0069391e10a82b104893916293853d1c87124c2834e4189ee140455e4e3f89ee14045384e3d95ce13d45624e3b858e17bc13d4e39845e092234ec6790d39) (ReplayFast.packedGroup 6 0x4236130908b830e0cf22e5c5e70b95422624c84c0a10f16cc2d25085830e0712841c14f0d2e13b2840c697063541fe1de907d892e12fa83dc54309ee15ba83cc3bd098541de3ec87d10b9941d633a85a500ae0e841e35073892e12f2838c697029e0c6a837c7f51e8941b6130833c8b9718142e5506b8b06176a834c34520cf061c19c4eab877a3aaa832c53f0a15418e81a87b6a0c31a043cf87fb0d39417e3cd84b2a0bb0d1419c505b8a6a41660c3851ca0af1b3c35f50558f6a1edc3cc87f50966199434e50538b0e161401a503f8a5e40fa828c4990a350b8e16d82e2a06314a48184f4d9e9a0dba827c2c704fd41361968390a09709842ee50498e4a1ada823cf490d3941161308336a08708441345033810201fc81950418fea1f5281fc07d00f640f61a0903b83f206a281cc53d206a1ea281bc1f3071940d63fa869ca06715ec2e65031891a1432817c05f0f023c9c77e8f29001a08d2394c1fb0e520232816c6ef0ef5328e06c80cd01ae328a815c3d91f2e01c2814c46303be135428a8554a04f07940788f9ca04b017426688091d2a050a811c29906d20d4a810c29906d21bf43b18352a02703448094d9b807a0fe41ec8d979f2e01ba6c9cd971b3610146c94d9787f20ffc6cb501f855a0ddc7b8501d8a9e127c28d501b816a3f0a80cce81041505e61b481cf02f1405e0ec82fd02791bce14e820d0de540560699013808202427f1c5f71fc53efe0f8855a9c27162c7df4e119c2611142278e109c27388c2218e12a023020c0e2500f8a6e1afa806c3a9074e19da7c0c04d1f013fbe22b83ea87070e0c35f40e581ca3fba805c2eb0d9e0e327b8c0f31ee1402620583ea9eff0a747bf50078072100c802c06f20073d6404750018c9a1afa7ffc5830b493ff6157863d05d53fee2238f7a9f5301947d44ff9818e11fa7f7c04f1fdd3fde02680989feb0bdc1b04ff386b203227f8c2ad03e23e7a7f7c28d01353a160f88e849fdb0e541eb4feb8c3603227f4c10102a91ca637787289fcf0e8c1e54fe588ce3f0a742c2bb1d093f8e2c185e09fc33bfc0894fdf8bea17827eec5990ced3f6e31585ba9cfb03b473e4fd9807201b27ebc45707d13f5620583e89fa704fc78482389fa3115c23f4fcf8c96191435f4fcd873a0f1a7e5c40700e53f2674482289f8f04fc38387009f8b13340a14f7b8f0a3dea7e1c2bb0c4d3f061ce83f09eff08347bf4fa38dca01c27d0c4651f0f0e741f54f818372038c04c4e9781ae101c74b4f7f8e82095a7bbc5ed0f753dd674585909ee7038c04d4f6b8dca01ca79ac0e701353c8e1ce83ca9e0f1d1c12a46f3811a1bcc12a4ef78d6e1dc41b74e978c5a111c23b4e7385760d82726c6cb0d5d392e078847e8ddb01ec3764e3d80be3bda399c2a50e651b6622486d88da701843694e3b825239ca409c2991e0d203e0408f74901b0a8c7c3480b80c23cd2404c44b1e45201e7208e3c900701a47d1480180d23e823ffc1cd1eed1fde0e68f6a8fdf110c7bf47e980f63e023efc4071d2d01c602d807080db016c036406f80b601ba039c05b00e5165633d85948467017c119409180f6024212ac07f04a905ee03e817a82fb01f40be43db80c20f6a1ecc06107b1023603d808c8857020421543d780c20f5a1efc06107bd0f7603083dc8473017c11c423580be08d211bc05f046d050e02e8142827f017409f414180ba050209ec05d027910a60408428811f01ec04744b58cfa12d2259c67d0965095e03f8256885b0204216469f8cf21a7a351c6790d4512c633e84b08fbb393472547d7867e38ea2cbc67b0b2d164633d85908b2719ec2c947cd8fee1f323afc7f70ebd1cee3fb873a8f831fdc3e047bb900e200a3a5c8070e951c7e403871e8e0b1fbc38247858ffe3dca3b9c7ff0f091dc63b987708ea71dcc3a9473f8ee61cfa392c7730e491ee63dd87b88f5b1eec3d647a38f761e8a3cfc7bb0f3d1c8e3dd87228fa31fa43eb47cf8fd21f3a3e1c7e90f8519be409866e8f93204c3e8476590261f222f9c7650be51f6e3b287de8f2b1d943ca47b18f621f72396c7db0e59005e40080168eeb20043ba46b7901e1ada402c80d0d6d200e40286b68fd7200c35b47d990161ada36ac8090d6d19be3f5866e8be71f642f940178daa005a0bcc0d500b605e2799c1d5053e0d4a77ac05f1de93c5607e805d1e293b2e29b8eca81f7072c07d4f1f8d261aaa10cc08704313ace3658eb29ccf01a47334435811210d204ec0830139026e041809a886f022421b443b811210ea122c067048909060338240847f019c11f424380ce090a134c08704d1055603281548133020c04c40978106025a03bc06300ed042e042810a832302140c843ed80d20fb21f7c06907dd0fa603483e89d0f0e947434e77809239da723c0ed1e3d1cae0338e46832b1cac0fd41799e6601b207dc07d01f606540bc4fbf8b1200d2797c6d10d7d1c0e06b87031e5d1d3e3f4874e9f7b0a6406d836905a13eee05986269eaf075402f82fd1ead3ee62d083c887e301a41f84fb78ab2156c7dac49f0a413ece2fc82908ec71ec43b14fb18d760e2a51fc543147d3ebe0ac82f48f1b1d943c647118ffe1c427d6c08503d63e7a7d5c10300693ea60f080c8828f051c0864fa7841e08a27d2c2b50c511bee031804900ed02ae37d80aa9f47104c03b4fa181e6)) (q (ReplayFast.packedGroup 6 0x44e281bc69d206e1fc2665ce19080e38725f7c3ff07fa332a5f6cbef07f62fb23bfc77f1e4e3a4c794800b027d47062bd85e90b2546fe33a867109d13abe31c8eaea35302fc05786470b8217fc1754fb98af216427c6c2a30e693c661ff8dce9c6f0194031817298930fcc6244c71804e00647dc4c6b8a3606425fec6810d85220617e82a31e3111b6466846d0a022302236c46d00c601a462e459d8a2e1562236c471117a11b41fe806307f631b2236c3fd07f6030405e806308da156c635446d88da0fec1fe859d0d9e18e48d48e371102019c0318c169103127c262850300c6220428b8c6f1f1a318a440c0bf017a01a4032806318e213b42d3869706c22ff44404f8d873244547c684289c6f11cc23683fb07fa1674367806318d602f4060855b098a02fc033806500c62fec60b8e3718061a5c4068361188d46a606080bd00c61564635459d87ea0ff41fd80630b3a314a888c1d322211676013801907e60f1c1f9859d07f646a406080bd0ab246f629986be8b3b009c00c859d079146ee2fa8436a3731e643da91b78a5a15ba815c015000a40aa8dac5fb0b491dd61da87750dc546ce1a290b4a35f0b841c8408fa05a023a8d4c06900c631ac1fe8e1a919b46a446651ad891612c2466c8cd0662377a466c84b23620cbc3668f1f235e3b148d688d909de23328d8c06500c60cc40b98171024a39fa8d7c695064a465a8d6c0672352354a8d5c2cd06e9366e1ca8d9a9c6f030405e806900ca156c71b8558919b2334117887491b3236443b822f10a546a606080bd00d201942ad85590d2638de24f84e898930304057847e97fb01940318bfd05fa312270fce1f0b4e38da8d3cdcd0b4e379a8d2c3491dae468e1b691a18ee220728cfc535030e07028cec537078d466e14282e6a33314d435f519780ce019418e51958dce1dfc1fe877ca047073c81151939e0a0502369c6d3046946461ca83f707ad463e15282349f473e8c3c9518d8042009c01680331c9212fa3bbc7770f11462e74783eaa31311941f551879a0a091c6805185816a02cc3145183873e10d28c0c21704891e2e21586190f621e2a8bfc50502f945f60e980fd028545ee2509179875a19da8bbc0af015a0e7c02a8034a2eb145c275465b853a08e232bc6570d72196a070c0e100ed45ce7a686a2a2e31f443d5516f80ce08fc01580c8a2db1efc2c8516b892e45a634b8676a2cf0ecc87847d383c6437a177c5e70a7e0bbc33486650fa6171a177c53f0bce0bbc8b150b58a5a42d28b2c5a500ae42528b1c5270a7e141a8b0c6030afa171a8afc3b9078200d2141c5f1067e0b0c141515d869243d28adc051013945663058dbca2af0e2c15e8630a2ab183c2d551538f821f928a8c22f1aa909ce1398caea29f19e4280852f208d35162e28d44a29b02ec05c8089010e19c42f1514b8112021429a851ea29300ac12251478f3e12c28a2c5fb0d7d178e2f085e30bea189a8a1c6010d8945063dd87f30d4544ce041808705c244ca89fc6bd052144f604180850a6e04cc0e241ab8d6e1c940d54f59817602dc04480851eb2156c28f4f4b8cf23d2a89dc57b0b2544b604480870bd617c48965139891a12ca89bc089010a14cc24c8520a26b1f6436f862ea26717f41485131852202e405682eca25f189c2ef4e619cc21b12896c8b91fc622ba895ce77072144a629f85089eb302240428fb48fd300e40378f590fd1449e36f87d8a0bf417c36a51258cf2411a10ac2b1042a08fa891c2ab22394486028809aa23f01fc14a86fca23b083c11f511b8ab602c4241511988920e641ef8f8d085940261ce9008a22f03bc1c082e6a22b11341cc85a707bd444e2d383dca22303f437c510f8102112c3c24d23854607747944d219a42158c2b58d229a4338342b38d20a21b1a24362510b81de44260f180c8a20f03bc0f280c8a20b370c2018dd6a20711941f751018bea176a87fc64f08ae120287ec5ed2181204640887f0a1f715ec72f50f98b2e43de72e869ea1eb0cfc1b750f38942136c1d486768ccf01943335059893e4162878c57b0b213d26350833f1e9143be19f82c71cc943b631890eb8dbe1fe2874cd9707ad439e7a18508a1cb10d42f1466780d21392183c0f101c63222180c3010cce0c1a3a4c7db0e91438e15682e6a1c30ab41b050df810e0acc06450dd81f203f463a46f980ba1be286dc0570069436605a80b30c49435e31682d6a1ab079c0838154a1a7118c1f750a188ba428278cc1cd1e320502868c5c9219f0d14866c251066d0bbe3d6881b0f561f4430285c70cc61b0a174c2ef01660ba2865c355066d43262338e70a18f182c31850c589de36da3cbc6b5217e150c3cb90379ca61b0a76ec6b50a8642d476e8345206d3b7635a84ef1db9430e3e190c18af2164a85fc48b09de12ca85ec60b1aad42ee2d590b98eca1ef285ac48b216942de3dc881aa16b13bc79d84b30f36205a859c331071942c636686bea15f1a542d886cb0d513b3e30286c48f5f1ebc3928ecf035542b625d86750b4942ae1598360a153126425d50a78bea1afa852c4670c4d428e3498676a1430e941f5509f8bfe1afa84ec7c10fa9426e2fd865c879f1b2c35f43c5878a00841e750998fb21b7c31a509780a242561cf83c69d7b1a4c75e50938a7e149c2b750918a66126425e508f8fe63d12819c5e92065) (ReplayFast.packedGroup 6 0x2046408869c8b9f15f430785cea36f150c2b750b79e7642dc8db51f796662ce28fac6051ca947ce27d84ef164147c60fc91ef9e9a1a828f6c60b221947ae0ef80c8a3d30b8460051e7864e0c5a8f2c5ed0d6d47662bd91d8a13b173484e8592a3c7179c5e151e189f613f459851df8d023d2a59dc4fb09fa2cea8ecc6811cbd475615a8656a08341042e548978226225a8e9c67b197d069e0fc81a6a3a313d45bd4e09856a1952690c22f1ea9347e27d84fd09de2c92666c1df041532fe2f4857b20ed32f65e585ed178112be65e85630ad634842578cbe997b32f470485651a3d32f62578ccd0aca32f28e7c4f7208d1e2e226878a97f311845fc51c98d1247228cac0d92329435e06f90d69a47017c69147978d161e5a88dc459223540960ed90248db3036436c502381de408a269c68509a506662358198802f017c00b51afa3a64752177c60505dd45fe0eb917ea2cf17a48b3511388a2444a87fc0f321fd442e156910a9ed303cc7b450658a4e4192803c0d3200d094e14f82529027036c409480f8892203a405c2a1101520260308808a06f14cc81b4c4380ae310a5fdc44117f516760f5859ca33b1b3c8d7518f8bd243c28b0c5e722c145b61a48ed69ce707c473950bf8a5a42fa82cc53520b141ae2fb906a81c304947a74045808a038210cc5d5043110e621c843709320e7c26051538b4e1b4a88bc6690a1942ee15a80c8a06f061c611502b8be2430237ac6f50002003c87450238702082a80bc20f04813fa6782806e82f300ec0bc4fe19fd205d27e3c4611ec70ad42eb86228da740ac369465b841a196a6b3c5291acd3a566ea8de90b8a35d26d0cda11d2a17b45b24e9596e236862f385e916cd134e279848b09a5359e298894499e317b487e8593199715ec5b54c718f521eb43e0881b0b26198c363419987fa0662599c60b0c0a2cca62fc33d050a3a823efcc5f18d21f7c6364c5fa39e332a62cc3b3134131268a9863098870a142d08c2d842208a2611c4990a39301e340903698070e747eb4c018d9e19625fdc39708512fe62eb84368b3b117c2ce462183da0d8230fc61f018e18823afc60b0d8a205c3af87cd060619ac2d54bf78af243f430590ba97d70aac11f48d980fa03f40e98f0e918b13f427b88c48e0315e48b687b48707169c8c74113818202bc03283f317d6044c380838311b20ffc1fe847f19e123660328063021e019c5fd8bf307ee2fdc5fc84f511b12f96294848d09611ca61a491ca8aab140c2aa4703839a036c37c46678e1e1d8c811457384a61d1c88f40cf819e1ca2239c37706c111b674a83de8707044c3808573070614ec266866708e50e0e089857307e611b41ff83f917d60ff401d80f90e02043c05e80af00ce019403188cd02da31248e88d671c0e30041058be503260e0c3818da09803019c6b383811b42091c42d4be5817a02bc0138019233a082a5f1c06500d2139406080bd17c915ce5f5846d02260ff401d83ff01f2043c03280630d4605b43fd81f30f7215cc2ba817b0a5a14bc7f0870888db044c5f5810f00c611b41fd83f7099631246288bf90a022f8a5fcc3f3018202f40348065004e006427283c717cb42442ac4be388e61c02410d06f0ed511ce19888da88db2fac087806500c605b405e806317d61c0407c81131892319c2218be5188e208405f8ff50e02044c62491d100c6319c5f580f90886208423980bd015e082c5f18bf900b21b5c0ed846c97f3019c0318c17017e0a5c1528c2d1ec631ba5f2c063017a02bc410820b17c6019c60b805905460bf40ec84730dad2f8e03d807d17ca06bc601482180ce018c60b805907020de46168c47052e037c17e81d90dae0c9c410437f86fe1afa380c06317d6043c378c06502e105ee0ed84cd027d044e0bd811307e60304057806918e211fc665417b822601a4624817a833338142018e1882f705ec20384051c0105ee70184031c2d044e034806317d630d48ec811318b9005e03f820d002d044e031806907e6009c00c8113095612bc1e38c4c8227018c0348065021e02f401191df03322f8c0898c01032206bc0b6411380c601a408791df03322f8c05780190132018c034806517f203e40e9813f0e123bfc38980c10326044c0bd8043189a460c62c850518be030405e85588333018c034806517f203e43788c0103a63f1c0cc46f1807e018c034806517f203e40338c11017e02f401181910326044c38087050e0e1bc480b813f1886027c0e68335011a301c611826b04de445c61451df80d2019484888c509ca14ec466850111a1066601f81990225477603191db80ca05b28ecc06300d213d462e51d7a1d618ba8d4c2fd0fed400636f87710c621acc1b64383a3520e0c80091c298e30fcc63851c98c1616a2664c60b06924432663ccc7186a10146df4cc787fe0fdc6194bef8d0a1a725f5cc4923920bcc5f54bed81ae091c14b87850df21b84001806c91b3140446d832b11b12fae0348beb17de33242038cc697d701a40318bed17d5472603491c923ae0ffc1fe8dd6a3af372c6e4c4071b91474603191cf23a20fec63451d59c0a101470e51d387f20ffc70751cf87fe473a8e8c06318d9473e1fe8e2ea39b083471e4ef1853a3bc28e5c8111e8947260348063186a30ec1fd8c38a38f31841fb8c54a38b17f435f51c3817e02bc17651398a52))) (q (q (ReplayFast.packedGroup 6 0x421c0c18f5a96772cec5ae9117167622543d48b46a22f2cec76a8b7296772cec982911726294c361628630a22f2c1498692db0a021a8c3fc86df222e2d7a8ebc60523ad4c5698293139daa2d82987c4a10ced4c169879304a623181495d530f8d0222543d492e1261e140434e87f30fe23be472990d116894c3e44a87a916014c1659d8ed5112a4b74982530d8d9e17ec35f930d1d414c1644a8b4b1d4205dc89487a70f6a4c1436785fb0d7e4c360da8f46a60b14fc58784fb0ada4bfe2388b74a5df038497752b381c22a8281ad28322511ea629f852d0d0213f481a87a9102e4a148944b3b912a4b7476a8b3b25654bf63fa92869677225496e8ed50cfa4bf459d92ff17724b6c576927314954bfe59d930d0fe64bfa97ec89525ba3b5498292db25f94c1644a92dd1daa19f429f930509f64c343f986a3257e4c1a986c7a7261744a4984c1771d414c1e5178ad5067e1fac729916d01c22a1a982cb0f1572284434084fd0bd60cfc89252b3a5c22c045638b4b144219e495953039df24c0672990d0a5ff1a8c5b952fd8cfa2c145658b61144a4ace19f92b2a5f7128473152f9864a0bd297bc7a50a110cce1998e809d7b150c9094b238d9a13bc27d8ebd16454bd6166897ca5e701440e252f1859a2602977cb8515ba4a7454752ed867a42ac19c52eb858e18c2974c2c323494b9e302868d0d853e263dd8f88a5cb117c21b50878bf6421a971c21125894b7629692dca5c32d1c2f58a20a5bf123472c4f7383823dcc0e252dd8a4e2d0296dcb5d0bd62892894c48d2251346e2c385851a35445e3029116a5b30b1495d52d7858a09ea3afc68d0ebd4b5627d8a76a5a70b0c1b64d1f8a022aea58dc45f0ab52c4668f8b11163512d629684b4a5a338bc69685671c654b2e9658d1aa59f0214015929896372dfc27a8b1a912b4af41e183bd077614dc0999011043e346c08988949d9714dc0938ecb22420712285c5270ada47ec28552cd8d721692965c0bf04d137de04280870675346e01a81832531345e68b8df70ad6346a68bc5650ac6345a6facd191bea159c6fd5011810a4042964c0c7016a0baa963c52714f94b16154826884330cdc10c8676a5870e7c21b52c18c0a2ff25b8cb710bd6179c51651d7a3ae1a8a868c57d0c1e434488652ada55a17ac2f38a60a57f2dcc2f58a2ea57b14dc09384c2a347468c36252bba1da3d1295cc60b0c5d4ade0f88338a56b150c27b8c0684ff1d343b5836d06ea0d140f98337038e0944045827ea56714048a052b18ed20dd28dcc4ef23714abe1d685a4a55b2f2c2f78a5ea55314b42938b8496e34aa45b852ab8a5e252a954c5ef14554a9e95385ef0bda294a953cbbf0be2297204bc04d012d4a9629f8f2ca54714bc293895ca543180432a41a78a5e069a916c53f24594a7e1a48f3aa53b14fc8b6529b8a4e2eca937d26f02060cf294cc33d06720acc13452978a4e2a7294ac52715954a4e29389289cbb397434e526d8bd249b2948c35d066d157e1a485610ad2157c1b791a11dad15861a486a123de1fc42b08e531dad4a3e2978946a51b14bc491528b8a661264944c05700a61302943c53f0f52205c83292859dca4a0e0bb905ca5030d24732527f8586399293ec60f0b8e3bec88651e98bd22d0a8a3c5fd23d143de2f490f721e11f161d99167228e1f1293dc48b173d3916722869ca4f30ecc585527789f60ecc25852758c1e1a2436152738d020cfc8235271867e20128bdc69722f549ae365926aa4df0cf491e8190a4db17ac503526b8b6e1aba934c5430d85499e3b287f0a40f15e43418e5e9ec33d8432e4f659eca19723d1c7b90f461e7c345848b0a86481a85bc543216d146628c8676a4cb433c3625263868a0cda930c6830d3d497e027809ca2f30eac8bc52558bd249522e3c57d0c1e171a92ec0f305cd496e15e846b0cb949661aa8338a4af2d942f88a2aa4ab17ac51352538a5a14bc4a05251809e026277bc1f91ded493e1a4836ea07717a456643718e4a1dc40fc8341067a0cdc0bb834520760dc404582bd052149362f48b68a497397435152498bd2251a923c1f91ebd491622a84610cb1490e253818f0a39490622a8436a373150c8dc90be974f13bc5d3523f86922a2291ec35f066d48ee19b81e9032148e638f8768a46f15ec2f492359d16164a919c15709c939163f987a71c8948c627b8b9ca45f03141b05063a0c615ba7d5c089097612f41cf8faaa45b150c5cc522b8d0240d2914c7d50f8243c2913c1131139220e0898882a44b07e48f7c34923dd473e34291cea2e303b403b511788e218ba83bc4a100693d7e7af869c8fdb1a341a486c48cbf1a1c34f41fd83fa03222e6c57d0d061fb490c450da0ee197c33085cd22e2143283bc7eb20ee1e9488b5223875a0e7c2d25221a426487e8378816a43b19d433884e2a437079c08381909d73391475c90bea4331fcc34f521782ee0ce290ac7e30c5d484e344860b0d8548369068b94a4231a4c271520f81e60bb257dcafb0c162bda906c60b1721482e6c18d030ace361a59ac6050c1e2cd2904c6050c1e2e4a588c4f70a022c4275bc48d22c61a0475b52078962133c1fa856ca40b00d4901c4a30ced48067298f3aa3ff14fc8e551fd9ca645b2882d105187547ee3d287b29d6f3adc34f44b589fa12d28fccfe102e542762f4857b2139) (ReplayFast.packedGroup 6 0x4c2629d924aa5d34ba47a28ad4a5d31fcc3d390651595480e61f8d89048e35520bfc17f037d36ae34b92028d1f124c2a5868e9a6336ac6ff83691a614b5629f8986a55314dc7248035023e12f2364c6c9221a14fc5da4ee78d2e3b9a68fd2d515212b1668f8ac509f62b8268fc4fd1a3d2ac63448ab0a54b36dc6c283691a1d4a6e03086f4a52f1a6433b41bd837a1afa942c53f15e149c690b8ad4a4db041433b48698d0221a2101c1e50ab507f610181fca49714d428d5237845e3aa2918c53f16c1024e04981c2a457129c28e521f855e0bb290bd21f17f948561a48e549fe70d5c7f9513b81260b7c14843cd8032009c0318069079a107a876c019004e018c03483cd08412aee79586c289f32aec27c8ad6a19b410c19b486182262182823c1870a413cb605980b106c132fe1ce83ec97670d241b64b998c0a43b43514b7f8f7e4852473d2f70fd521a6345868d1535158605a855c887312342498b7e84ff09fc434856111ce10e45d88ed517823a840bb8a931d922e8a21cc5370932061c81b852108be04cc21c48e790d23b5413f856117822e2c86687a91761158688b856111ce3b2413f8869219a4c52473c8e71d921582473c8e704fe21a48668cbf0bd603845cc8f2d176644ea65fca350f52291a5d9c6870cf2411c27e8349197d1586070856097333cb4977833f0f5228d22b0c8e704fe21a48668bb30d6a4a5c2938ae90ac22e625d9d0cd11ce09fc4348ea102ee2ecc90b926d0bd627d45208a470692439a90bce5917322b8c3308a94a39f13dc5bb513b95161ea454e4f2d95b61ea45744e598cf2473a5d9d2ef15262b8c19f8a4091cf09fc76a88691d42061c94d8bb302ee295c2f588e7067e19840708aac8cc314fc346916d0692205479687a70cc2396287dc6cf1d620e422b0c4f70ac110e629b8438a06b0d1490b850895cf152c5734f5b8d0e297a7a4c05707923cee019822897731234573c7f30fe21e9c72992850a112b9606e8f7a90231a044084a39a496164a4f2cf3b2456205a397c4f709fa28c2394c18720b21544976427f84fe1cbc51c9117206909fe09982f5065a09fc750817713ca2a4c29f80e11d922b944f8872914052b963408ae713922b9454b8afd867e4ba2573c5f121f5279613f8ea1030e19ec0708ec913ca292c5768aa1246217c419f85611e912ad62f4931e952713dc7ad49e59d92279452fc5e921f527963428687152509fe09982f5065a09fc29f8ed515ce2bf452f89e5067e0b0c8d280e115692b9e2938ed50ea63a840bb867b0af6164c91b87bd0f4a2b9a13fc1331d42061c76a90391772293c57887530a6e274c161827f0f8244ea573c53d1d922b9c19f8a44a0732bc419f8a4ea06b13f486687a9206a292c57685f1067e40e281ac5e909fa2b76340931e9473445c86693210e5e1a0433c9035170a2b7451c92a90a7e0cfc796834901c22a3a81ad32123b21cba65fc6810cf24a9433c8ad9247e4c8a397c72f1daa21a45b448e7a22e2bd23e1c74b0ed11cbe88b872e8f5b14fc2968e530f4a40d476b472f9daa1d4c070872e8ea717c42f48a5e8e5f4ca476a90cd0e5e293c50789fb06924c24995472f9daa4ca4866852d0cf61cbc5358ab5154a49c43d6930a8e5f14b433d872f15fa0d24992472fa19a14b433d8193265a0ce419b817704a21a3456a833f06921eec35b87d9197e3cb499588150ea61f0c04085490a8e239c3f6828104f6463c30980d100821cba996d0cd0a5a19ec1a28ea102ee4cac578833f246d4cae296853f22523d0c76b5329a22e3b5451e8ae1067e4c8433d90cd1712149c29f87bb102a45b40708a90a64f043c85f532595fa0cfc73282c313c948a691490f08ae70a542b9532394662b6419f8e65058626f2990c5f10bd228e298fc69d0fe64c763df913aa6371f1c39f8e38a1cf1a2c249854b21ce1b1a98cc7c121f93bee8788efb0d913ace3498eb2a54f0b343184a55a54e179c2f585e914a928fe29f8a3ea1e315ec2e44b1f962a42d458f4b1b8a6a061c82d8521256e2c6a745ce8b21e14c5e14087530f8d4c56296852717014c4e2be86910c064c1e11785aaa5df2ba419f8a46a5b70cfc73244a9806612a292bc7a50a79495692a9256a5b340341f852cf8cf648da965c4e709d2118c2ac52b38762421a939c0b50ab549c62f5927090d321a4866c1871d4140e633e852d22813d6e34290389a37031423f4b3b8586238e35b8e650ea60d14866827a919f0b0c71c48c9859a27f2446c5ef111922561a48e56911b182c96c487b89420f8c1d748699eb62cec44a92dd10d221ec68d88cf0f52238a43dcb7110f62e1452584fd111a445c576488d8cf23d24959487b96e219e43d48a39222e2b7419f87bb102a4bba434c89525ba3d6c11392cf16764c1c2d985fb1a363a84012802725960cdc1a2931325b6232434084fd10d21b3c82b90cb036a21ec17a86a106ee1fc432a8e53228521a6434867924e62232989c7a9113d4c1e44a92dd1eb62dc498393130c0a289496c89aea1d743ac31a5313970e293427e9313222e2bba989c67924e54c1e5b8889525ba3d6c3d491170a7e19e45a492c1102a2884563833f0f753d6e7ad9312a60b0b1c1628998a60718c43f193030fc13d6e7ad9117865a3cf27adc8951daa2d2c33e8ed5257e14fc29393069a374b3c1138d1b1d42)) (q (ReplayFast.packedGroup 6 0x3f3c3268639196641ac56a90a1085e37ac9188e0d1c5a369470d82c307ea26aa6f7c085010e0cf24d3c9a7078e0e7c835863915aa369c16189b89b5314b45a54d739ae636141378caa804f009c13f43ab811243d2013c1af00a20eac2fd85830b4a089c6d48fe320d6021c15a86010c3639541a283c70672009c0c080c9024a3b8a6d4c58322c932ce6598d991cc50eae2c185fb035e1afc31c85dd010e445c35187fd0ee2014413382271b1e0eac6cc8187006a0ce41a2924a875741ac9388d8f04ca41ac85080870b06398c21783ab0cee37ac6d480e10d3136a62c18c2b1b5137ae2ac859d256d36a627286211b520bcc0af81c69b1f060c08e81c49a633ed428f8d1b88b2156a68bc52d0ae933be2968ac6996704740c281c498cb06149154c4b893e45a2623c0c725d1311615482af0bb9269e2c185fb0d7e19343208879a2ca41aa3d6c22f15d506be0d781b1222e269a364c0b11a3519868c28f60835f03840d7450b80ae16920d7c6bb035e149413f85370a6a445c0288125037e02140bb818103064b4c2ac85830b8617ec80b8c4508fe02bc06580ed1e5a398c1c9850b0caa16948b2860107620e743308ac51ab2311c9918c4b1be20ffc4d546619a621eb43308c470d924c8c99746618d46395c90a87f1265a4b541618d9f0a8e21e2285c46b0c7641ac213850b158a2c4c62393331a3e2d8419f853f0cc2363c13b8cb28a171eb428586a318ca1fec3dc8cef0ad9142e5b0853f0a15319635187fd0ee2472c29f8c65144a0b0c4d74c6586da0cfc51247ad95aa1a8c3d687f0988b4b4c2ac85fb0cb2180430e8361188a032407a806b18ca2b1468b8d59912a29ba632cd590d46485c72b87f90fe24cb439e87ad06924b54161824e988b220c91381131cae0d2443846f581863c2a0d7d117035e0ab493d82e6835f445c29a827f0a6e0cdc043821105520b9c05780b525f6038419c8183006a39bc1c98eeb066e0aa417380f3019639dc2c185c30bf6311483586010c7a41d42d28677073a19fc34c84c5035e2b143ef9342835f1bd40d78c471a3a37e42b38dfe835f1a7490b87f1035e21e672a81dd010214fc216878d0f5a48541a588790dfd1bd670a8e111c5238946f98c651aca01840ee83fd0de931162c1842709d60e7c1d586770cfe31145898d17988e345a622cc451ab3311c6fa4c458d3a1fc43fa8c45250e1eb468cc34914f931166228d188deb0a8c37a4c459cae472c22985671bd6356462283a11bdd4bee2c185fb0042015c21a85a50c7a41aa974c0b505cd4b4e2fd861b248a41aa938c027018210d287ac39f00692c4e7a284fd0a021fd49438b129ab704fc005878480a3445c02841af88963842045c5c504a9014602892bd035e088c04541af835e269e9a28338811717ec028827f0b06087c4d3808b158a2c4411380450106356c9138c2b024a05b468f814d02920d249768035036e128435f8fcf0cee18e426f85dd066a345a6adc05104fe160c4d3808b158a2c44113808301363cd405780b1016a30ac79687290ab24d04537c50114dd30ae97d9168934f17ec2d282230b0609fa045c2230bf6014413f8583267605dc0c38183036e06bc0d986bf1f9e193431c85dd20d6094410a8335084e42842ce89a7008a022c56a80e1188e356c19f92710ed2205496990f5156230ac4d55271867e1d2c3d3827920ca0b0c4e94c4795aa0d2454349a784fe41ac850842705ea160c041808b0d461fcc3a593211cc60eac35187fd0ee21fcc3a587f50fe201140458c470f5a49c48e59287144a0cfc96990f51856269a3d6cac715961eb45315271869249c419f827905862612623c6770622311c974532190c24c84441933d867e4cf29a2c1e301c24bb297dcdab25f54cee19c8227013649ee0708f2ca4972184990888322d70cfc9694ab18d8e3b5c5585097987636141238d508ac302c42b050818c0217727aec14f1dce420479ec2b7047d37ee15d862882f3091c0bc4d8d88c60faa6adca3d13f64cac5274d2f899a4442695c4e51621311e17b8c471a5633be3608d2e988f356c6c68c471a321fdc6774d99886641aa695cd2b1bf60da46d24d958a7e2992615c56718560da46f58c4507f237ba615cc2b1b2a0fe46cc4b898a6a2e226d4cdb71bbe1b046f14b89894e06145c492e50a412e2629a924b0a3a10dc0c28e8e887310e493d8b889a5f34bc6d483691cad0e862d38d9a80a30e841dd85fb00a2020c111827f2242160c05780b1016a3cf421a85e104ce4aa279ec537030e126428e92ed22d6156a1d0d0970bf6088c13f858320d6186c2f085a11eba1aec1d08f3ca66b42d44d143a180a20bcc1e39097266a0144022839d074244847b990470162038c19a85590fbe4cec9688ac5268729bc9a0c3491a2d29be53784fd14ed4cee8418b1125a14cbe40a88170f321fd4351933aa65b4cbc35187f124e20d2450087ad140949c64f787a913e534c669892709ec3197499686549ebb4cd432e8f611eb94cfe0e686f8a67b0b0c13c533b93a62f944e25339823a00d299bc4fd1425450633c9140a66b014479a5333943e13ec51e533183de05ca2e6c6790b994cbe29f8a4ea65b116c23f532988b211fa992c6290cad4c8e6c88c4b048e3572990c113108d4c7e15c823e97db017c5f653158cca12c2985cdb50ad6341a5cfc543173d) (ReplayFast.packedGroup 6 0x18ac80d4d97a7a6444c0038d96a7a711442d3807f054a019402f83d90f023c9c3c18efd0dd6202c17b93d11e52057c6cd806f18ee320c01b81cb03a231d46468085020e435426f84d71d120e8c01a53d181aa4f3e0af8c76a79b13749e5c6c119194f260b08c7e9c0f169c1ca845107bd319e205918898a7319c62983fd1c0d319e1fa83f918cd4f1e27e8ada89ab135426d8216a78b158c68653c381aa07ea9e0ca0109fa283a9dfc4e10ced3e8e06c8fa326b51fa606687e88f234d6c2e287910f0e10aa9bdc1450219461e19e81e9066d2fa6653937b17d130268c38c08a77b175419e4cc58ab23d640644bf1998a2fc41238cc2988b17d4622861d0ca90a0e95b855a8343068414153bb867e0d0447e53b987fa0fd462a404b809601da9b9d1650789143e2879372a76f14c45a253b58112021c7ef48c789fa13dc46344f3891613cc25948a98a4e22a29d9c33126b143be2f790ee9f2b0cc435745e3817602e404480870bc5307660585c5183920264048f9522fd4ec630290f0a75f17f41e753ad823605240b853ab8a5e249272ece5d231d4a4e2979292a7534e9c12e8336a74f00d40c78338a74b160c018826120963f8c19e8461031e10d29d1c08701123f8a9d0c2f500a64e2a9cfc3430a5e1eea9cec5ed0c614e6e1bc8e72a1f317b487c53999f2e4b529cbc0df05a1138e1e884e2a72b1b84036408f81a6023c96a539381b240429c8c349271d3a2e2f48e8aa71f1a1c77151e1a3c22e3a58ad1e116294e3623d865c9e573b3c79591c0a71709841338228a60f1a44983535fa6be3bac32a50af864a42ba675cd5519d60bf46dd5181856e46029c4c25d06794e1e6d580349cdf119c73752b783d64ada9c2c979059a28ea770ca0923da28325fec6971dc11dde29f8bfc876b0e5c215877707693cd60278f34a707459c27f8e5ca70318142e445198a320cf27cdc00701b201c43758795088e3e6a9bfc53709814df604382b51e15454e22891528eeb00f41cb8775019a01c2715c45707dd385633e85310f7535966b28e150b4e38aa8a4d14901914dee1238c9ca6f30bcc1c8408d807202329bbc32d02e54dd607e813ea6e7117c8c153718a0606429b7c03900dd4db62f785ed142d4b0e22a92c28793007401883c8a6d70aac176536988ba0e941f853679f4e4d96190936380a60bd29b0d02f07b238f600780151c79400630591ed059a2064800881ca5a717dc969460d8c1a151c361535f8572090a9aecff3066e3c5c1c5535b888211da9acc6930d59279627b89e4a6ab4d5401a5357a3421fb2028c32300a23d729aac11905e94d4e09684bea6a304cc17a534f8d06183c361534d88be10d2927c341249d455e30590c126761efc1a287e322ad43fe767834521fd4d2e922861b0bb54d261a2822b06314d1e3e78818a68b10cc28d53438c02451a9a0c4a309d14cee87e91eca65f0c8417a48d78446235a2b9c6050d0215f47a28e57242e43c43f987f903ba3be43e786df0b5201842b94ef381be1114779438f85c21b3c1c7532d80ae0eaa7aec3231eb94c862fe9056a2bb13cc8ae86a29c4f112c22284531c4d4c3e2d38dcea5f7099412c827e9e37077c04280f11e353e6e06f8f9a9ef3016c7bc52e9889e46427cec0ed00c607c47ce52d588920e641eb5005880a40127e2c1db1f894b4e2c185dc984714cc61152b99aa20bf46db52a98dce01ba24ac0f9092a1342943cdbd0b4e36c293dc4270bb522660898898a3cf019c03291e6a4e3122c267524b87f2382a46ac5430a7e2352918c3bd210d48ae29684fd20c547be60685a7186946561a29044a2c317f436782e10ca945763f987992359444606b82d4a1ff0af41c550fd902a43d63df90fc8ae7182c34185e722c215f42e492b92576112c2d5820d0ae543c616285ef2575412e2fc904a8ae7037c2b948c5898a231427788d0834f0d040d34bf78d122fda875c4432329435e14d90d6a08f14d482350e98bd243c2854c40f21fd319629a8c64a10314cc854488180be220236bc05d0dad40860e790208eff01743bf5011880600f40374013a32a0ff474987ff0026000c8744fcf80fa44427dac0491dbd3d9633d87ba85bf0b7c16c80c89e9b43ac34f4f39859a3992785c0f11e713b8e7a6869e9cdf0abc8834e5583f214bc2b74e2d9eca194a714c4fd0a022c5a70dc53f1dad384606180c50c4938368d78c6c9bff19cc0864df98b0a0eec2d24df58d2e13a268fc45508fd29be5378d1e804f088c0134b9f8a7e2e7a6f9c1e3037d37ae01a81830671356625083ae962705240864ab18d2e4c3a0d7c33903c64bb2028c20f1dcd009e01381af00a204cc8398deb244e044c27b88988ecf13f444b4051804e06bc88b805116262b14999812501c2071c68f81f3069245743b38e5315621fb429d86011ab234ac850906b04fd35660af82f49627009c88b827f1e8a1fc47298ac51622160c589849f22d229bc8b6853b20b52c4e0708d590c0241ac2138b1289f313e427984ff1579220e0939090804f009c88b81af00a204cc0e388831bd706bc09990111bd636941e1821f255137ae6d284c1093a398a6d2c3bb09361302441c1f3110621849138113067e47bc0708870934f17ac568402784fe009c91389a69967094484049a79bde014488b81af145e089c6c785fb0d7e160c73189a70b4a)))) (q (q (q (ReplayFast.packedGroup 6 0x31ec1518c81066a00c40148023003a02a41528c91005e17542168c8d1f7e128c90284df021910b663c82a319020a5c63e80290152008c8858c7702ba159c64440a998f20a946488461190e1194642839908ce323414e8c7b052e31f41518c81015203dc19a8c750a0a45fc38d878d085a170c62f415d854a3244051845b02b910de23085d3086d029605281dd0eb20c2c640542b83b607446398e6718ed437602d844511024372a14c2a11919509e2e28c7aa84b111c228844d191232146438089100150860f3806ea837111c1538f28a82b017c63d807f0dc21e1463f93cf9902076463981cf279d4fee19a8c7aa193028c2394f578d82320273ac32718fd300e06a806e8543158c645408b8542022a3ffc7ff101b448c63c47ff8b4e4324648477f8efe0f5a11cd3eb18ee08c69fd8c8882f73bf432d40a384622f7405183f302f632240588c8b009610046414231814605ec64481e7880e322a051c17b1912028c2228c8d0ffe32142208c87074a111c64884eb0aa25042051c17b1912203463b80a3190207c460140a382f632244408231101a31dc0518f5718e5028ea0a8c7900be05ec6448881014607241518f290e620bf411c80110dad028e0bd8c891102505463c807d014631d40f381e903d631cc6408c8d1cea502286ecf291e2b1b94808480d82f63224440941518f207240f081df03c62034639488181b20374a0d42318ffe32141188bdd27e22202582c28504d122069f58c770ffe3214a0a8c79018a0fac1f790a1074e13146438081029a31cc4408c8103d207c463a8523191a14145824231a1ba505463c82a3046208b464094211e2943763ff8c85018a4374a0fcc83282f402464750dd82f63224a0a8c7900be072401e9011283e1b8411787070f0a01f40058c75027a079c6394fed80de001c1ec4fe987ea3fb23ffc17b19121ffc63981e118ee3d5e0f78c038ace3232406cc8118ea437415182fd282d1ffe645817b1912110ca0a8c7909961ffc63b93eb03be078c5ee8c751902036440647ff82f615ac644417b82f6323a399d3c917b905ee0bd8e4717b905eea0a8c7900be072464787331902078c0f681e903e231dc6398c7521ba323406a807d02f63fa46428f57284a3a4c3ff8c7f098a407c6018c7d19060a5c123803d0e2d50966478733190207c464681ed18e607a486e81e318ee03540bd8fe9190a3d5c63a807d282a31e402f81c9284a02aa7abc453089632447ab8c86a84b505463c80c3053a0a5ca134fe98e6632040f48c7500fa078c63b80d503e232340f68c73191e505463c81c90186113c2668bed1a5e31f414e942518f505ee1f98415081e320c642803d1fd205ea7abc3a523111cce3998c7303c231dc0f78c8d0aca322a399d41518f20bf40e487331eae050463a81eb1ed3323473ac4c919151ccea0a8c7905fa323c0e480c501861c3c7498efd2852091c63e8c7f1ed2193c73a828518ee31ec06a807f041a1ccc7388c90a853505463c82fd191e07240618f8d1dea035ca13cc7b18fa50961428f68a847190c24254219e0a01caa0fd41518f2017c0e4871700fa31d40f381e90e6a3202a0ec0db01ae506e63b93eb17b93c560f681e91e2a31caa0cc6c11921505e03e86d6a82b030c7a78242a8270a1417553958f0a00149ca541188ca0fc2a07c1ed02a950369e58c90a81711041cb842a88db11b40a0540983b2017417e8fd31e523cc4398801104713f4e005800d1fa5501e15b93e318f145f614982ab055a31e4640820d05fa08e4784917ca80b0ddc7395403898a13349f9540189ba32326add3ff191108f611e8c7e8f1f03b437d470b8f261e3c3858d5a9f1f189c31e8c8e81d7018c07580c8801f32349fb8c8d27a61de405080cb07ae003c0038c7f00de0c3c18586e518f2348c6404997839e0a643c2429f80fe0a7c79440a18142265c733c15f18fd057614b829d18fa3e3c63d40a1829e0574a008c890142320418a8e67190a11447ce82bb1921399e8068e66a803053c2218441190a4da46434997829e10fc0ba8311061632040508c8908864b6464240a198ee053c64580a101e603b463e8bdd02ea0da41878327065631e4123899f09ee265a050c14f0296019417b8c8b27922f740ba830f062231e40508c85201a3f5e7eb93ff881e323a050c0a1015210fc1ff844908a2321c648808901920ad41578c7b18fa08341238f0384663c0c03953fd98fe0c3c63c50db8746436a9fdc56b19154fe605980b50c4d4fde2638c8aa7eb0ddc63f53f382aa31ca9f8c413191d3e762278f9d19194fbe1c08c7e80e3036403853ed87f6322a3a4c30f18fd095615082550e9218628cdc2a923353c5678a8c74a39b01fc8e653eb82d231fa9f4ce47191d4f9e1238c8f17ba4f8c9f2ce4719114f8e9ed93e197ba31fc0b48c8b27bf15ac63b53dd8b4e1144793873107b200541c153db81be0a9412383fd22a54f666f78e849f3b11242218c87191202247ce53d780fe01f463d833518e91cd639a8c72a7ab1d6463f53d398fe46060b0901b97ba365e1ff8c8a8efb4ef46fd4759a79e072c0e881cf18ea323464090d502c2131426e8bdd191632141ff87591e4e1b943be4759a1aa135c26f87591b2e460463c4d97a1aa137419a8c7b190a05845ee8c8b07fe131404280651b2e32447428e7306c60ddc63e824705ae) (ReplayFast.packedGroup 6 0x113c2818c8d268215721c1c1d718f2042463981d3027e321405485a708a20e0c4048c7d283a1d5c3a08bdd05fa18946404809870604fc64281d718f2169c0848c73055231ec8be88038996322a1c1c13f190a075c63c85a7021231cc07b80230052028c1c180cb11020324644845908aa32344048c86870704fc642845103ae31e40848c7303a601f402e80a90dfa3bf44018c7d27ce1d5c1c1939517b9200e0848c7303ae31e43a08c7f05fa320440190c897d73df46434741827e1d046424803827e321422881d718f2169c0848c7303a601f405480f705ee1b5c3acc13f190a042463980f7004600a405180cb11020324644845908aa32348128c8683af00bc0eb8561a83a2fac63e41d782ee158401781d70e65158609f8c850212008c01480a3087e11442278c91191a0ae4064810d094e128c2b0474188a21cce0848c7300fa074c07b80a90dad1c5633a810c8c4b0ab41598c7d18f6507412391cc886f042463980230052028c312413f806210dc1f5813f1ab518967f880f319023e2c17e8c78827f00c421b83eb07e604246398023005222043128c8d0e2a2f7409f80a7039a076463b8c81221631f4647840b19064044375879508ee1c66315862d1fca32422eac03d1f4645d4643413f806210dc1f881090e2a2f7444084c518e603dc09f85d51d26111c3738c912022320c6338c8e8e2b00c421b8e9c8c4b2204018843707d6042463981db088a17549f88bdc8bab00c421b83eb07e60fc4262810918e602a407b813f0df23a4c00092a8886f042463980a901ee10fc231845d08ae32346438c8903b6020444086f9021231cc2318f68861f5074808941e86173c2432d42ef88c61194a06425388c611746468505190d075e17b824082c31c643b187470e2a1cc410682fd04a608cc1618f32821302a407b8031020e042463a807d0616075c1878c91055e0ae463e8c79283a017c0b08c85285a323421b8c8722fe112c788416186160c3c64882af18fa0ae463c85d500be041c63a82bb19020ad463d820d283a075c03e80a901ee31fc0b08bdd2302057c0398c770dc21ba41b487410e221e143ad82d704ae05f422482ee8bab091c399430f8baa0c2c1878c7d055631e402f810718ea075c03e80a90c4a1bdc9e48c7f27a22f722eac10718ea0c2c1878c7d055231ec1558c79041a075c06380a901ee00c43a1871304ae05f42e185c50a0610f4643430f8baa31e40178c7f061e09022eac30b016600742ea824727ce2f746428803191d1756a0e830b0baa323422987591b2e2f7274ed3f107d5365e3ab8c8501664fc437d4757a7c61d5a3acc1d700be041c63a807d01521bf477e8759190a4e541c1475983ae017c0838c7500fa02a479486e50616031c018814900e60fcc1f445d58062175422384511912321426e8fd68bab50742ea4757a7ca323a2eac1d700be041c63a807d01523ca418580c70062175464293d327b9075e18580c70166041c63a80a90062008c014809f03ae072c0ea8c8d18ee320474293eb22160adc6488bdd18fa31e412385d5190a10b66cb91528617041c63a80310eb20c2c642842d03ae32342eac4dd07e110b61858c850eae321c3ac810718ea01f4054803126d20fac6478e9d2012103c2098c8d1906322486e8bdc86171754648830b0052008c05187590192032c2168c79020e31d405485a708a24ef463b81cb26c14ef606593eb060e4fb48a98bdc8eaf1754648844d0052008c05187590192032c2168c7900be041c63a807d015203dc3ab8c85277a3a749df8c8ca77b1754648844d0052008c05187590192032c2168c79020e31d405480f727c2156c64647578baa32442168c790b4e50ba2eac107021250c42ea93bd0ced17563ac86270c56028c08385d5190250c4a198c87061600a401180c9019631d405480f7062a0d841b18eb118fa0b5c3ab871322fe323426f8fbea867175c19e54318eb217546fd8c80a85f0c2c014802301461d6406480cb085a31e40838c75015211249b081cb18ee4fac18393ed0da62f729b0d3d326c14f8602f807d277d0c2e014802301461d6406485d5190210b463c8031191e4f8464283eb08262f74123830aa7c300a401180a30eb203242ea8c81085a31e49f08c9127ce0c2e63e8c7f06160ddc79653e1885a31e43ac8c8f0c4e18f431d8c7d1912091c9f0501f861631fa3acc107203e1d6419e53bf83ae02ac386917ea03f10b463c810718ea0424440871b1912324422b845908aa32146468523190e169c2828c8b098e05245cd4b0598fe407c6474759887e175464080a9160a31fc1858758960b10fc05a85d5190210b463c805f020e31d403e80a901561bf4794870d1dfa1ec479393bf192250bc22e8455190a32242d39431002a0e0c9f38c7d160a170c30c862b27ea0bb2582c02f160950c621f93ed07b150be0838c7500fa02a421f842d18f2017c055870d277e32447948f2701ee321c8bf8c8d08c632142d3839927a60f629dfc0f708ce11841718c8c886f504421b93bea85b1374a08471b804600a405180cb1102032422d8c888c4b041c2298451089a32346428c871d3a4da22eac10720b910b63a4842c815302a414985d3805e08fa216c02f04890b8e8bf8c8681530a4c0118029005e028c63c82a5052e0a746488c7d18f602a4216826905c61892216cc79053a)) (q (ReplayFast.packedGroup 6 0x137426a8c73061e1b843838241047e0bdc15b814103b232020ebcc8b080e22040198393074a321c2208215263e31ec648862d0f2104e6123941d1ed5005e641803d080e11ac123806b0e323e8c6438017084a428200bc6e90eb61b843838407048e0a5ca0e80a308ba4da480484c51906158c64684dd18e60584640871905ae0d8c00b81391fea050209cc1d30baa31d200bc03d0dc23c4c3718407048e0a5ca0e805b05660aec63d8c9100fe3bd422387851f3604e400b416198e6076439a414398f6073c14f41098212323c22d863b1f7504266458c8f18fe042463e816127d22f740a18c77283a116c23581d700e61ba43ad826d23b6116c0518def019109b63008bcd05760ad46408c7b1f7a204c138826d0ad244d20b0c45b0146058463c824727d22f720a1c45b01464fac0788bdd0286091c63c8161857245ba0a1cc8b283a18ec22d814305c631ec370816118f20ae488e42e3a7d62f7422d807303af10141ff8c8302f7402464241619e263bd40af8c7305fa320415d86230b863dfa0a1d3eb17ba03c431d845b0146021c15a937d1f5201a40898c73190a322c26580731f2e4b547e38c86827f0e746334109991e18ec22d8e7081d74fbc63b40a983a2443a04fc13702d9008e018813f190a058463a8023087e113c22481d71919008e0b08c75021231cc05480f7004600a405182e3191a158404f80eb19220e0c23380c9028632241838fad18ee1c0c63e414382f6050c63b417b82f6027c1718c8d061604fc64293eb27da2f741ef84378f061bac03943df827e32149f680eb19220b8c646856108ce058463a803125aa075e1ef8c8682f703ac648855d18f20b8c64680230052050c63b93eb1cde2f741238c7c8287027c0758c9107060b8c646830b0ac2042463980a901ee4cfa075c2e3191a027c185856102c231d409f8c85021231cc05480f7004600a4051814318fa3eb4644817b18ee07340098bdd01d6117c64380810df105ee04f82e3191a008c0b08c75028631f47d68c890ac20424639855d18f20c2c054813f190a169ca048c810052441c1be80ef27da117c62382ed2226321c31587810f620a14a138618828704fc642855d18f2169c1718c8d013e0c2c2b0810918e602a4011802927ce075c0e68c7727d6409c5ee93db1911027e2b0855d18f204fc642810918e602a4239809f0ba632442d3940919020ab41598c7d18f64f9ca038ef119121cdc3c191151c0e321c7348c82813f031c2b0855d18f20b8c646813f190a042463980f7013e2204a0e8c8918fa10dc15782a90286324463d870f0b4e05ea2e9c5610aba31e40848c73015203dc15d82b5190231ec0ec82fd1f3111ce2b0855d18f20b8c646816118ea042463980a901ee145c643808108e6174c64882bb190207647c245d388e6058463a82e3191a145c64385030ac2157463c813f190a042463980a90b4e502488c8c810b8a0acc63d4473818e15841718c8d021231cc07b809f110250746448c7d086e0abc1548143192231ec384878708e5158609f8c850212200c639455d8ba60b8c64682b118f60ae4648807f01520aac63e941d021231cc02e82b71902076437f878d08e6031c07b80a31f261be2239c16118ea04fc64285030a2e203c643443d88be0f7e28b84348617008c01480a301962204064845919110b8e1718c7906160adc2e9430b85c631e40178561190204fc64280f7021231cc18581db099a02a4798838328310c2e1718c7905ee00bc12042e3821231cc17182fd087a3202171c2e318fa04fc64283df1922169c185810918e6076c26680a901ee1d647e98f30887b0b8c63e813f190a0f7c64885a70616028c17b847318fd0c2e09f8c85021231cc07b82a9055a31ec64082fd06163f121efc2e318fa042463981db027e321426680a901ee0abc38d86f90707058463a803107050b8e0848c7303b604fc64284cd015203dca0e82e317ba4fac63b86f900fe31ec0b08c75027e32140848c7301ee0cd464082fd0cce3f12171d41d021231cc0ed813f190a13340b08c75015200c412381d70b4e3244171838380fe020463d8c8708c2175c0c7843c85c7042463980a903b604fc64284cd01ee1be20ebd02f1c7a0f7a0b0c161070632440eb8c79021231cc0e9807d027e321405480f7004600a405182af0e360b8c06480f31912110c63f8d2f0dae323417b82fd280a3202171c3831922042463981d300fa04fc642805d015210fc230846708b61bfc6438c8d19121e0c1714161870632440848c7303a601f409f8c8500ba02a463e941d0c4a1bfc3c1816108c2119c22d8c87191a3224171c399099a4fb41eb416182ee0cf40848c73014605dc6ff8383192231f40b0855d03ae31e417e8c810e6632340148023019250740e980a900fa017431286f70e2603dc8c285d705c51cce014802300620074017877d240a3efa312cc7d02c20e0c6488177027e32140118029014610fc22480c9190e50cc8c2455d98fa05840eb8c79027e32140848c73004600a4051855d1902189421f84431f3a03241838bdd0fee31da312cc7d283a1cca2aec161283a075c63c8733027e32140848c73004600a4051843f0886032464480ed060e2f748d48c7682c350741c18c9103ae31e408481771bfe31cc0e9813f190a02a407b80a3018e0aec15a8c8118f60bf40b0873302fa) (ReplayFast.packedGroup 6 0x1946398241103e0572120c1d9048232020a1c0eb18f208e45ee808b048e0a5c1fe93db19220f440eb820d028632046fd81390b861d1412b42418046028c0e981db039a31d46468c771fca18e431b86bf036208fe288819082bb016c7b6414381d631e4106807f088608e45ee83fd01160a5c123941d00b63db4221823917ba0ff404580eb18f20a5c123941d1e060764639808b01d631e414b941d05ee4f52075d11d056e0ac419b40a5814a31fa045cc7d101a050c6448c7d01d601a4051808b02ba111c2208c91190e0abc04480c882bb31fc63e8c8f02ba324419682d882bb31f411f815d18f60a740a18c89110208e45ee805b048201fc79487310cb60bdc04580eb00d2008c0518271190e022406482ad19020bf463993cd02a909c60ae8c7b053a050c644888104722f7402d824100fe1bf43a3820d04ab171412b42418116057463d820d18fe31f40758069047e323c05180a7279e0ab41bb80c905b20bb41738089192218ac1358c870b8a0952045c15d18f6083414e823917ba31fc0a18c89110231f4075823f00b6031c21f846308ba11946468c871922022c052c0a503b631ca045c5c500fe1bfc37e87db0e8e1864045862b04d60baa0aecc7f0286322463e80eb00d2028c78b919b08c60e041208c8c828731f464790a901d708fc6478c8502ba09c4084864f1922050c240841519060e5411c8bdd082a320c01e83f308a20f643c186eb01d5050e64782710c9e050c9b58c788287323c138864f02ba321411c8bdd1f22320c1fc8c85191e0574138864f1f22320c1ca81091922114411f823917ba016c1ec8f27160a0a7c1768c8118ee0aa406a8142853f3214138810919221144647864f02ba08fc5828c7f1902121420a815f1916320c63984cb072a0bf40ec846c84e30574642823f04722f740518c8911020ff4221829f190e3df47938793054231ec0438f171f1631e413883df0c5611da138c06518e608e45ee82710db20a8c1874271839a076413842a1990a08fc11c8bdd19120a7c6438f7d0f023bf4221888105420aac63c829d0cb60e6436c82f727aa31ca155c2a104a2057405180670556432c8a442a1853e321c6428c8902ba028c1508c79055645ba150c23f04722f747be877b0e86323c106829d0db20b6463f8c91279e022c1568f66853f3214644844304722f741fe888102ba08fc647805b0046028c0448f8b18f20a8418583df18f60bb416c8c7f055a324464093cf053e3c9c39883dd1016131417b82fd27e50f7e05191c31e2d0c2e0ae80a301123e2c63c8c85047e0c2c64882af0192019463983991ec631ea1ccc44304722f74440805b18fe0ddc64093cf05fa0e0e14f87310cb50c2e221823917ba0ff4440823f00b60a9463f838106ee31dc64081cf05c631eca0a829f1e4e3fb2171c2a928250a866428c8f1912191c32686bf04722f741508c8d0886220411f850f1b36320a0aecc85047e323c063815d1ee20bb4644862b05c6321c22f942885c708e45ee83fd11023df4793879326b5057621f823f04722f748918c7927de31dc06a815d19120b8c648846708c20c2c6468c871e4e0204691830fa7ea32020aec23917ba4fbc63b80d5087e031c06080bb00b6008c05181091f3e11540ae8c91191a321c0e880811e523c9c88a8e7528050c2e11c8bdd021211845f58c8885c708e45ee82a518fe0e041bb8c771902073c36c8c8708be4f2a15cc4031f460e5c03886030dc21dcc215427184e2320211fd12318f2323c11f82d91922169c642830f047e466c4408c8f047e0b64648912318f2169c64282b92142321c11c8bdd18f60b8c641839d1b1a50a2171c5c5089a00f42018397076a1e442c78fda85730fcc8918c79191e08fc16c8c91054a103c2058c8919060b8c15c42d98c7a487a15cc0a300d23c5c63d823917ba00f46448881224631e422382b901120324156941500dd0ae66448447110208e45ee8c87072e17142158f150f1108fe8918c79191e08e45ee80a3057218f432782dd1922322415285a7190a01a411f840b1916320c01e82e31e2e0b641be93de85c7118c22e8c8d190e02041c1423f814608fc23182e28573448c63c8c8f04722f7415c8ffd05d632440638293055a0aa42d38c7b190a4024641803d05b216ec1f590a11fc60e4c643830b061f42a4644430b889a08e45ee888108062ccc3c842d9991e08e45ee83f3081e32244408447282a03ae60180ea8573448c63c8c8f04722f7402d80a305b20ae4644888106160c3c64280690816320c01e828518f601fc14e820d0706323423180c9010a00b40448c7507e2321c26e8441072e236463943838816320c11c8bdd28564372187d12318f20b6415c8c8904d6169c22187ff19220c3c1428c7a861f3234440823917ba016c03f829d041a4fd464081dd0c3e1bf42e18f068617448c63c82d9191e16ec1858c850b4e32441428e710c3e11847f1430b814608fc23182e308ca3242171cc8d27ea3d5a11fc069047e032215ccc8f0146042464885a7190a115c400840f047f00b41f54217842e08fa138c37d18ed09b6a008c72847308e464742418ace31da11cce470471075e6428c79052e0184440843f27c632442308467190e3234040839927da075c7948f2727ee0f5a0ebc1d118ee4fac9fb8bdd086e4b520a0d12308c631f40eb83f1098a))) (q (q (ReplayFast.packedGroup 6 0x2d411c8bdd05ee005463c8007088e11046488c87074a323c63383f1190613148c99010800f003c639800d04722f74644830701e631dc3fb8c7c800b000c642823917ba11140a08c8c8007003c639800d0472110c183809e8003002c000823d18f10006001800b001e31cc00680cb04722f7402d8bcd000e31f400b836300021b8437386e900461cb43ad8c7705a20b5c0e693c30bde1e14297834300fa06aa000c003001a032c11c8bdd00da0044000800480470de463f4017800e31f4001800b001e31cc006823917ba4f5c00281d303b6073463a8c8d18ee0c1c00886e11e26005c64293db192239cc17b8ef527f5005e006800f18e6073463b830703b632340e98c750006002c05a80af015a08e45ee80232052005c0388c830e321752038c057073a00d474484db1f81005e006800f18e6073463b83070472079c5ee4011801a003c63981cd18ee0c1c0658239002e2f72002c00718fa000c0078c73001a032c05a823917ba016c3c28f290e2e2fb43708731000a1314039823507e60f541f78c84800f000c00593d7001e31cc00680ef18ee07340798c89019608e45ee805b0f0a04e2001c00b001e31cc00680cb016a08e45ee805b048e31f464780f301de322463b81cd27ae1e1479486e11e4e40440088c83000e000c36b86f9045e13143f78c85073a3f52008c00d019608e4a108bdc8017003c639800d019602d411c8bdd00b632040ec801118fa03cc644807118f20bf40058c8e8023004411c8bdd0212091c050820f18f1042600680cb04722f740078c73190207640388f8d18f101c6008807081430034059823917ba091c1228c7880230044045cc79002b0034059911c80230bdc0078c731902076400680cb016a08e45ee805b1f1a091c6478c7d01e63224005c00b0f0a1b5c3708003202201bc64183fd02f5002e00680f31912003c63980cb04722f7403f800b18f604f46218e9319061b9c808400f801a003c0778c7701e608c2007c00f0022321426e8c8d191600542b18c88802b003c0088c8509ba3234645800d01e2159463b401198fa022c63c829704722f74123800f098a028437087791e260424008815d046a00541ed40118472004400641098472406a050c23917ba31f40458c79048e003406593d300e5022e007814f00e300340598242801f008c051815527fa022c63e8071190a008c0518155001a032c05a823917ba091c050815d19120ff403986e10ab6003a050c08b18fa0a5c11c8bdd048e01c4642802301460554050800d01964f4c369408b8046028c0aa808b203e3202045c00d00e2321401180a302aa028417b80b50166022c63c81090b4e3e3c6484109801a032c11c8bdd01de31dc0e7805b1b36320c6478c43070631ea045c02301461d240aa40718046028c0aa800d016a08e403883070115029627b84fd15ad01c6052807118f9029611c80230146055400680b501de022e0ba831125b101c611c846b001a0af4008ce6701e90036045941d02863214084800d0022118c0528c8c8023050c642823917ba022c0758c79048e00340be8c7303b2320405181d318ea021403481db191a3a1464881d7191218b486f8c7b039a004414b941d00e21b843748f130eb63bd486b82d3027631fc19f938f06622d5a0bec01103ae32240848143190a01a404580eb18f20a5c11c8bdd048e008c051815505ee01c43708f131dea08cc11b8c7b000a021c9b48fc10192321c64182b505723242038c01103ae32240a18c8504722f7404580eb18f2091ca0e807100e6320c1f9839d07d104e637080179f96322a008c011190200340eb8c890286321411c8bdd011603ac63c8247283a04e463981db191a322c2038073191e402400b413983ae32240a18c8509ba50a2008c00d028632140ec81dd04d900360eb8c890212050c6428069011603ac63c829704722f74123941d0146090463d80870022320c01e840300e23de437086e901020034789875b190e08cc22e90df0192320415a8c910692435a008c1090286321404580eb18f20a5c11c8bdd283a016c1ce80111e52050c6428081190e1174a0b40118286321409c83eb0e6208e45ee805b0116507408480eb18f20a5c0a18c8508ba321c04086f70e26091c2318c8d221e1d540eb8c8908ca324431682d706c6031c1208c7b01460954640836105ee0cd41198c750022094c0be425582860bbc642424183ae32240848143190a022c0758c79052e08e45ee8247283a016c03f820d223e3ca43a386e500e2320c1ce8139214246246438255192104e611c8bdd011603ac63c83f3027101c601e840300e1075e0eb81431fa232120ebc14327fe3212084c143190a042464482411922113464393ff214104260eb8c8d011603ac63c8297283a08e45ee8247021205846408143190a01a422384411922321c0448e848483075c646808b01d631e414b941d04722f74123810902c232040a18c8500d24f620ebc08b01d631e414b941d04722f74123810902c232040a18c8500d2028c2228453089632246488c8705763c72084c143190a008c05180a102aa1374646844508a60424644415d8b4e04220a1c14319120574084c1091921057611c8bdd011603ac63c8297048e5074216414387a2022c0758c79052e08e45ee8247283a028c9ed81d707fa110c6488c8f028631ec04382b50192) (ReplayFast.packedGroup 6 0xb0c1668a608fef19ec33e8b8e8fdf392426047e595624e1a3f0c4cb099236723edc6c11b0d1f360ac8f4e8f63131c67147a38cee1e4e25384a5006918b66f1862d1b09023e01f819b011d1e4679e83dc8f1b279c4c182c7133d1e266998d270b4e34023c3c01108c2412a3c0ce4f175a13bc5cb477f8a862e923becac303f224f23bdc5f90b16097c2ee475b84c23eca3acc5b526b11d5e0c78753894e04323a4c5d3205a40523a3cb09168a0ecc5b147419f620e44104800a8e6f1cdc3a08d288e87017402f8cd88e83158c96847378aca4b4239acde9261e3552399cb4b0a62253a398ce1f1ad91bd66bc8cb704de368a0f0c0c3016207b40f0900b0de91b660719250852b01fc14a8f288bff17fc2d986d9043a457a38dc1a70a5e412238ccb690be228ba38bc75314ae17ac5e047138cf63a2a242c45b09091c3e07486fa8c674184319470989fa2492382c46108691c0e47b82cd12dd1bde410836e8db31b642d246e98bd2477a36cc22520a51b5e0668fd88da714bc77b466783f2493a32dce532219193629693aa8c8f26c42f689b68c7314ec4084637955617a455944cf8bea50442ed44938926152c267412b823604ac01a44f18bde4baa1c0c0f107010b4634482d087bf13c41ef46338a5a49da312c68b24d1188e2f393808c3317d49a544d1805e13422eac52f20790b6607982d8827b0cac09e45d388863fa22b4c2871db11586066936e8abb131c97445118a6641420b0c1ad02c1143e2fb8ffe89c7018c7da44db8bd23bea26ac0db2041134600e8b88896317a491444958a5244a2244c5431639121e2b18db48903176c2f08465217511de0298ede83a7074c9ba408d84de0232239c1e921bd08fe0f58103036a08fa15ac2b50bae410a236c6730639022e0458c5307fe0fec1fb8c508117022c23684050802316a236ce01080e3132045c08b1c05112e09690728883122433a92b3096110de2fe900e885b1b3c17285fb0b664e32215c53b20c506562438bee8087122c34284fd0a5a1a7491587f30fe21fec3cc87a10f7213cc8d684d1092a15b402181cd02220374382819487bf14b43d1431183f20c421dfc12b077e12fa1eec215066d0f6e335830287b319f482f439b876e12ea1ccc77117650e562bc930687070d0c2f786d48703116c005437b86823ce218dc3410da90c468b691a1249d022e0458e1681431b3c050430f8bde4b5a185c5e717310c1e6bb8cb104de362a177c2ef1792183c5e542ef8c0a182c5e342d988b6508a169c32326c64d52168c57d22a90ae60e881cf102105061628140856f14d40c38f72856317b43028b7f231d0abe2f085db056a189a155d30b1b6d085e18d831d056e085a150c72b066e0cf415b81e906c1076615081d905a20b4c27782af055628542da8a4085570ac41578ec10556014415c89eb0692400450c42b98b6a294416c89f4855f0cc41778f1f0d9a0aac2f6852d0cfa0abc15c83411daa2422157c0510bda0abc1a090fd19923b5447c42ef8bda13bc521860b0c6243d43f142b185622602155c2ab14110b661a4900085a70b440ec82a1142616d451a8a370af217b4344860b21fa18c493492130fca28c429d853f0f9a1a4c51991c9093e138a168ca2f09fa288215cd0990f7615ac95841d983b20a8415c84fd145d0abe305852d0cfa0aba15cc4ef0572285452185b5148225ec1668a03065227c41178bf685733b0415c92f114110ae615582cd05610abe3dd9135102a0aba158c9750b6a25fc2f6860b21ea1f8c40a862f055f158c90942ab9d8218ac4fe85b5140e25cc2f685790662182c87e8ee124260d142b190710c5e27a43f287cd260d0766150862b142625e49c282cf058228040ec85b5146a28dc7608a3121fa3af20ecc2a1147a28dc341869f0fe21d7472987f90f9e1cbc27b897900a227bc11782ab0c0216bc2d5866b07360c1418181d90c1a1dfa155ca3712f20bdc1179017065a42f2150c62b07e613ec28084f5266628c47608a01270a13ec28083f3266613d45188471066228dc7608a010d12182c31987e11ca61b143f6834520e227ba14fc4ef216d09c62bb866322861772136c4f717dd09567098fde84a71b3c85340138886004a120c6cd216508f64d88c59135908e698a869c846f1814874423589d6107c119c455086908c62078fd083cf070c02681c083bf014c02781c483af32e47178e0f200e31b2082c10520ed06ae7d28dfb066d05f62fc90b082f7040c0c841618206077c0c8415d894e1294731414f8ade47ec2834143805e007411441418bde182c624902a827b1a54356413b8d9e17f4170865c827318747f5411d864641c2084c3231dcd029e2a18b9a81474c7c2ee40a185c20e2a045cc5308063172039c3bd097e19d484340718c024b4a011c49315cd005e1a4916a802b007408e8f72802317e413085e0801f0c341bd8360801b11140ee878480170aec88440078d76071a002c1e91be5000e30f862708c21782000c001002a31e414b82a505460a7463e8c91190231ec6478c7f06ee18f414282e88003003c00680cb04722f740008003000e002c1838445088e00146468c9118f2058463f939b1901001e0038c7d04722f74123808a8017003c6398239013d001e000800d016a02cc05194251922323c31e8e70800700040018c85014e003c639800d0196)) (q (ReplayFast.packedGroup 6 0x394c6648b270d0e0d243f88e531d9e17b43f686010ffa1dc43f987bf1bde2b9c5d9884b059a14a44d14ae7867e28441108a31162e49e42cb4a31a0da060c1c249a994da2afc1a48b2f135240045954a1ba0ce01a497681f1017a09fa034c18720ce01a40f892ec942b10cc2ed44898a7e1222175c2eb26da2cba49ac3c5075d0c7e90d831e924319ec7ba48d9886e236246dc52f1e95236629b8b1c91ab0c8c76147c98f7a1f2487448d1870e12f2466c52f12691306260849d0936088410d8034918b02cc73c46f3995e00e406686f29183050c0c844b7a0560b0c98d4019803212da3f7c0190fdd228e00c88d89007006440147a380321e8a3c9c0190f251f9600c87e48e8300643a04477803211da095c019025517fe00c85fe89030064240438180320e02239c01908e50b4e00c82d284ab006412a415d80320572082c019020904e600c8138913f006478e489d8032436a44dc0192659002e00c800a913300649d4489780324e9a43bc01920a521d600c8cc490e3006490242df80320b7a42dc0191e15214e00c8f1a909f00649ae484180324d52412c0191cdd208e00c8dea83fb00640fe43ab80320eaa3e9c01918551ede00c8ff28ecf006487d474980323eaa378c01922bd1a9e00c87d28cdb006478b46398032441a254c01921bd124600c910a891f0064742446d80323ac2215c0191c750f3600c8e62819300640644035803200d21c3c0191c910e16038904a86074eec490834313f90bae2f885ed14390a3e2f88a1084db14c449a42398be217a450d416b89fa08e2097c02f0951044e0a4875681834a2c099908d056d02f629a8019030e02f482d812f142902fe00c8793268a00d205ec18703be41b47b940af8cee01c600c8e1280d30884032406784a201c2032c0192116416c12e879280c713343a44025803204bc99c4019803223342a180bd00323b044514019803202f40328063004a019c429868509ee1a743f9879900d208140b5810f024e42fc4274069804a019c00c885309ee1a1434e87f30f3201a4087812d104901a605e832d0d4d019e05e832d146200644278025003201a403284fd0a5a019c71b84e503e610aa033cb7f0d0e210202ccdcb1aa2169c6f1402590b6006600c9227004a006405e806500c60164462826d112e1fcc296848b0f3212cc087832d02e1016600c8899004a006405e806900ce0194089876700b221c419391e708da420c1a2863880b31d9c05e832d0d421fc43ae87f90f9e1fcc3cc8687112e14b4089882300d2019402c8f3f096619a43368491091e02bc29d8ead24562044603844701ba0d3c1a8941b0df23c9c1eb8ce2815f1a1c0898067113608bc98383031aa5009676280bc8033230405e832d15ce006427e889e803302f419686a7021e018c032817303e62b9c00c852500d2019c0128b7f23ce465c1a2837d0cfe480c057869d0ff61ee42ba846b083e16841e640af91a242d446d4025918202f419686a7021e018c032817303e62b9c00c852500d20094272853b0ade1edc3fa86a120aa21d2012c6f103e602f4034806700ca018c84b8dcb1aa2339c1be8db720c60bf42668876803323545738b89015e02f4060806900ce018c00c8025017e1b3c1c3838524060a3c11485a10906107a147c0bd017e1b3c11180c1015e0a3a05fc0bd065a02bc060806700c6006401286bf017e480c2cf8229238a0a3e24183cc817f02fc057828f113a0baa171c2e3066d05ae196816a971302f4032806326ed2dfe05e806700ca0c9c2368b7e8ebf08bc3af4b1da14e09fa181c6c10605235619680bc913b17ec5c4864521d9221e166939c90c314cc84448478a0610d2418c5f90d7d02f658e8323163a044c41880bd0662227205ec831017a044c43886870d3e1fe439e82bd0226211c71c889a817b044c4188871017a044c423888710c20b0c19f88bd8d0e0e6634f83990ff902f60898831108e1a6c05e8873844616f205ec11310e2221c05f80bd00ce018c1b08349264520c658e833111822c74179883110e6227c8488be311aa22f20cac4f7032922f634388870d3e47f43f8484b8d0e3d2a418c87310622eb4425868709fa1a743fd87b90a5a0494255806500c605b40f9857508d62e22425cbc1117a221c166884a978320c4439806500c604945e0816d110e07cc5e3c349053d2f068d8887310622f0406080bd00d2019446d84e50e5215625e0c8870d0e2f040f984fd0d3a1ff43b8834906e52f0609291dc97330bcc0b648b19e0a074a418c8b110e620c45d6888700ce39fc42584fd03f22e625d6d1b111812e6e3fe87710ccd2e661178cfe971301a403184230b660f325bfc06900ca37d258ec0bd015e38dc353812504152c1695c8ce695cf04b4353482590a62094427853109e52ace2f4931c948704b48484a31825a2f8a049c207012528563c98a1384ce0cf24f8c05525e5279e24c810a8de31a14343887683330664634924b1c311a9e03186f0833306649dc8c608c0f16d41de86a70d721aec856446f8c0e11bc317497b8a6e130a4bcc6710ce63aaa25bd26d096e11da4bac04700ed25ce2e28d8091b302148f54881910232a406f8ca0910303440698d82903f2c446f04813888e114c2268e22901f143c9c5480d9c1e38741fa8e2e901701ec0408c9290133444656819719f5200e8df87e48fff) (ReplayFast.packedGroup 6 0x1e843f9879909f2356c2f48abf15b63a9c2a1927107ea3ab225fc687093a11bc096892b1c8212fc559492ba52621841d890f712552ace81d8d5a897f2b343598adc893b2acc237849d097d2cbe1118d6c897f1934343869f0fe2394c3f98ef904462fac7a586b30b991276559812d077a088c25f918d093a0f3405b8b2e9b370974332c33d230e05ea27cc4f90cca2b32559c6870d3e1fcc5598acc92f7088c5f5446f88de24f6111827e8ccb2b1c3328ab888df11bc05281931b2e2b6c0218ae28c6b13cc564446f8d0e11bc7208635243111be2378609024e14dc6d286870d3624f48929295226e134249ecbeb119a222c49e4635a57a0ec43df918f0c6911be343812712f60ec472e846f0c6b310c566446f8d361824013846e8c13365c566446f8d0e1a743fd87b90ff21b7c35a86b303262ae44448ac9110a2b4c23784711dd218bc31a85750a8a18247864d978d0e2ad24f1c0531859275e4eb85ed13c520f681f883c85a308bc1684d8d8262047c43b493d8a6e009c2ff83bd043a089449e4d0d848e35ea5f5c5eb13fd23362f38ad28b9b4344496457d8d0e23346868bea85f7122c34382fa89a717ac4f643d586820cfc48042fb8afa17341ea85ad05f6134a501c341067e23e2493ca03124e36162f5939e978b149c4a24a59978a0b1c52c4041819a010204ec69b013928c66f78a30817b452c05e44938d16124a046c0cd0119004e06a8012990744f464149798a6a4212405c5b512f11fde03e880a8e1719e43fb43718a5e0dc20a7c527029d017602e870a909f37bc4274041808240124cbc0db132d225e6fb889695530a948a9495192a24cca44ccdf7113118de31b85ed0bce2aa251acdc71b9e0fd46ed49518a024cda3e2c4fd09ee2542332c6b5270619943e249e9946a0cfc56d491192220d0c4f44d7794020d0c4924d6d925e248c1a189fe925f0cfc1a088fe9217242c5058343125d242e19f83411215356e892884b1c7d2a265798b8d05d6259a48bc9170a6214a448c4917951214ac48b492b8a5e24aa52ec6050fc6205487f8630898709bc3f444bba1021494454849b8976130c24d812a8047008c1a2906715b1019629a919f210a07cc04a856f0a7601924b6c96d06862972699ca350686254a697d139212603ec24a4d29959a0d044a346258c0a1892693c52d135934363079214992b05cc64a940e98f331e44a34d09a76e2522680c94b0a622d1a4a6c94d16912a563428687152932560ba810102e512f66888d0d192a3424685806319a50e6e1c384bd073604aa67fc337230e0d82553c683154d2dee27e84f716f533ee95b92ec82a3128c0a8818902192dfe23d8b7e99c705ec7504c9399262d0a66cc4fd239d029e29f80a6998b1bc48434c7b920e31ec495492d998a242419f892c998b0d041a18a08951b13f45464cb7831e4a62268c4d1079932c62968a78995f009417a4cad83e207b4272417f843e0f34012817e995314bc48a455f8d6a157a650c52f11d9324e29889469923010c4934c8f840205ca646c359066d322e0fc8f5094eb29d42f589ea99132bdc2f58a08990f038c1484c858c021dda641c537165b04cc6d284bd093a0f3250bca110bd62c2a11cc239142e17ac5964c8181ce494263fc12b20e531f60c4937a98f70d0c5034c798a562d6263bc34918eb14048f84c7393f20d0c48e494d8a622532633c32d1081228e45183388ecf0cb41ac87b704121d9a236c6cf07160e34100846c838f013c02981c698c317bc5144c5d8a5a2d2262dc03105a5316610f8227070e4d4a4ddc4fd1375314e6f78380890b43642424c518b0636aa051c2150145313613482a923a9312650283431251310e1de92bc9857186c8c14bef89fa4b825f5c6b1229e25225f1d25105210e0610f82d28277458409d83810141161e2c3812a97bb02d4062820a979b16349364907867e0d044834bcb8a5a2d125e4c5e916d52f061a2811c975b00cc010822897130e349b3816f82ae0c5a023c16f02e6011c8b84b7f85ca197259cc0b124e52cbe750827f13cd2cae0fc88f0965311e423d80c8937713dc4dd4749a5121d22593c55b03d61482025c04b02d92c7601281c696031a04293853f1d592b9e35e86bb0ca92b0e19093508087150c021480382a6200a50ec10f1e9d286e298852912b126a608f8034927b047c3f7477d8a5a2d0a18dc42b1e9d0bae1a08e14813b2c1c340809d05d6297c59c42eb813a3d14583868116161fc472987f31df208dc139d0cf1d9d09c61a28270813b24f4175809d23be0c6c88b8ec504db09b4580409d927a0c6c3be85c1065a0bd49d081291aea284404e8272934710cc008493d961a24f45838f450fe61efc8e08b0a927b3d143f88e5304c20cdc1a291ed161124ee3db83368efb445c18dcab914da26a450d8f450ffa1dc418d893d0efa493a18dcf450ffa1dc41a48e570fea1fcc33c85ed0c160c6c35a8bb3059a268c521893b0a562c9a4d1c6b5127638544d1431b863624ea50dcb2f0692395c3058b2a935337bc4d48187143526a650e8133135229b43438b1d15ce2b0a58eca1d135229b45bf8b1d16512dfe7a287f11ca64a7258ec1330d0e2b9e87c83b112f528764d48a6d15723d143f88e530fe61efc6f787ed0c022b9c5948b190a52470459c8a3105d6287419f91de946308845184ae78fe2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3cec1e549119dd63bb41c549079abe0fe46b048af9ae6339c6ef8cab1b96375c0318dc282cb0594483832d115d241e0b2869b0b7d240e64a81e10711233658888b9865a3782457c69b103d22a614292e283c305cc0f091f890c7226c1cf821f07952016366879f8e1e44aa3cec6cd06fa394464a4001807600e40004757a66a2692389cd351a8a34f2376cc2518de1714631462d983a304a304cc2118ae17146274603807a32d22e3d1af238d13ee78c8c3e89eb376c61f84031b8d12ce2598c3907f630d2259c3ff1b91122e2668dd0890b30fc6ed83fd1b9d0c1e09582f485c718246e14165865a05945888b7505c62c9430285431bc6377c70884670ab50b8e5ba8b110c0a378c24284711bad059619686cd05ea043c30f8e8105c6179c245826d1666378c5ed85bb044607640b282bd0c621f8c6c287bb12721e5c49b416582ca0e447778e9f060d122e238875709f613d45bc860308fa3772171c32d0d9a0bd43768e8105c62c6459a8b231bc50b8e19682e30d4216842dd42e389f613d45be419f95a21c4c0cf8b731d8a3b041718bab09de2e52171c32d1d8a0ccc2da8ec10d9a12cc245834505c60902259cb8b09de2e8a245c48b09de4cec5d4448ba6762e420cfcb73066616d419686cd05ea043c7288ec11d8a122c1a2819f0bfe25942f685c689170cb4366838d05c70e2c10482e2833f340480b8d5110c6043c30f83450bfe067c259848b17524cec5d1419f8f321ed40cf83910c5a07cc2ba419f8f3a1cf43cf8bd9057a0df47928d0f192a32ac035819f049e275c4024863951e270c1178b908e272b443898b7310973b14760882b90562c842778b16905747cc8e8475788fa375a389cb73065a3a0476086cd065a187c6f182f50b76168437691f70d43370c35091048ddb058c89546a19c8e38ac304cc3b07f2372a1ecc48b1dba0f622ffcbab216a2e522e3c96522ae25a22bec4fd0a022c62269d2670d3d1346492852b15b111be50d8b810a56254a032c6b10b8e49d42139308807f00fc0328a82824f18143078aae80cb00fc032846f0a4a32c465492c701a6049c268446f88de019401f822309a6477a237c065007e24f411185d480cb00fc0328cb11952049c84892c680cb00fc03291df08de00fc2be45d5940624422beca6306822452237c27f007e0194237857d0baa481c546457d807e1a8c3f987bf23822a9c2be45d589fa2a2a2bec03f156a29fa237c125227a14dc26083b1007e1a0487b8a7e80cb17a453f403f807e11bc9558687007e15f434f87fd0ee211bc0328a2b129607e47a889b48afb11bc01f80651416269c2be44d19b4a13422bec90b109511be032827e87bf14b45a34347810e020c898406587be00fc032894b0d0e0d1a032c46f007e3b245a3852d09fa22e4343869f024a1fec3dc80650f522d72237c68707be1a7c3f88e53007e4a7c5a943df807e2b421eac1f927210bee27e9224823714c41ef403f807e0bec08d846f07aa15f45f79253109515f6280812d08961494425925520fe285a1eac6870afa1a7c3f9850109fa1efc9dd83d5025a41fc8e089068afb140427e83031aee125c096935320fe0ec487b8c7a88df09fc08dc2fb007e11bc2be811b0baa494c42584fd044647a22eac6870d3e1ff43b88223089614942ea884a823715f4237803f05f61a1c946811b09fa2b1a08dc12d20fa0ec4389811a8afb11bc17d803f0d0e17fc2be834109fa3d6c11189528bff1a1c2be8f5b04464f1a2bec12d20fa0ec411190f71a51046e2808f4b119a2b344458ab90bfe046c039446f84461a1c01f8ec905f613f452f8b4285f700fc34382fb0d421ff43b8846f0c1224bc2be9253224a17ac33388fe8afb1a843fd87b90d0e04b4225907d0d7a1aec292857d224a17ac5b888ff03f23d7c2ba85a124b5182613f846f844611bc2be82fa8bab199c924457d8d421ff43b88d970a8b199c4a3446f844611bc01f8ec905f61a1c2a2857d25ba44942f484f88afb1ca401f4545a3d2157c425446f807e1a1c55a86b5024a1a843fd87b908de22bc03284f98f522d62237cec916850bee34382fb17d611bc9468d6d224911be13f82fb8446182201fc545007e0bec237872f17de0cfc425827f24a511be2378545007e1a1c17d869f0fe61e9c0968c8309f2249c10f83bd00e612ec5b88f4a8a8b088c237c03f0d0e297c237434797361a7a01fc2fb007e25ec1a3822324a61a1c34f87f11ca624bc7a585eb0a834a7c511434784fe088c4bd40d3a26e22a201fc2fb0d0e1a7c3f987a712f624f427c812d04461fec3dc871f1d4205dc2be8f4b0bd623fc511886303f2175472a81a722e615d401f80d30a8215141a386ec8afb149483c857c89f304b41118341067e20ac4818ea102ee435429e89050a661d5c27c497b85f61a1c34f87f11ca6365c94f8b4e925713dc59f49278a0213dc58144bf986e31042e28c1e893b049c6f78d9b025511be27b8b4e87bf14a449442fb893a390423786870cf21a743f987f90fe21fec3e787a1097e24ac326897b124e0f7c7a585eb140227f417d8c8887bf35dc1ef830292f7088c25f492b825a4a344bd82230f4e19e44938d5b044637bc75081770a7a3124299818f09f336941e644bf8d0e127472084bf0d3a1fcc3df84f9157a2b8c8b38ad689f311bc25f864d0d0e1274720869d0fe2) (ReplayFast.packedGroup 6 0x8c61aa811c80bb002c760805c83c333946da82fd1a9d0176196805d05e9067e2df847d091e35e471283911c610176172805d0b7e3b1423e832d00a60784850811904624b241be8e71096641ac0cf4231865a002c10d918b005a40341f382df09c2323a0f0c0530b7e04641188223259239c40f0886320d60b740cf41e1846216fc23e850f03c108c61e28230872317144da437da5922eb41f542e5865a0b9417a42dd8b7e0b72199c9510afa4ec471442e580ba3b1419681290b7e405c901847d0966268216ec47d09090b6623e83c5047a12042478e0a84db0f346fc86bd1b4901760058ec1065a002c236805d04da0f9c17a812902323a3c108833684db11b41c886cf065a01741c68ec505ba0b8400582d90a9e14e485390cc80bb11b4062839100160b846f7832d05ea014c02e845d08ca0f9c08c8841079a3a8c2de88c10856407202ec32d0722002c6f7846d018a0bd4029826d023201742a7833302f601c462f405d865a0e44236826d06fa0174234863d05c909b6196839108da031417a805306fa3b1402e86cf08be0464431826d067a05ec28991450b7a0b9639b8de484db0b941708e9f04da203a236c39105ca37bc19687b708d90cce06284670a9e05ec8808c5e85b348cc17a405d8722193c16c864905c20b7419682f500a63b1408c833320860b943278fd1074201745854391865a1b3c1c882090716078c0058def0ece0bd408c8157097e130c23283e70cae0f342de44c38d9e13948df84670a9e18648a38ce2897f3f4499484e489671f7c7e6843e8963171c70644a98bea1972118c5bd08fa08c221fc43f095210142008c68895331542038e0a891f11c44db4481813a26aa005d117001510fe7078e2f080631b2217c0270789002e762800a88571af43678ae70ca60b74364880087eb02744d58a1f16622cf40a08b36874313ec6f042e39d0e440c83541e18332067e6f48b3523ed01b666382e28017002c031806c82cb0cb43cf406d801601b40cf88cc80db20ac005402b9bae372c1fa8dc2801707840b28f47023204a4196800b0bea0e84104820100da0ccc09c802b274608a21d0c1e102ca3d1c08c8129065a1b3c00585f5233a0e34199861b08560e8404487668857021c3b343a19fbe3f8c2c582288667076c0438c2d00e221e20b2c00b02ca078214ec4330a7105960b2832d0d9e17d414e820904020bd4029811904da0e2c2de93a30b3204e42ee8619095109b619685f505c218f40ed8087042230b4336826d10810a7619686cf0bea3d1c8ce8391071a014c08c863d03b6021c1088c2d10821d9c136c42f20d505962d8832d0d9e17d40b2820904021aac338914d02724e842ee41658b620cb42fa81651e8e467431e8053023208e661681da83c3078419988cc8463066404e8b0e8007000c2ee41e1865a16fc00585bb0b32167c0f082650d9a1684113821f1bde2104118820904021aac0648673085e12041d7423184821e740b241e1866e4b4c1ab800283b717742ef808900e1059619786cd072104ee143833c801705940058063865a1b3c3cf400b865a002c03182090402406440f406da26604ea031c32d02ca1b3c8ce81e080bb190c68f8e9480170cb40b286cf0f3e0cb417a800b065a018c58881650d9e0e2c1a28391041208041b1810f00a6076c84b88731dde3a7c02e8231109e0d5c3ab91050c5618ec4298457120e01b437689b48463002c4398ea080db364c14b806d0072180a0edc3551dd9018e19682f502ca448c170800b065a1b3c031823102ae076a118c32d03c30e341aa890283b70df4588826d062e2c1453b89eb122629c453a83431cb1018e00581650c9e0b84029805d065a2c44882405d8b42249a005c1650b620cb4367800b109601741c5834500c63b3408780531f4e425c4e190b51391018e497816480bb3b340b282e10016340442585b1065a1b3c08780530452249c01983ed00ba2c8458b823907b10176327808a801705942d8832d0d9e18ac3508e5112223b34087805303c20e441c5820902ae0d141188229124e30b4777802b00660fb42158757074218ec247800b087e1184031805d048e307c5f0826f142101764408d831ade35fc66d8d811b0e4d6c14e84cb03b60172031c0631a7633542658b02874316c425884b3248230048dd843f0742091c61a8c41097e30ca1d0c4c3194635f46bf83a11b15130e6138c29185e12fe2d38746896712cc12384be896735bc4b98d8a896312cc92092e50986018e2588c0f17be306460a8c1117e6302c1378062898734fc2b18d40896718b438984b1992e130c69b442b865a022c31d9241085618241fb8c34885710141ff8dbe84631b3c196838b068a3afc76683910412043c33886730b6244cc2fe842b05ae49145f1823104a2451c3009103075e0ec425884b3163d07867668053065a1b3c72885b105c207841be8c2d066d1a860b285b1065a1b3c72889111d9a043c029892f1206249c616893507160d1435090970ead1a8619686a0920f241c60b493586fa0cda497cebf1d9a19c4339832d0d9e16c41709133233a17f4050842b04120b5c9228231228e440c49a42318ce219cc118893485af17f417086a717c501b606b824705ae3dbc03648b99b7233a417e8d52905716fc0cfc32d100905960b2819f105622e20cfc5bf02ca0d8c34d819e924f)) (q (ReplayFast.packedGroup 6 0x47c038842a946b182c89a47478b1e1d1a1c4c38916e924ae27e892a940714bc5e246638bea198a4e4c7e706391e7609c879c936b030c0628628924718f45e546198c32176a3cfc53518ca02fa0e0d11700b9045e0c18117038102be1c380ae8c8f0f9420f4571a59239c22afd13b0f6d0f566f885a71ab908261308cfe81ff1ddc4e4916280bb0174104803f0d023d143f88e5301fe09c61388e5e81ff17b43598f450ff21cf4104803f00ba465472b91cb08a609ac2a480ff04aa264c442888914c62b3c117861704924444125425583f21bda07fd1cb0a9227947a287f10eba1fe439e8e5708a6245441988ed1292248c71c822f0c2e48dc165830101fe1be2104c25504121acc16ad2070d02332c72f425584123d1402e86b30d020b52104c05d041218b412a86811e8a0b5652a8e5e84130d8c02e826b0b1e1ac42f485ed041226d46d08681116e22d4541894b0d3e2f243fc87fb045e15e439e87cf0f7216ac124824b0c02185430b80d7228e0b54235854903ea15c2104cec50b1e405c2f6805d0442086c34d83d5065a08245b685b922a21e7a1eac58f00ba088410d8647065a082202eca0300ba35b41ea862d1952157c94643d59ada17c4493848107aa23fa501c58f24aa095451a862c84ab4764955405d8b1e0954762805c84ab1acc9038a3c80bb494c0a18def23be01745018539065a095252ac7f11ca609c2104c5f901424674129913303c614e44208209006204e4321425585ea4e8402982550a260cf2138c5f9208a09841384a3d94520d0c4a44a358d0228d472f83430af628aa362c2f52742199232dd0c10cb61ef22f1c5e50d661fc43fe8e530ee21b142f1836c946b1a0452f894a872b182c1ca4a1f825a41f250dca210a6223fa405c58f0b8d181e4058606942f14a45dc471b86821c6a10bc5ed22ad05fe05b817e80d337bc03440bf842e02fa319c4fd0c65285629f8a24864f0c9c1aa80a0941717e413080028c5b18b47a54a03a4aa094c02e49fd81da3d823e1c7c31361085e04280890a3d054e0a9821693af17bc4ff49c98c0249ea4d3c9a713fd270e2c185f70bc230ac96949bb8cea36349bf4973a196496410a8972934b1aec28d497b8bce4c424b9d21b062d25a651f906292a7156c68d84670cb108ee11d8002927b24f454243c187820ee4411493d8bde27b249cc46720d50c7e18f8338926f098c49d4935988e1962497c92d121615cc3ee49278be227b23e1c5f112ed133e11a85db099e249a3c6c7c30f19249e31d841e922321dc3d1442382c6108a483d3a30799219e1a086d28f871ffc57f87ff10cd09ee19f827b0f8645aa481c119025200d2466c5ef04fb0b1413e47c98f924702460c2ed17c5220613280c890f314d40c2801490e714b45104609a28218247a54867858a283a427c2c3248d212e2fe80b305b60acc5f1482b929e14ac5b04741865a1d02400c801152120365d38b8e900b19d42ed480189de2a6a3cfc5ed15091e7659491468eaf087c3ab470f8e1e26da3b3c9bb139613bc4e2447f81e611fa3abc87719891cde2778b5688430ef49a94239828608e21fac41d084211541fa47138d4228ba387c5ef12ed1bd613086648ddb32f42f491e28dab4c6436a442b885600d2119c2330ca51b6e2ee85df0b1210d2350c5ef16e919b61dd812a8cc704e42ee442b8f2610aa236c46d051d192601a843304a9190e0ed808700e2285401a463da6764d245fb462d8cc6059230cc467055d180e30185310a5628ca283c5071c8612345bb46098d061a1c5464603920214a448245e3857a4a822e3d24d16e51716570833f147912062f889fe86670ccc2408a0e82f74a642e2817a89030ccc24045c5818609a48c345c19a12182c4a640bd830e33ec05e423fa56e08fc97645a9a08633fa2bed0a11f42176a27fd00d1d1e4b6227dc1870a6a1294219852089d3031c91744d18942428a261c5790b5242e42c944bfa4124832259c6730ce20eba1fac0ed09050b6616c83f51785123e58a850123c112061a0890e88db1c6427f845c87ef20341fb8e0b07f63812234c349158911765a185f114410a3e1478b0687ef10041fb8e18885710cc1d743e1874a0f8415743f58bda2dd208dc11b09a10f9e8968866871311c458743598d761aaa199c343067e24ca16cc5ed16d1081633a85e3070d067e2f8857902c905be53d83491591059633d9234813b06449764077918e234c27788dc80c705bc1c4405d80ba17bc2f68a2680bb2d9c2f88a2c808b0d6419c400b8bca000c52a4007865a002c028806300ba01dc022820502ca0494003406380c6017203bc05d00ee201476281650d72012473b870f0df6088c10f8389015a02cc05a80ed108216142df8fc30b4a4594835839d208616fc04e8b0f13420ccc6f0409d8b7e067c6ed8de106660fec1778e2080ef01740058077100a01142e08ec502ca1ae435d80491cee086c38786fb05220e2405680ed066a0d1442082f502b2027416c90f31e464b446ed84011b8d0b6601880b5016217042728fb722ee28d203bc05d0db6012473b8805185a08a45d680770b821e7c7628213016602d407686b9124e0fd400183eb05b22034199895125fe1bd204ec09d167a2cdc99d8b3087234034274437d843632ba02ed11700b90b967d087de85bf087c42042dd8b4216f202ec00b00ba) (ReplayFast.packedGroup 6 0x115c96e843b1b5221cc929908d007d10ee21d887288af0384929443ba5ba10ec22b448ba0d2494a22bc45704461df222bcc5d08ae11b634a83251245115e0349252887721cc29293ae88730d0436992830e3510d62f790ef219e396a217c53702661302215c5b31386143a09dc1830276363a212c25905210f160c786488783009c2d989ba80c709d41aa90cb265e0c8410a88a900c50ed61049045057628c20a7c427029d0e7e6f3848b19d90de66dc8db1098e36da1b5c5a107890b96172843e86cb49548ef42e784ea09fa103c207019109d68658def064209d49d042a98c32146a147c355064225ca13ad0cb04ce17dc2c19259000e4cbc19087d302061bc40708ab48483001c01f423d8bde4c3211ac3311d8508ce1918de883fb183c2f4865a838f10ac579899b058a281a0ccca4d058627420a2c0890bf605149118199087610d428780c7016a031423089c314aa195c14286cf05cd06fe000806e83330ce4289859d0bf6488c04492430799062e4818dfe828b17ec0df850f073e02241c0814482bb1cdc5a54145811211542fd81bf0b06143c8c1814502ba19da0a2c1c70bf606fc2c1850f0332087c204867308aa460c044889b0316147435d8c45165205142728dff0d320bcc726418b8316041c59484e5188a1b2c34c41d784220b4a0e3c5fb037e143c22a858323064dcc24c8199184614cc10f8748837f490496192ae8333115428791830a2e0ce20c4ce471cee19620c0c1f3048105fe254932482ab2bcc0fc8966819f0cfc93f4037838200fa012c1890089002661e850517fd00160128c2d00a6013c4bc827f004a30b40278053274200240df8339000a0de419192ec8013009400480cf04fe4bec616804f00a6012402b803700420074043833502fe149429b81b1222e05520afcbb5154a08bc4e94155a5f6021c0c08b2902ee4e842e185b702aa0c8c1f9808704a2107c0b6823507ca3a6427084d90192086433b80cb01ea15dc15e815f038e1a0472f85f1142a06620e3c71913c2164c0b287bd0f8e40e42e28e530f4a1cfc2469031049e0924284808100de389c94286e5067e348c70d89fa82bf057c38c8af514ae276c556834904f5057e340815f0d3e3d2c3f989e925de1e643d3848d2062142471384af076a2f920aac18101c205540b641998d66249c8d2848082ff060459481770bea012402b802120ae071c0bf92bd0b6e07cc2fa92dd01c2133c2bb819903ae1a0466c922d20c5075e5cf8af514ae276c57e8aac83334b740cc8719173e10e42c981650f7a4bdc81c4199a5ba1a0472f85f1125625a20bfc64703f9057e27c845c81cb11e452a40cfa5f600946168053009e012402b8009010e033c0df818116521092067c1fd08f21092012c0090b660844043827f0a1e0ee40128f3508f611e497d83c116521a9c0bf4025801216cc13f850f0422021c1e0827f001216cc2fd80870422143c37883b9066a033c30d815f0d7619740728491004a06fa0afc5b30a1e005437840cf8ca61aec00a40099daa009c2de8008815346247f78652801308440548c4d001218741548656801308440548c4d00121aec76a8027185a071c36780871d6a195c30d81fc8153002435d8ed5004e30b40ef8335038e01247a486b90c7e392c063845508b2115c82190670bb64e8433a86711d8e057c2768d2b096229ea004ced5032609fc97d88d90bea10bc287880f175a15a401b8053000e429c4bc85250466012410a80e1033211ac364925d06c24bb432a8f610362180406581d7001202a413a80cf181208f46924275a64608f46f640cf86d2369a054c0070e022fa49918c0915aa301c0ee80cf0c1217c45664009800e0a3c3808bf117d24c8c6048ad5180e077406781fb1b2a3c0413a8727069e00240548d9e851f0a3c1b583651a390a3e68283671b21075e23687468333001c2b48bad0ca646240cc828f03ae1d1e2478951158a0cfc3a342338bea175c1194701800e1f0c4c88999133a266c29f87010ad91b5627b8e44852b17b436a423b80e2176a07fc7f30fe21e9c72980fe81a3034414a40a3842a08ec0514add8d9616ea51dc12f1d111f863f08cdf098e3372486c0c31219280651d82cd058a280251dca3b05862b7a486c0b105d923ee48682cd11f509ee161827a95b7031c7c14ad7a2f210d255fc337055a33fa4c8c99113352aa633d867d137d03be07782ec954f02cc7fc447188e228b222dc45b0c4d276661e8d111aa6379c6e680d5155125fe17a8053043e2a9c3e9442b88560b0c76d442b92fe0b1c4ec43e187c210aa55ac227023221dc2d2821f156a10ac51e49359c560fbc8818934957b07e468b4ab5a6d216cc1f0941120d526ee1de89bb0b492ace156920e954f19d42c281538d2e054c01a4a8d990e2f8a4ebc3350219161e4eb8ad280e717ec2d9923100e637e42c34a7b891238ca53bc583000529c62f7860b14e129d62da813c94e3449c98649a38b12268a4f0c99f13060cfc4c1819f13c1268e4d186f494bf187c1778dac94ab17d409c8652947b0d544b949f18d2a1b2c35549c993923c824cad2010f7926464ca83b313211aa636585b70d51218630786b30c5f196c86787c885471acc860860b26762fdc3de87bf0546394c3f192130c5e18c42a48ef28e8f3a340b285790e8d04c629b813113e24dfa08fc8610262))) (q (q (ReplayFast.packedGroup 6 0xbc0248c6700de103420b84a3006200a4017814900ea2ff427293410122062c0f5843d027241aa048c02f01220bcc1118c4d0946052408681eb02260cdc274855880df01bc048c04901050236305860513b9020e0188029005e2102037c3230292128c04684e7006200bc0248083210e0bcc03781132595020e111850f2766020a046c50f276619c48da822301070cb4174803f0f1a297a037c0b703d61c5401a403d80b6101406a83090079015659385528027004c17a40479cee426a01ec03d180500662b080cd2005004e09280191fee004c0238055181a106c6aa4055992e01ec009806f08aa01546a4804707e6006402d8561019a1b8437287791aaa103c6a88d4b0aba354c24186450c9e192c31d8d391aae0a6c2288f2923220724262895280df35446aa806f02b2303402a8d491a9a0e5c009804707e6103c6a584490106325c2b080ad0dc2131426387731aa610a422c81ef0aa9020e6a680470026103c6a5844900aa352400c806f02b2303401e805b01020fcc04180d1037206cc67e8cf501aa300c2b281cb0dc2354c3c2845903de0a4c064406f9a9a004c02383f30032335c6aa840f083635446a58c0d099601bc056809680df01546a4803d008e0fcc0c98041192e06e40d98cfd19ea22c460140558026011c20a8d548027353c6a8856b19fa055c66b8d4f1aa215ac67e80911aa601bc6a4804707e601546a584cb011a1064606801321d63a4c0e98cf50a2e353405680e2811b335c6a88055008e353c2b5842319f901560238d4f00de35246a8856b19fa02340488d5308c601542628202811b110c04640558122354c0f2806f1a9201546a7804700320e742068463181a37bc06c80c905263f3c67a8103035a333449b8034811b02346a540918122353a037cd511a9e01bc2b18d5280df039c67e816301ce33f40ab8cd71a9e30349c986e10e0e1dcc0378cf503a6131409740e79a9e15ac6a840d180323fda04bcff7192d011e6a8812d008e03446a480e7181a101404b848f0032001c56280f3024a017449f81f919fa33340d740f3825a011c6a881091621025e079812d01a2011c0738d491aa230342028b1100ca006409280070446042404b8ac512a229bc64b83491a8e438c69c82c304ee18244d540f381a235246a880e7181a1014092800704460c0a023c0d11a92006407980fb008e353c4ba812f8aa6140c60693930dc21dcc5fd8d4d08be080c998855a81f703cc6a880d11a9200642628f1f0d961b3473d8d4f01ce30349c986e10ef21c1c2e98d4b0ad6137467e8cd703ca074c10581ad19e903ce6a980f31e3e1b2c6a98d510ac611f46a740f39aa203446a480f30aca33f2079c16302ae303466b840509922c0a023c4591a36080c0f7804681a304b406840e7803225d2009d0eb00263a4c67e81d302c233d2071cf81192d02b69cc85608027132c009406f82c2140c28b8bfb1a99006600c8d4f1aa201bc64b80e301e502362058d5480df02346a480ad016a039c059812f19fa18e469c80fb181a354403780191a9e15843f486e10dd609ac13787730f2a34dc74b90431aae170c2eb940b1a99023605680b501ce02cc0978cfd0c7234e407d8c0d00de1fa4135826f1a6e015c046412f9aa200642b58d4e81f7354400c8d4f01d203ce2b58cfc81cf00646a78d530123158c6a8408d985a16846aa406f8032353c05a83f31aa210041fd8d491f0e352a00cc0cb01e6039c0768c97181a00e400c8d57011a01bc36b8091212d023600c8d5701da303404680911aa103461b58d54812310141ff8d491aaa04fc6a5408d8dc61bbc0768c0d01ce325c01c80f119fa03cc69c80cb011a073c0e58d47012233d2046c6e70e5a1b8c37786e10e2203b460680f119fa039c64b80f31a72032c0688cc1033607ec04683691a6e351c19a80fb19e903460798d3901ce325c0768c0d0032355c06887e904d609bc15a8d3681a31b8c37780ed181a039c64b80f31a7235340688d4b025e103c20492031a92404c3ba826b04de163c4f18d36825f3534068812f1a9503466a886e10ef21b9400c8d5701da303402d80e7192e01ec0788cfd01e634e4058844925aa265c06884c5098e351c69b8d53230a3f942e8863f12a504be00c8d5701da03c48818d5119fa05cc26e85651aa500666a880191a9203cc69c829b01da303402d80e7192e00e403d80f119fa032c2028c030dc204bc6a9845303a21e12097c0ed01ce325c0788cfd003235246068039080a300c0978cf5032e0102097c6e30dde1b840798d3901da303402d80e7192e00e403d80f119fa032c09789971a8e0246048826f066a34da097c451089a352c8ba8d4c803303cc69c829b01da303402d80e7192e00e403d80f119fa032c2ab8d4b08a235441ff8c030dc21de44cb87851a8e07440e581cd1aa633d466b80ed01e205d408380ad0032131426f84d707ae0e4c23b4019820e03b407880b1015a3f8418a889d0746084c74480190a2a04ba1efc67b0bda1faa0bec7711e810196032817d19de349c96e92530d62122c13d825121150df634883490c16468a0bed11724a5019621d887308da32c429292dd24a6115c366909f0efa4ebc62e817d07be1ac47ac868d065e0df452e84a51df22f2c87e806488db149422b86cd213e1df49d7846d18b9115e6d486b104461df49038bca8877) (ReplayFast.packedGroup 6 0x9ac12fc58f26ca30b486541d784d6163c0eb825f06424d9c773425f8302075c0d0833f04be17c451c85771896068419f8ac70f522b2a12fc0e10e11075e0d0833f00ba070456387a90e522b2a0d0c68100ca17c47a54181868617c4297862c817306847a84089868a075c19b4087810e022405c80bb225d012e096804a813b253c0fc8ad4809741f403a804b013a03140a68f8709c9012e848907d00ea3a6c04e81ef03ca012a04ed09111aa3b2403a907d079202720bfc075000d04362fe82e1151a467203ac49726a63b241db817f0bf23b142258533097201d40c0810d269a097c5ee8e9084bf05b420691bf0c31060690d906c821b01d4225853302fe17e41db8e8309ca123c27583e504b6189c2ed407582fe01d4042906c80eb0edc0bf844b0a66060425c86bb0bf2125c1df80350292097c0b684170832103403a810d0ca613940f5813884bf0edc24b83bf02fe112c2998181006a05247628ec917ba460c13085f91fbe1b6c54688251d0506062fc858b04be123a0bfc491076e0ef41d88497077e3b2446a8df706720cdc44c921b04220a241428259093a11541cd815103021aec33f86931d8a00fc5b784590b8e139473683d107ca102c0bf82ef09862da222ccb6f0a76156479b84590cb236841778b690af22aec2c844a3a71200d222acdef08aa00d2248c491025a32b476488d52122128c272921b1d8a4bb2251c5591d8a13a2248c40d0922078c0f68b9902e5124620683b71bde086c24b83bf1d920e6c095803502924eb40b6810d0db2408c19a913e886f1b3c21b448f8bba1c142f0448ba40613d44d04483933e07e447b4477933e219c47b446d8b0a3562234cc9b17ce091c6524455842248ec751443f8f6e0ce2097c32f025d042e24f810a871b1f7c65f843e842f0d143af4181805e00742c68870825f1b34357812f0b6e001a097c46908aa1b341c682170d5e001c2da8329202e3c7c0c0812f138d060623484550d9a0e3410b86af000e16d419490171e7e3b140c0812f137d11a622a86cd071a085c35780070b6a0ca453f438d88da115479f84771d8a0e340328ec5030211a45ca4477871a11b422a86cd0d5619c42c7857927420cdc1a28357000617944ca8592871b3b1423686cd0d5e3c7c00385b5171a1dfc1c6446d88aa1b3478f83291532405c09789b688d32184967445585ea11540968b4488ab1b3478f8b511e7e060685f87990f6a14b42778543216a15bc1a28180871b13bc29686cd065e0bd408790bf0f321ed42b781f323660e320dcc46903721a6c5bd88c716221d9c22a803f006e336411182270e5e020c9d883d50f0111560708f450f8a1fcc1a187bf0e5e47041118cd8837311540dc822308d22dec3748cd8837311a422a8b7b03721cba234c12d1d8a3d3c01f445f81c200fa22bc0e1222e00fa22ac4551406290c032445580ca149c27b8883169911465e98e648893268458682c51191110e9d088a8887b08bc5b1443b8dba38e20adccf31bc2056c667442fa27a10ba0d0c33f0be21d2c0d08f6484df1b3c137827e885319ec7bb442591460e3a211c2cd12f5036619280d882c31a1434e87fb0f721fc472991b7256a3af42a182b90c2e1854572856c80df4e8c0b040398d1a01ba00cc0390031106e6f7893a88231a1436a4409a76a198a1fdc33f07f51016078932881a7034c03244018d761d021c8c4a107210fee2f7904e87ab089c3ab439780ae218a1c9c4bb00c90da61118b0686771f44980432b8d760c563308ae684130ed4822884b04110c2619289f085b71a7c3f987f90e961b7c15ac7d700ce13c214dc2db084909be2fa8027000a46642154179999e369c6b58c6d197237f4696819b02f109a6196801284c7405c09742258cfa4a0210ec3311c9904d630592ba8243048409a875684172b0c0e041fb8b0648c20e9c5b52765074613a81c0839f126483a41cd8c1e0b449a387ec8397497432941b98bd6477a0d9c01d0042241a0d7cd0d186106b61319290832f00bc65b418b88d229ba0bac21102d309a49628e0882cf1cc436083d482c3160c008821d044a4e942198034829709641ab833a81ff123407f413f8bce475a097c22f00250496735804682271a0c26985aa81f72474305891a81e71b2c78f408d811a277a073d19b157d025604a829081b3088410d822305ea1a544f8811901a21aac02889c909fe1ae40ac814b068e227420f8d1b01b20854142801306320acc9d0845b097e038e62082471b15036617a822102ae0cdc06c82bb08b503660ed84bf1bce34542b28de281a327c434a82230b761ab2066d1ef188102b616685ed1eca1ce43b4824926923d0204bd0170025023e198808e81230cac047c2c7067e0d8c13582e917a610d2037c33f05860d248d1402980de00a40248def0ead01be6f7806f077200a41e6406f9bde00a4024887700de10441e683f51ab101be014841d07c60f32014d3b301d601bc2cd85a3012202b4068840d0092025c20b84c507e6052403a84e50052186430f8d65019a1cd430f803f01d605a41119121011d03360b38734805305240188029005e0332068c049081a025c0188029005e2dbc01f814909ca1864066c43d08be460c4818752812f00a40178802811f0bbc3c480971c4233440478cba815b0124041c32d0105025e6b48e310b4e3862048c0310052)) (q (ReplayFast.packedGroup 6 0x344c2b58de081830a246164091937a0ca456c80650d2a03641928a330d5202445c340af9bde0ef462c408184c20f14836407f830e001419e407d867e067a03dc343033d01e616887cb0f9e3be440c90d080df05fc02540458a8e185490b40418a5e07d42a4856e8047017c02d824c801f0104847806f00f2003c03e87f11ca61d2c38f804500f601fc0118169008a40fc4144023820a17d402080c1010200147648337068a3b949168023147d01e6057800f0e9601e2057c00f0e96011403d807f07f6219203cc04500f601fc436933d136d003e0828261230e01f4110904500f2086c09982f5030214dc518813b10620aec00780ae830301f410d810520da41141a287f11ca606040c78041044601141b1804b1dca229c2a588a4830304cc17a810504c2461c110906d208a17e403c8385015e064415d800f237904ce08280790266268c095408180821a6c03c83c080fb22843f88e530302020403e87a72062229c0828079043608841309045067a0d141e281a9117d0606432874b008a01ec03f8169867e09e4161884c820b22dc020810520de1f52082c8b3010201fc2e7404580de222402087f31df2041402288ad2066074445b4045808a22fa04dc4fb079901160208227043e088c003869b00f201ec03f86cf0bf6415c137842d07aa16cc04d804502a605a464f415383f614e2022c0310d9e01e40c78197112e01143fb8357113e2952082c889020a1fcc0a98181008207040d0887f034a23a20d4d1ed116506968228857068a1d7c45941a18446054a0c0cef9010201fc2e5415390ca1fcc3a585ef03422132082c8890fe61efc08285ed218222ca082c7f30e960414111886500f601fc2f781a105020d0c1738826820b1d2c03d807f10ae23340c088e9265e043c190936500f221ac10d81a511ae1f94082858902a506963cc90bf1d8a232a0d0c07b00fe09f20c0c041010201fc8208f4480df3d14020c1ed050a0104461834100de20fc198818110be40fc0fc87230ede46ac4f8886c83030a140fc82850682230c03e807b0342493a037c28503f20604142834100fa01ec03781a9034a14ac298810f10aa4244428406f8e461dbc0c0806f1086493c14241a18ed23b3438f810f0349060614282c3068201ec03f82790ea21c8c81f406f850a0d04461807b00fe1a5403782c707f61d3c3b6836d068a0c94080c3dd063101be142834103ae01ec03f806f136e0b0c13c87510e4620f2037c8c30d2a0a141a0807b00fe0c9485788b300de17c42bc93170b2501be03d807f10ae0b0c13c874d0e9e1cec3b6824926920db2020c06f03ae010403e8081020220bc41b906503421eac41687d100de230c0eb8223064a20e436290331075040603788c303ae010403e808102020d0444790650f561f441098893208a1bd41a292f9030221ba109c0412066088c44841018a5e01bc461804100fa020403d8101111e1ebc83241018a5e01bc46181d700fa020403f903f03f21c7439187a50ede41940808223064a237c36291d311c90406080836e80df07b410988c3050a40fc38e8e5300de0eca143c2610bf20a1a1d9c5f9117e098436591c511661a24143d06d208a144c1a291430bbd01be142903f0e4a14bc1a08213050e01bc45642878cf64792142c1d71065084e0f688b703ae020403f8833207e1c843e885cf116507b6020888883af3b5446141ad8a6a061c8458221027609743c984a3208e45ec58d41a18692060603e808120ca3d0c70d4101869221f2053c7870bf209842af4041825e230a005c1a116de0c944f881a116de3b540d08b6f03ae002c72886bb0d721a5410d8def25f2014c1928791063a040401a900d22f2227418c81ed1346187c0ab815900a201b40c086ad050a0a1c19a85bb083e446c69880a71012377c61e8dc513b20104234418184364be40298def24de1e4c0318695064a1e4418e8101006a45e418c835d1ca21aec028851b16722302005c1d703422dbc97c80530d2a0c940c0806305d208a47d38c2d1f9206b47518213063248f400583451daa24b44f380651ca21ae40018451038e4b3c52c41d783422dbc97c80530d2a0c940318def0446087c4bf82e90f220c7408081591222227427f8a7500da154c05384491b0d06860708f450ffa1dc40d08181145226cc6458948834303841118f4503421fcc3df8def06363d3c4d18051174247045d441a196c63d143f987bf034247045b541a1a08a0d144f2418180c62b3a01bc02300ba00dc0d081810a7640dc50a4181804607040d089ed0d0e1a7c3f88e5322da27fa01bc181004600dc0d08a10806f00dc1d986330cd213f435187f30f7e165201bc03700ba070401183b6830307041df8181004627fc01b805d0382423456581d7152506060e0818115920efe0c086810d3e1fc47298023034215044f643b7876a28820ebc17720d906060e0803700ba008c0c089ff00ea2b1c27e86a3211a2b2c29f8a1683030174764802300ba06040d0c05d006e07041da418193da28841a484fd102214ec29f90591449029627b86a30a861fc43d092b510220a9c3408527092610443478ee907a61e2a011c023014a235402e40a580461a042f8869f0fe61efc2cb83b12579008e1db81d70302068419f802319222492011c3b703ae068419f80a50d4601940c08ac90086008c4f243b78382) (ReplayFast.packedGroup 6 0x1e4576904504120d143af8aee826b26641a088f281db0c5c1118269120a23cc4ae833f125209d448c813512c20c4c11780ec826b09a44798223120a0c5c4ae833f1252001c0a9895f058a1acc09a831284d3088c18b83430682292c502827513e6405c189897d045e09a20a9c6cf02a50c9e34d832706250c5e11183170d660c4c3078327120a23cc4b0821d12be0b14981432786860d04527897d140a0ca4076822f13e50c5e359868104461a7c3f987f11df2394c868831394920d0c4ad430f8d663d143f88e530fe63be4868800a860728941118b58850b09d4111828485130c8403680a110960d141ad8e5716524d0a044c089034e09d4142c3271b41069e0448def0bca069c8228261068a395c30085df20960eb418d41a79e8a1fcc3df91c10d02252c56881f91dc64a0c7a287f30e3e28740d340899bde17c43408bad24aa23fc13a848103f20224771425596b217c451242419e5a067c5f1423d85ee017456682f700ba1a1c34f87fd0ee21512086c5fd067a415c1708291036e0cb40864237815e01b20f8c1f108e64bb2116c0f10d4d081666c880c81cb031405a80e481d71e0c075418b8c1e062a0f6cbbb0c0a2ef20c5c60b177d05f63339239034d058664a8338812f19ec2f880ce80472c240368a6d0046025c4d04113830601c2011cb0f02fa008c359800702c2044c0138b0d089204d40c5833f1581062e01186b302fa044c0138b0d161e001c0b08449026a28620b0c06d000e05f41da816082fb008c587800700da0c0c02e836882c32c3c0aec00700da00fa011c06d161e09040118113961e01b408941099102102206fc29901be0422095c4f702c1019e11e8067061d008e0038ab9161e2684111806d02562c340138f450ffa1dc4011815d1ea20d240fc8912801f088c003800e82bb45ac011412b93423d14095817d0ff904ae111806d0d020d2416d89ea824b1f5440b9265046d044e01b8b0681f324ac0ae40d58b4e004a030c12b212100ee002842a805b0b0c21d8016801f03e40168681043a17ec01d86bb00c2044c34e87fd0ee200fc28785830afa405c013858f0c56003c6b58023008b1a743fe87710ff61ee401f85c301aa17544fb88f900820114116831681ab0d24117892d04aa2422011c9eb0cce23f2007c6810d3a1ff43b887f90e7a0b0c8b58f51069a0d2c3158da7049e008c73b86410ca2035471a8e2f0fbe003a089c227043e00b46f7811303162544410916a822737e409588d081f30184016803f0a1e089c10f85830bf637bc189860125a6176c911889b26e60514132812b040a18844eb406193262ae4567802d0a02298c0169017045e35aa01dc32b051217ec1428583188a072c300850f024a00b49af8993005a298c340850f0b0617ec2be8acf24c2454411792171cae1fc417981131eaa358c60d8cc303ba0d3c3ae866b0afe1604030844f0076035c18280f903d90cae14485fb050a160c62281cb0c0200b41898895005a1a0410e80270baa0cac539891b13ee1404427432b805a170c90b8e57043a49843fe87710ff61ee41a581dd004e011419589eb1916244a195c5d50b1e18ac48a83178a0214bc0fc914f0aea3d447af85f301be21740754313912a2612173c8cf1ea64982144c5fb050a160c62281cb0c020a2410e8027005a26e410e82a3121e27ec16bd3570ccd0a8e10e8039150d0a2610e8ad4850b17ec144802d0bf61afc195817505090a2606189b503950a168708336843b16c410e40b7816e02ec2ad428189062dbc1178a6b03f2247a13ec8d5006d0346068835284f317b4903426f8bd243420e5c1cb0ca9011e2fd8e7713fa011a126cb850c0a2e1a109c2610f0e004428c8ad681a31d8c068402b87e600aa007c00f1ff505860078160807b003c01e41f5801e0a8a006c00f001907b60078f0e82f7003c5f6415b801e1be209bc00f09a904260078f7a81d7003c37f40ab801e02aa068c00f0df901b619180eb02120bd4007802b1606004c02f806d025a2c440328b0f02c22c22036c0d100da00b44f885ba80db37bc4bf8007215e0ba40158449005a1a540158227043e16643d185530912361a016c051027a0c8c46a881e80570c8c09b802d00da03ac01586951f5e0c72015c6fb01d6042459c878f026e00b417a8159025a34ac015413783da0c8c0bd8137005a015c3e68f4f021e04b47f386950b7a056a0f6c17b06463ebc0bd8323026e00b462983a30d2a0bd408782dd02b7373c61f83ff02b505ee191817b03da1e4418b41ed83da1a5419182dd001600b4189873501b20d7c1ae83231bde00b4242885b02e505ee019817a83db0c8c18e8def0746083c169402d805a37bc1ce82d3073a05ee017801f1bde0c8c76183cd079500b60fa83a9074e0e94010802d0066001c19180e1201a1f9434a90d322060fbc71580b50df60bd427a81ed0b7a088c835859f02f6269449a41f586463fbc0fa86fb016a01441f441f589ea084c18481f50b79084e27a85bb03eb0fb41f580bb12fd07b634a85be83af12841f1921083a313a47df41a985ae46720d2c191071506867a4907c833f3cb4073419188860cda0c0c67b0cfa2a2a0bfc6bb0d5d054e0a9914481070074041416987aa089c041413b83322bba099d30525ea281204bc22f0662025a082c32d012d03b6197809681b31bec0768ddb01d2)))) (q (q (q (ReplayFast.packedGroup 6 0x1acc5d9893c82773d143fe87710266088c0ae8681027626dc0a0c2db12ed04ee099869b004e261433388ec808b3d14099822302ba1a042fb85830d36008c0a98045027626dc0138501028101160a98133044605743408199008a073e5a482db144101160cc81531e8a1ff43b8813304460574340869b000e17dc2c1858f004618ac0138045002e29e20cccf45026605742fb858301fd057e16182cd1459054e7a2813302ba17dc2c1800701fe2b1a0a0c7fb0f7203fc29f8e5511dd04ee7a287f11ca60b6c4b88cc9130101162808f450fe21d7472980451eaa0b2c15f813b01fe27ba09dd16d06921fb475484530a96153418082f102b504ce01b80e9800e2b340038a7f06921a1c34f87f11ca6018401f8e1b017a01ea030c23d14fd00e61a48039196609ea008c07b0a1e00441dc85830bee142c0994011843e17dc0e781410046018435d85830a16143c9d18035075602fc32183bb1fc61484154813b0c0218fc320861d03d61b3c09c8055066a004410c8ab1048a137c17280e9001e04d44dc895105462b120a0c50f274600bc01883071d4904ee2188938826b2c149528a6282674e8c16f4061843e143c03083b90bee160c28593a310810186011821d0a1e17dc2c1857d08fa018437d87de80c308742c185f70a16143c05980b527f229dc1578d9904220f1c21993a300c102e62da85f70b4902b613085f9012f0cdc67f84e905761b6a03dc07b1daa02b4099807b01722d8404b803f026a09ac01d8baf00f602e45b080ad012e00fc09a826b007604cc54e8ae905ce273209ac13516c202b404b803f076a01ea09ac13316c202b404b803f017201ec01d8a4682672d8404b803682371ad41b391b681732d8405c80ad012e00fa05ccb61012e02e44c38687015a2664099811b0446057a05ccb610236025c056813514ca197c3fc873d044602e43d68248826b04cc5b0811b012e3d143f987f90e961b7c09a8223056a27ca09ac133059a2d847a287fd0ee21fc47298681069245b45d983730d66159c7a641338236025c0568b6115de088c526833f0331046e04b80ad0266046c05c4133812e04cc01b8b608267025c0568b6115d22a7432f87fd0ee2046c9778bb2823701ec05683b481db0b8499082610eb606dc19e40ada22e01ea01dc03b004d025e070807a8123182c5b7408f84ee09c464c407b812204bc09a80ad011e03b409d807b139a291c574846f153a2e04161867d04aa4a0203dc13b026602b404b8aeb023601ec5024097827604d409980ad012e27cc54f891700f5025e0a0813b026602b404b85310c0612dc5c140978692050405680971449050633d8135026602b44cc898712fa0d242f88866827708d40484135815a024404782350d2a4be40298051147608a2099c0ad0122023c47989591252241409989190612257c0a0895a826723cc0568905011e256425b895a815b023c5ac809101da04cc501813506520c9434a8b5f0cf626bc056829515d504d650181330cf603b45af85ed08521da43f189af026a04cc5af8a0301da0f7c3b28091025e29941ca8aea826b0b347a092a725020d143029045154104ce04893af046a14e205cc1330275024605c8b60811f088c05c8b61026a04bc5af81530c0e0854076808f140a2664563867d14e22baa047c13302a6181c10a813501da28942f78607012219f49408a75011d02464de8091247e40045c142159ace2d020a9c13516be001c565806d135e34648008b5a811f023c4f94135817208745b040b9826a163c02e80b906461b1205cc13500ba3d143fe87710fe61efc14781532382292c4ae89cf01722bb20a9c13500ba3d143f88e530fe63be403683f30ffa0a3c076800b04de25744708aed049a17f4951837103f204ac10a86f702a62e72126c13500ba3d143fc86df0fe60a3c076895d139e2bb45db85ed110e385446a824c82a70d1434b831e826b04d418180ed1406477c2f58b5c826b054c09a80ed04d21a0434f87f30e961fe436f806704462892134c22312fa17bc479868101da236a0afc2db12f9054e0a9806d000e057c11e8a9c82bf001c036802301da057c4cc88f318ee261a0afc2231e8a1ff43b8815f1232299464589f282bf088c076826902be0b0c1a48c751209057e7a287fd0ee2088c0af892884e314047a287f10eba1fe43e7868108060fe475685af0b5a1b041ed42699e8a1ff43b88f5517661eb20cccaef033222f45514153826a09a40a98b5e84d337bc5af85830446421c1ea81fb076226bc5018f450ffa2d043b8915d169a314453e894502bf057c3338a0482bf005c56541358d8a09c411e8323153903b60768269068204d4574815f04e30cb4362415f826a03b44e686b3176209a41a08ae9051e2a7403c8bae826b09a41a0813504e22bc4147830f202e057c009430f84e204d41348341065a2bc2138c269068203b402e82710d8a28f41878aec84e30c8c02e4269826a03b44ac896100ba09a4147892884d30cfc482813512c203b44ac805d1e8a1fc472986b304d20c3c4ae42698d0209c2092c605024a1f048e04135826a04bc4ad834115d504d6097813501da1ad435982691252256403e89050626246403c834912ba4004104895e862703b4134895906120c9434a863d12bd09a6097813501da1acc1a0832715d209a418483250d2a18f4577426994ca) (ReplayFast.packedGroup 6 0xfe22f800d043e089c111808f1e8a1fc472987f31df2010c022803f0d6601762e6890a807f023c10f8223007e477c1f38c5b07a9016e0cb83d4808b034c02240438d363cba020ca1b0b8243c44a6400d808601040068457148600ac92a8c7923bd010e020800d08ae00ac7628c7a8083012c22b800d0082010c015805b12ca3d143f987f11df2394c02f405b80ca00ac33c805b1e8a1fcc3dd823118f5016e032802b23be0d0c52989f500f22942021c00d24a9010600684570056010402d92550085016e0318c7a808706e48a0802b192501060dc800d08ae00ac01f8a9506c61a743f9879900ca0d940158d3300820d0c02e8a40808300ac0218956801b00ac5b2800d00e6026c17b852f1e8a1fec3dc804b01560d1408e81b9014a01042a192b520f63954309861103ee016a055c00d0136279402880a580562d3a04dc03f226600ac07485fd08ae026c300914708f211ec64087b70536109204dc03f0d9e395c1a2813e80e7115c92484571e8a1fc472987f31df200ac02fd0d112c500367a287f11ca61a04025800d05ee01cc30692c112f63b3c2118549059e0b0402dcf450ff21cf41a987610156017c02d824a80e7012c22b800d1e8a1fcc0158073095613f404d8da11511026e01589670a5e1a0414288db04620342039c02b0096046c006c02b1e8a1fe43e7800d15560b445de405d8a5e150c0ca819d09e50036015800d0281012e025822300e613f435187f30fe21fec3cc87a71ca61ee402e807b0a7e34bc24a8eb716021ddc84988110e1a075422682a701ba2124055405d80960174476808984fe21e49d1809a80e70174476804b01b226b202ec08f00960224359807300ba26b2039cf450fe61e64039804b01121c3c2d983e70a5e13f422083d50062063c0cb850f076212d40878147079a3d1c0c78c7d25d901ce03d80890e1e0f9c02580730f5226b2044c089068625da044c52f23bd01fe1c3842080bb023c06c8ca10446477c1f380730e1d012e01589b0808b019409083bd0fdd00de292839b00c900ae0158ec5011100ae01b8f450fe61efc678802a806f02242c7869b00fe012c015862b0bf2098401b8ac91e8a1ff43688371201e250a01bc07f0bf218ac044869b208a1b448368345237a403c501817721ce01ea015c0bf011201fc02e85371d92037c21b888511162b245678f450fe61fc43df8e53006e150c95a934f0c022b443bd80a5008a047c1d88fb90d6200ac09540a5910a01ec94a80a50255037e044805d017e082c569405d81be017205fc0bf06c600fc06fc8d5011102fe1b180890b1e01fc0259045068a395c300877b017e037c8ff807a81bf37bc9458080817f27945aa4089806e022406f868100fe17e47a287f11ca61fcc3d3904504c241b41a281771cae472c300853b0ef6177c213903100f60a1c0c78221017d0226044858f1b420b5206fc089169209e45a2408982f2037c56380e112820d04340858f0112236a06fc0e1011e0fcc03f821b04423d143f987bf238205e4315819901be069c41a87a9010201ea0d3cf450fe6163c1a081a705d5037e4a588b501bd0666296807f02f2086c7a287f30f323d3c7ae810f0c69037e1a087fd0ee21fec3dc84fd03f2395455e836f06ea11140ee80de82f31b3c03f82e1226617f4997832126f202841bf81bb051101fe03f825f0381059e28d807a80ff01fc0b3827d0b1e019422e91de82cf059c070803682cf01fc2c7805d011201fc2558f450fe601947b2407f806e03846b6403b80fe00ea0aec2f704c62dba0a9c2d90b8e1c64130906d043608841e24069835a01a209fc32d034900362e1803f06c629fc0a988ab0c0a19e4185813f180e47d4351829908ea14ec29f87f30ff2003403d87cf0eaa41644a38d85272e4c4c5b1415389fa3b145a141418c0a4ad45a7411b91aa2e32068cf450ff61ee45d2868511d60bdc3bf89e5256a41ec75682a70236184406e82b901a104ee45d812a826737146e0850519f1022e045841f00450366621808f80da003a02ac2650835011624c93690a22118c02a400f826605742c18def0d36011400785a1044e087c1c3812d20fa4a5a007c045026605746f78223000e1a6c00786810d3e1fe43f887fd0e7a394c3b8808f01b22b4c2c18227043e0e1c28786770bee37e41e6800705d219b4011813b058645ac7a8824f04920d140f9806b04561b4423e86bf1b4614dc203925f02f104ee28785f70b06001c4fc916d0fda14ec30092d30e5615f434c8a5b02ce054485540d9804604cc003815d008a003c6f785f71bf20f3404782230d021a7c17480d905b60b3423e84711b4503663fc86df0fe61d2c4ff850f00ce35b40c18eca811f088c4c989b70d020502022c08f008a04cc0ae869b0b7e089c011850f01b23f341d040458266089c0ae8223000e0bcc7a287f30ff21d2c36f804500f604ec047899313fe2b4c03382b71ad9023e01180070266088c09d8f450ff21cf434d8027001e497c326901705ba298c4c989ff1ada2b3c8ef822f1eaa023c125413b8266087c113815d008a01ec7a287fd0ee21fc4729869b044604ec0a9802702be199c0cc415f93da322c48a41538276011403d8f450ffa1dc43f88e530ff21b7c3f9874b0266088c0ae8227043e1a040af81cf02a60bac0cc89ed056a2a120ccd16d002e14ec3cf88fe82a7)) (q (ReplayFast.packedGroup 6 0x3d3a0a9c2230e1602846f7815301ae219c05e4165868205920c2c2610446065c0228345021b07f40ba40a1800e0b8436780a1008a04340c2825b0332066c0f1904c83370284022810d030a096c0cc8201071d0666899879c830b0b8408685fd222e2f8a086c0a1008a094c89982e10d9e17f423d8659016a1002050c10d065a451c23d847905c21b3c2fe80a1233a06a411681bd052104363008223032e043412887c882bb061403d4001800205720cbc00116d1054e000815281230004048419580020a020c9c0010545062e000880082f3000423b409d800202720bac00116dd05ae00087fe82bf0004415414780020cca0a1c0010d4105060008388827f0004405413b80021c4a09cc00105b104ae0008716824300043c6411f80021c0a08ec0010e65046e0008718822b0004177411380024ab2088c001257d041600086ec81ff000446e40f78002234a07ac001153503b60008afe81d300045a540df80022a1a06ec001145d03660008b5681af000456a40d180022dd205fc00111ed02f6000894e815700044b740a78002243a052c00114d5027e0008a908137000442c40978002298204ac001141d023e00089fa8113000455b4083800224ca040c001137101fe0008a4480e700044e540678002260a030c001133d017e000898e80bb000448f405b8002271202ac001172d012e3d28e53206a3b5a022c00116e500de632807a8057062c0f64019893201ea006c071014d00060068019000201ec0158f44800300640008223011100ae3f88e530056109c642906a80574bf47a240198002011402a8019222e0ba200cc019222e000200cc02b00aa1a6c7a287f90e7a16e40228037011e0fcc0008193001a170c0258def038e0a8405e8d4302862eb41278019066e33fc6b884e905760a4c106825721ca1d1403886e5009e158465340198ad200646534055808a00dc0478001001a015402d85f5017a001404b405b801a17d40008def04a614d40a18bad000a32342478337067a19d43388357036206dc2718b2901ea04e46004055808a0004006805504a6001419b833d06ee06d417a4055808a00040028037157d011601b8001001a011407683b4808b003413085f90002064c025869b0b72021c7a287f90e7a011489d8055012a41b401c811314150156130826b0b860af41468249049e41141bb86f31ae901160068037076a000201bc0e1000300340008275008a015410f8227001a4e8c7a287f3011e19e402d80370f75016e5978054808b01140068055274600042c187d304463d143f88e530ff21b7c3f9874b011e0fcc358805b16aa04ec5b6405b8d6600340258c6100ce3af45114055808a012c0008f450ffa1dc402a802b001a016c2fc869b0da21afc2dc805d0a660c8c02882051bc1017646a8538808b01140008221044600342fa8f450fe61e9c015928f00ba01ec19188d500a23d3c08c8539245a154c2838de51bde109c757823a80bb011410d8221001a37bc040405b8056016a022cf450ffa1dc4025802b00aa011402dca27128e322c56640458002023c022800c80ab003413a8000808b4e8c020c21f05a600fe01883d51759005e99786cf17110006000832d00960034047803f0446000400b8025044e011410f8583274600d437885f707c23b14020807b202e004c117893d0c1201541a189ec80ab012c930800d01fe25544468900808b020c0004039818e0152012c58327460f5436785b3085a039462280250191005e000803f001a4e8c0478169002e00fc340800d00962db44a4869f06861fcc3fc874b0dbe019a00bc03f044628a2000c03f04461a04000892d00b6005c4fb83991411005e00b803f00021a040228acf001a160c2fb804b007217bc5b64045801a29a416d8aae802f00fc1118001001a160c047908703f60ec40228acf1502019402580170ed21dac5a287990fea05aa02dc001007e088c006808f0096010c0fd805b008b01144fb405b85862b3a022c92d1212282417d8a368087010c52d82cd1411010e16182c515f1000601f800d202e087c11382230b064e8c047804b24c21fcc3fc87fd0e7a1dc40228043045e092c03f80011402016c44680170fba24c42c38e1480b700fc1118045011e00349d190170096010c11780130b0649843f987fd0ee21fe439e824b0002035c03582f30fe21d7472987cf0d020fcc47d805b1dc228341a783510c16488498385af0cd6113c18284cd2535016e1a4924f060207cc04f4001811e089c10f807f01ae004c179822307e61a6c84383d50b66456c07b8c9d198600040df86e31dfe045408881a31c2a066c13b8d6b249e4f02021c04b24c21ff43b8803f0446010a022c03f0446012c69092610ffa1dc4021c15f14c500fe021802b009610f4082803e808700ac53f403f80560182007d06700f5003601f8ec5001a088c021804b001e09fc340806516e23d2c7a287f90f9e01144b68c7305a2296c1a1896a808b01145b5888d145501162b993b11451003e13f803f008600342fd800f20ae14e46f7805a8087018c01fc00d007e1794021821f044e023c8ef80d3006d010e006803f0bf6010a01fc00d0446023c7a287f11ca61fcc77c803f0d76149402285b302ea017c8ef827f00b9017e7a289a70d02498c2f14045801a14941118b7123be0034021c22304fe0034111892f0095) (ReplayFast.packedGroup 6 0xf5401f821f020e040c16985a9118a05b2030c175008a01b404080610bd6023c0e6809480c301b40a38057008a183c03c810880af011408e870b0256011e3ec833b0fd500ee0228def000e1b3c01d8197025605d4307862e807700cc8a2820b1d42063c1ea40378066082c0084033806600dc0374033806e00cc09681a0806f088c01d8235006600dc0a0847d000e04841748da2806f00dc01dc5a1143d00de096907d025a41cc35d80330bf637e411a8047004e02a401b816d02e2139420281e52046197201bc033025a17ec6fc83c320e606e42cd8149006e00ec9d1808480771aec7168aa708fe18a45734037817609b2019c0af046a3b2403a80331d8a051a017c02f00cd00ce7648235032e05d42bc80750236125c01983b126a500ce08e8920805f0d0c05f4021800a17dc00c401f800a003400c85f704fd006688b807b0126007c0308037003203a433e852900f6006c00f80ed14e205d200fc01b00f6050c00d80e1003e02240068121006e006407485290cfa10d403d401f803600340908037003203a429482248037003401d8004803314dc6f78b2d000b008401b8019222e01ec0cb85f10cf6003400d80e9091a001409080931cb6094419e8177005d00160108037003603a4006807b032e17c40028337067a0d140bb801e805f14fc473401f8a7e31c424a401b805e015c00d801f0a6e126a010c00d04fe17d435e802f0042006c00f8019222e01ec0cb85f10cf6013c58e812103e600cc049c33f01ad00ce35b877106ea035a017c00d04fe37bc0198037005e08a2019c00d04fe445c2fa8121003201ec0cb85f10cf630b419b834525b6035a017c02f0066162c042401980ca003413f852701a60062042c03504ce076c2f08461108d01ee00680dc80d3211c8974019830e00640988537030e01a450989a91ee500ee01d827e806f061c6f781bb001a09fc03d803703ee05441008467100901ee97d833c806f06ec006827f00d2284c01b81e7022e00d201bc1bb006e05440f28fb6806f003413f807b037601a4509808503be208c01a8f2d067a00dc0de85d922d20a0a042c0c903c60ce203dc1ff040d01a60df81ed040100e60388002801f088c0cb9045066e011408282510af6003c77c87e3032a034401c8630801f00e42e4400d801a061c034800d0376061c091814b012601ec0078151040202dc0d6400f801e0d141118197010a04fc0c6400f801a003a091c00d0376061c36886bf0672088c0cb8085027e00340dd8187068a060c12e828b038607140f1818d02a208047db81bf037a048a0c6c045084e49f40ba412382463a3a0c1c18706790216006818720d90036006806901a2003404280450c0a088c0cb853f067a094482e84da810b41b4006c0e10366060c0bb8085044206341da800d2089063629f804501be06d440a87a725be14f40c641b58a7e4b9c06841b382ee028429380d70366038406f41b386924cac873818c835b06fc0de8221094501ee0db81ad00f501a60348338835b07040e38874832b034406b82cd0101063606c8ec901d105460c381bb040903960819370815b26dc4ce899b108a07d40d640398c0a0342011c0231bb500460d980110b66160c0db9169274600e405980ad03da001c7968339031e00d41338cfe815b00e405880110b66160c0db9169015a063c00392ec815b4e8c0088fe304ce16cc01a8007002208740ba80e50b0606dc8b4821d20d618041118689015a0f44084822f0b5e1f3c40c87ed01ad042610e808f03260292056c5a108d900e608493a3015a00e421f818d0191042630d81f720d502b62c193a3015a05440c6810882a306dc19e821104ca00d406481ed256e07ea056c583036e45a49d180ac81cb087404040ad831e00c401792ed12060542008c583036e45a49d185fb0b4a00441dc83d5031e0ce419e80ad1e5a13a40cf81f103f601ec5fc8ae6815b1b3c0da80e5087d004610e80270bf6160c11180070102004435d8c450396180403580a7012a0b5c047406b843a064c06b4011843a17ec9d18583043e001c10a8175010206dc3448223004e169435f801105e6085c1cb816720d614ec300863f015a01ac3618175102e207439d8771049608bc0ca808f1ea2029210bc1b7031e2c4a10ac1b91bf231fa106c3f307ad008e1fe80228417140c29c42098a06156203dc51d00f5081628f807a8403148403d41fb8a4601ea0fbc43100f506360c6807a83db10cc03d41d58a2601ea0e7c51700f5071e2a7807a8383154403d418f831e01ea0c3c18700f506fe252807a837b129c03d41bb8a6a01ea0dcc53300f506de24f807a81cb02ec07241b58d9e2dfa014c5b3005100e605980388173160c05c41b18a5a0f620d6c67b052906a60ba82172089069e1398622804b03740408769004a035c0d1c09d1ea100960128006833b0d0c33e80811676035a0afc0d90cfa034406e83830f364c9c7a3411d82be290c08e419b80d241120ccc0a703f202520c2c0070139054e20e83f7004504361c68022815b0b940114069815a23540a980ad021a088c0cb8045030a02842fe8def048210bc034833d076201ec0bb918f0f7a495c06c4153815a061405085fd1d920902086c0ad11aa028410440ad868a02846f78223032e054c0348199015a0434022419981c2054e0c28345014217f412081530cca))) (q (q (ReplayFast.packedGroup 6 0x37bc01a86af000a49ac12c8f1f21aa1aac3398671002a08fc395801b160a22e42b181e080370d1419b93a10c3e064439589850026038c541860f1501005620784151c8e0ebc42981728023058c7664007825e0002002c001000a4ecc0008011002e0054002800700da0cc417a8053046a046400d86fb01622ce47ca86ad02a64bb435d8673212a31aa00dc00106620054002801d1b9d0046000833105ea014c002800700da11f455386cb043a33fc00893a101820c541e740179daa000200ac001066200040029359000a001c03682a107de32fc71580b50df6039c24540058002001c036800506623b5400d4005800237bc003806d046a0cc47668ed50232001410e8223079a16842cf859909a2005c2d482e3003e1afc3529179055e11f405a86fb0029007e00086bb0d560a74259400580020cc40028add0d5500160008ecd1bde0cc403680071daa005c67f821112064e8409480c1002208d42dd836b0009006e00c869301e605342dd92ed02163f7200cc2f502b2055c86a8160802f02cc46286fb02e50046003806d033e0642002c0010d4a1a4c00881890cb205cc0788004802300043528693220606ac92284b2801b08d400040059c56347c2594001800a088c0008033001a150c06c400d8022003406b8005000208dc1a480de801b001400f8001006608dc43480af0d8e207440d87710f720614002801f0022051c08e8001015e00cc1b788070add00160028011001a004400b80d70022046c0a3811d032e19ec59d8080802f004400b80950692023c46a8000802f005c00880d7023604740cb867b019e00440bc4017823600440cb867b012a219c0534015821a168404540119d8a0002007c0c31da5000600b8001008a1814074867d0036003c00c80150022008403f868b0a863e247a3810f0f2d008600f80190022000402280e90cfa0054010939f0179008600b88150c4a0362000c01f01d2006c00c80170c56003c008815f001e0cb413a80bf0002017200dc01f02390066040800f00c6037c00b8223032e1a3409281a90089005e0688019001e001c0508def007e005c10f82271081005e06880190042006c00786cf002a005c02d80731e7e06c200bc0d1001e006436781a5001e005c05080230002023a011c345002e065c00d8175000240ac4ca80f48043005c00d818b00021d9a00bc00f014200841aa80168043003c00380a100364cbc0878041001e1b3c00a80f700ee06c407f401b801e02840084019865a003e00680150032007c08e800f00aa02ac04b80ed068219f44db816b11c5003e0748019003e047433e801b0106047c0078147086a029a00dc01f0032005400d811d001e067404a401b8032003c090801505d61f8c86381748033003406b80150036051c08e80190e16020459d80dc803303a400d8081002a035c0a3867d1bde006408e87bb0ed2068a00cc01b0022029c03f854300ae02540cc8311237228740474015804604ec08d80dd01d204442c183e70bca020400a853f0032082c0149057210e0ee406b8afd0702037a00ac02302360f9c09d80210376009c1ea815d0029008607480230222046c2c1813b0052421c1d880250f320044010402980da001c06f80d7013a2f1c00880d88047008c050800c8047088c09c402181d2019407c91ad01b100760118c3e801b088c00e8197008a15ec2f4800d023a00840b280d68043003405e401d8336003e010800f20da0074081805300590076010801d0eb609840079291208a17e404382f5061a2b6c897917906350076010800f003a00a417a402d84c24a442fc8087007100a68368261252217e40438103009a00e200ec021001e41b413092910bf2021c0068029003a00c40c78099016a01a2014d045061a084c0278070801f003c796800d004209842fc8be30042098455f4021804200340144021804203441118197008a15ec082867b001a04743ec87eb0fa2394c3118251001a047419b81a7068a1a3402e80a506f6017a014c0bd0682035a010c223022a187c2dc823280230044010827e802300a40318011005e00dc1a1802d00b900de0148011005e018c01b40118052018c0088067006f00b40474011806605d40148063002200dc08e803b010229c4117867d013d00ee0198011005200dc2f7817500c602443449017000e0474262803b00b6026c05f805f0cfa38547c48e610f961f8c0ee834f008e0b2451a85ab0b5e11142bf80eb0419011e2f78630807729c41628bcf0ae22f4201bc063136e0224016c32d000100a60ba80111bde04740a3812105d200a4016809701da01f40cb85830fa600cc02a867d01da025c090808902864a02016c011006e19f409d802c806f0044090814702ea00cc02d8ac706fa40045e0809e805b04840ba811d028e1f6436f90c6805305d40228113022a187c5ea8046802300a401d8011006e094a008c061005200ec00885831bde00cc3e9802d0b6600fc025906b0c0201ac040404b828a13a4423402d82ea020408e802d030a2b1c56280a5212614fc246804b0f6500b6037802d0326027c5378601091a14fc0fc814f20d501be02e802d01050186014803b0b0600446f780a70a7e015c04a83110fa6023a02bc169000d00ee01981750236065c385811d0076430c3ec403b81ba0d0c05e40298076051c6f7803302ea015c03080291d42) (ReplayFast.packedGroup 6 0x18c00a8f5d136217b4007886711de42d44784007800200140368a7500020014031830905d226dc0068695002a4be40878ebb027a01441078007063a055c6878d0300120b1c0ec400f933a4cec4cd4009958e13bc5644007800e42d45958ac8800f2b1c0fc88ee800b0004002926b000200440028009001e08d400386211bde13a41b08ed10c4e07a417a91871d46043c08c890303ae2d4400e8023002f00049d086f101710046000800524d60004004801116a2005c0078015000e08d46db801909de35ec56382cd1725004600b800f0486004c00280011d664d647608015003206bc0248e7d00220aaa00cc015241e03bc1554017800200545eb80050012262c346801700663b040e993591d6601944ce89d51b6e26dc8778f2b03b241144ee40178002002400a8b51046a43144e04009800a000400782430026005400484c51d823c7c9ac8eb30d76005c7688019214a36f494382a507ca104c804840f09ba082443a8c311b5e36d467080cb2726111c7e786e119ee1dcc0e78bfb1b65006600a80c5039207ac0f781e5121a189c67b8ce11a0e35ec6de928701fa036c14b840f02b6111c6da4017800200247608693001e075c00b86211bde0d8417a8e8303d23a8c0298870802f0004004801726b2003c1218013002a36dc9438db9081e121a00bc0011e3e1ae475981d3001e189c30f83e508c248749d085e0801300040078015002e04bc93580090c4e13a4233846506f10026000812f002e003c1218013002a00649b4800903a2118c2ad82031b7a36dc6d98fc10392341c152844d1b5e00f46dd841318610026000801700324da4097800f002a002486a862119ee36cc6dc850503f6081433983588013005c00c8015003a00246db8ce1099236e2004c001001e090c00982a526d204bc274836107e23f040e481e903c60e9c0fd81330a7e377c6f28dd31a22104c226803d001100766768de70992378a00cc001025e003c1218013002a4a1c31081d1003d005e00b8001001e0054097926b0c4e116c27484670049005e000800f002a0064097801d0c42005c6dc8db70ac636ec2078db48033006400ec001001e090c0098015025e074494384631b76080c20782aa8033005c9b48019003a377c6f2856b081e376200ec5650ace37842078dd680330004097800f002a00746de80191a290076000926b025e003c1218013002a0074209840f10260084012cdb9090e36da010c001025e003c796836105da07240f1920b19a605ec602401d801e00546dd8d130033078c1b04017801e090c0098015234e4a1c0008013025e01642b2836103c6342c2d38d14801f000406180c7003a005c77682b30576004c002812f05ea3b5409488c50042003c8fc8019004a1cd402c91a71cfa15949e2402580020fc41d39369082605fc0b3401f802601648d384c90f6100660008017000a04bc76a88c50186007415992ed004247e400c800f02ee0bd4094810f031e08d493582bb055a031c059801f16a2009435786ab082639f420c8671073e008c825925100861f844574023802a008a012cb51002a1ae435d81db004e19cc0b393690049009e5a8801525b200961cf8023a16a12fa010c001000a04bc17a81291daa1a4c78f81b703a61ae41208fc8803f23d44ce817d1315005e0008015000e005c4628d07066e0bd4002821104b23aec6db8759002a003c2b28db8803b0004061800705ea4bb476a80e4802b00040978001002a0d1434a81008037000453a806c802b000417a8053068a0cdc1088339020600146f780150de216d443b92cd0d5d0056000800524d637bc17a83450672040c19b821100a600d4395819127423aec13580150d760074352861f113a126c1c9801f0042004c11782fd004612fc00d8391160a13bc5a8401b80020014935801d068a0cdc9d082f50e56064430f801f04223aec1358339020637bc00a86a5113a014c01a86bb0726008400982fd004600ac33d849b097e08bc17f82f91b42403400d81590032022c84b887b08d615dc2c987bd0cde0d242568af905622bda011c01301c605646764021869202b200fc001000a0d1419b93a124d6094400f808d131a1f244c4401f800237bc00a86bb068a0cdc10882f50672040c00e86a5113a126c0c093a1000a49ac6d0861f0322043c3958013003e05640718ed501f6049c21c8afa803f00041a283370e56004c17a80531bde0ce40818211006a005400e86a5113a40349d0800524d6187c0c88391003e022c84b911b0042038c12387da80432fd461a80cd09962d4200fc0011bde0bd41a2833902060cdc1088053006a005400e86a507221aec44e849b03221cac0b1813514f213bc0b7401d80020d1400a801b05ea0cdc9d08191000a49ac395833926b21ab486a867f0c3e33ac3a1801d240636246f48dd502c6113409b8d12803b26dc4c681251361006e00082f5066e0844002926b1bde0ce40818053006a45e41d583a50d4a0fd200ac001068a0cdc17a82111d76096402980c1000a49ac6f78339020600d43958f1f0d561abc35f90d50ce619c4292800d047e005400d84130832058c259842703aa007429f88b8803b0d1419c90d505ea0cdc1088ebb04d64e842b4810f04a205dc31b84bd003a143484e836714cd00765478eb9152d006e00082f5068a0cdc1088ebb00a6030435f83390206)) (q (ReplayFast.packedGroup 3 0x14c08c807101460c6400682bb2742000a006c001000a0c24043806d03b608e43bd80168013006c002400780020014184861f0012001c031806d0d2a003453a8e510d724be40298bcd001e086c1a3889d09fe005418e83190026056404580cd048e2acc008401580020014184861f002a3cf48ac4011802a35ec6c58d7f0fce0352007c001000a01b4003800d25f2014c53a83090c3e018c34a82e91f4e0c7400981590c16038a006c001000a0024006806d002a29d4000830900c6038497c810f001e07f42ff400f974a2e340aa829e80130144002400780023b540008007000a086c006822315520bd40878309136e) (ReplayFast.packedGroup 0 0x4198800300160012001c001000a0c2434a80091ca21ae400392f9010e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29079 : (runProg 6 (evenMask 217) (s29079,get4 s29079 0) p29079).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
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
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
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
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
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
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h38 h48 h52 h63 h64 h76 h82 h84 h90 h93 h94 h102 h108 h115 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u112 := (R u48 Z2454 48)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s29079 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z790 76),Z5237,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1829,Z6772,Z1829,Z1829⟩,⟨Z2825,Z7798,Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4350 u115 115),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1101 u18 18),(R (R (R Z5459 u38 38) u102 102) u115 115),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R Z2079 u102 102),Z6892,(R Z2079 u102 102),(R Z2079 u102 102)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u65 Z415 65),Z4927,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1362 u28 28),(R (R Z5653 u38 38) u102 102),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u48 Z2259 48),(R Z7421 u52 52),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3412⟩,⟨⟨(R u93 Z628 93),(R (R Z5068 u84 84) u115 115),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1649,Z5762,Z1649,Z1649⟩,⟨(R u57 Z2522 57),(R Z7691 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3915,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 (R u82 Z907 82) 90),(R (R Z5258 u38 38) u102 102),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R Z1868 u108 108),Z6821,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2873 u115 115) u127 127),(R Z7832 u52 52),(R (R Z2873 u115 115) u127 127),(R (R Z2873 u115 115) u127 127)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4515 u38 38) u102 102),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1145 7),Z5484,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2123 121),(R Z6982 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u90 Z476 90),Z4979,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u90 Z1421 90),Z5676,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2346 u125 125),(R Z7464 u108 108),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3455⟩,⟨⟨Z667,(R (R (R Z5127 u38 38) u84 84) u102 102),Z667,Z667⟩,⟨(R u65 Z1694 65),(R Z5802 u115 115),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u82 Z2602 82),(R Z7723 u108 108),(R u82 Z2602 82),(R u82 Z2602 82)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4130 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z967 u84 84) u115 115),Z5279,(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨(R u7 Z1981 7),(R Z6847 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2913⟩,⟨⟨(R u71 Z329 71),(R (R Z4546 u38 38) u102 102),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1189,(R Z5593 u115 115),Z1189,Z1189⟩,⟨(R Z2187 u122 122),(R Z7097 u28 28),(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u63 Z3231 63)⟩,⟨⟨(R Z518 u12 12),(R (R Z5002 u38 38) u102 102),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u62 Z1516 62),(R (R Z5709 u38 38) u102 102),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u48 Z2406 48),Z7585,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3517⟩,⟨⟨(R Z701 u94 94),(R (R Z5152 u84 84) u115 115),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1754,Z5858,Z1754,Z1754⟩,⟨(R Z2718 u84 84),(R Z7742 u28 28),(R Z2718 u84 84),(R Z2718 u84 84)⟩,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4206,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u93 Z1058 93),Z5310,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u71 Z2019 71),(R Z6867 u52 52),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z2936 57)⟩,⟨⟨(R u71 Z361 71),Z4633,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1223,Z5615,Z1223,Z1223⟩,⟨Z2235,(R Z7248 u28 28),Z2235,Z2235⟩,Z3351⟩,⟨⟨(R u76 Z580 76),Z5034,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1604 u127 127),(R (R Z5730 u38 38) u102 102),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u48 Z2458 48),(R Z7614 u108 108),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3610⟩,⟨⟨(R u71 Z736 71),(R (R Z5185 u84 84) u115 115),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1792,(R Z6721 u28 28),Z1792,Z1792⟩,⟨(R Z2770 u125 125),(R (R (R Z7764 u28 28) u52 52) u108 108),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3876,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u76 Z801 76),(R Z5242 u115 115),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1845,(R Z6791 u52 52),Z1845,Z1845⟩,⟨Z2829,Z7809,Z2829,Z2829⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4427 u38 38) u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u82 Z1109 82),Z5465,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2083,Z6896,Z2083,Z2083⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u65 Z428 65),(R Z4932 u115 115),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1372,(R (R (R Z5658 u38 38) u102 102) u115 115),Z1372,Z1372⟩,⟨(R Z2318 u61 61),(R Z7445 u28 28),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3424⟩,⟨⟨(R u93 Z637 93),(R Z5096 u84 84),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R Z1653 u94 94),Z5766,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u121 Z2550 121),(R (R Z7695 u28 28) u52 52),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4055,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u82 Z913 82) u84 84),(R (R (R Z5263 u38 38) u102 102) u115 115),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R Z1893 u38 38),Z6832,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2877 u115 115) u127 127),(R Z7840 u52 52),(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4524 u38 38) u102 102),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1158 71),Z5495,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2131,(R Z6996 u28 28),Z2131,Z2131⟩,(R Z3119 u122 122)⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4983,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1427,Z5684,Z1427,Z1427⟩,⟨(R u62 Z2354 62),(R Z7481 u52 52),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3470⟩,⟨⟨Z676,(R Z5132 u84 84),Z676,Z676⟩,⟨(R u65 Z1701 65),(R Z5807 u115 115),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2634 u52 52),(R Z7729 u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3737⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R (R Z4145 u38 38) u84 84) u102 102),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R Z5287 u115 115),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R u7 Z1990 7),Z6853,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2920⟩,⟨⟨(R u71 Z333 71),Z4558,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1198,(R (R Z5599 u38 38) u102 102),Z1198,Z1198⟩,⟨Z2196,(R Z7154 u108 108),Z2196,Z2196⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u76 Z523 76),(R (R (R Z5007 u38 38) u102 102) u115 115),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u63 Z1560 63),(R (R Z5714 u38 38) u102 102),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u63 (R u48 Z2411 48) 63),(R Z7589 u28 28),(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,Z3525⟩,⟨⟨Z705,(R Z5161 u84 84),Z705,Z705⟩,⟨(R Z1761 u102 102),(R Z5866 u115 115),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2741 u61 61),(R Z7749 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4222,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1072,(R Z5438 u115 115),Z1072,Z1072⟩,⟨Z2024,(R Z6876 u52 52),Z2024,Z2024⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z365 71),Z4679,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1230 u84 84),Z5626,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2239 u108 108),(R Z7254 u28 28),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3357⟩,⟨⟨(R u76 Z589 76),(R Z5047 u115 115),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1614,(R (R Z5741 u38 38) u102 102),Z1614,Z1614⟩,⟨(R u48 Z2467 48),(R Z7625 u52 52),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3615⟩,⟨⟨(R u71 Z745 71),Z5209,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1813,(R Z6729 u52 52),Z1813,Z1813⟩,⟨(R u62 Z2777 62),(R (R Z7768 u28 28) u52 52),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3880,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 (R u65 Z843 65) 82),(R (R Z5247 u38 38) u102 102),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1851,Z6811,Z1851,Z1851⟩,⟨(R u63 Z2839 63),Z7818,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R Z270 u38 38),Z4447,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1126 u94 94),Z5471,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2093 57),Z6900,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u57 Z3033 57)⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4953,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1377,Z5663,Z1377,Z1377⟩,⟨Z2325,(R Z7450 u28 28),Z2325,Z2325⟩,Z3441⟩,⟨⟨Z647,(R Z5115 u84 84),Z647,Z647⟩,⟨(R Z1658 u94 94),(R Z5779 u115 115),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2581 u52 52),(R Z7703 u52 52),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4078 u38 38) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,Z5268,Z935,Z935⟩,⟨Z1911,(R Z6839 u28 28),Z1911,Z1911⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z7848 u52 52),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4534 u38 38) u102 102) u115 115),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),(R Z5501 u115 115),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2157,(R Z7000 u28 28),Z2157,Z2157⟩,(R u62 Z3191 62)⟩,⟨⟨Z484,Z4988,Z484,Z484⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5696,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u62 Z2367 62),(R Z7486 u52 52),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3501⟩,⟨⟨Z682,(R (R (R Z5142 u38 38) u84 84) u102 102),Z682,Z682⟩,⟨Z1712,Z5824,Z1712,Z1712⟩,⟨Z2703,(R Z7734 u28 28),Z2703,Z2703⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4151 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,(R Z5298 u115 115),Z1023,Z1023⟩,⟨(R u7 Z1996 7),Z6858,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2924⟩,⟨⟨(R u7 Z337 7),Z4582,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1203,(R (R Z5604 u38 38) u102 102),Z1203,Z1203⟩,⟨Z2212,(R Z7172 u52 52),Z2212,Z2212⟩,(R (R Z3315 u112 112) u127 127)⟩,⟨⟨Z532,Z5012,Z532,Z532⟩,⟨(R u63 Z1572 63),(R (R (R Z5720 u38 38) u102 102) u115 115),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2440,(R (R Z7593 u28 28) u108 108),Z2440,Z2440⟩,Z3533⟩,⟨⟨(R u7 Z714 7),(R Z5169 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1765,Z6445,Z1765,Z1765⟩,⟨Z2749,(R Z7753 u28 28),Z2749,Z2749⟩,Z3801⟩⟩,⟨⟨⟨Z164,Z4322,Z164,Z164⟩,⟨Z1080,Z5445,Z1080,Z1080⟩,⟨(R u48 Z2047 48),Z6882,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z369 71),(R Z4912 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1251 57),Z5630,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2244,(R Z7283 u108 108),Z2244,Z2244⟩,Z3375⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z5058 u84 84),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R Z1630 u64 64),(R (R Z5747 u38 38) u102 102),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R (R u48 Z2478 48) u64 64),(R Z7641 u52 52),(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,Z3619⟩,⟨⟨(R u71 Z751 71),Z5213,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1817 u115 115),(R Z6746 u52 52),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u62 Z2790 62),(R Z7780 u52 52),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3884,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),(R Z5253 u115 115),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1860,Z6815,Z1860,Z1860⟩,⟨Z2848,(R Z7825 u52 52),Z2848,Z2848⟩⟩,⟨⟨(R Z295 u102 102),Z4478,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1137 7),Z5478,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2115 121),Z6963,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R Z3069 u115 115) u127 127)⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4958,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R Z1389 u89 89),Z5669,(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨Z2339,(R Z7457 u108 108),Z2339,Z2339⟩,Z3447⟩,⟨⟨Z657,(R Z5119 u84 84),Z657,Z657⟩,⟨(R u1 Z1672 1),Z5790,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u82 Z2590 82),Z7713,(R u82 Z2590 82),(R u82 Z2590 82)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4099,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z943,Z5273,Z943,Z943⟩,⟨(R Z1921 u102 102),(R Z6843 u28 28),(R Z1921 u102 102),(R Z1921 u102 102)⟩,Z2909⟩,⟨⟨(R u71 Z325 71),(R (R Z4540 u38 38) u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),(R (R Z5587 u38 38) u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2180,(R (R Z7032 u52 52) u108 108),Z2180,Z2180⟩,(R u126 Z3201 126)⟩,⟨⟨Z505,Z4993,Z505,Z505⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z5702,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z7578 u28 28),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,Z3509⟩,⟨⟨Z689,(R (R (R Z5146 u38 38) u84 84) u102 102),Z689,Z689⟩,⟨Z1741,Z5833,Z1741,Z1741⟩,⟨(R (R Z2714 u84 84) u115 115),(R Z7738 u28 28),(R (R Z2714 u84 84) u115 115),(R (R Z2714 u84 84) u115 115)⟩,Z3762⟩⟩,⟨⟨⟨Z88,(R Z4181 u84 84),Z88,Z88⟩,⟨(R u93 Z1051 93),(R Z5303 u115 115),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2012 71),Z6863,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2928⟩,⟨⟨(R u7 Z341 7),(R Z4602 u115 115),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1210,Z5609,Z1210,Z1210⟩,⟨Z2230,(R Z7225 u52 52),Z2230,Z2230⟩,Z3326⟩,⟨⟨(R u76 Z574 76),Z5030,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u93 Z1582 93),(R (R Z5726 u38 38) u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2451 u112 112) u127 127),Z7600,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3547⟩,⟨⟨(R u7 Z722 7),(R Z5180 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1788,(R (R Z6553 u28 28) u108 108),Z1788,Z1788⟩,⟨Z2764,(R Z7760 u28 28),Z2764,Z2764⟩,Z3817⟩⟩,⟨⟨⟨Z194,Z4337,Z194,Z194⟩,⟨(R Z1097 u18 18),(R (R Z5454 u38 38) u102 102),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨Z2062,Z6888,Z2062,Z2062⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u1 Z389 1),Z4922,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1352,(R Z5644 u115 115),Z1352,Z1352⟩,⟨Z2250,(R Z7354 u28 28),Z2250,Z2250⟩,Z3385⟩,⟨⟨(R Z620 u29 29),(R Z5063 u84 84),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1638,(R Z5756 u115 115),Z1638,Z1638⟩,⟨(R u57 Z2509 57),(R Z7680 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3642⟩,⟨⟨(R u48 Z774 48),Z5219,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1822,Z6757,Z1822,Z1822⟩,⟨(R u126 Z2807 126),(R Z7789 u52 52),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3873,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u76 Z795 76),Z5238,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1831,(R Z6775 u108 108),Z1831,Z1831⟩,⟨Z2826,(R Z7799 u108 108),Z2826,Z2826⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4422,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1102 u18 18),(R (R Z5460 u38 38) u102 102),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R (R Z2080 u102 102) u112 112),Z6893,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z418 65),Z4928,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1363 u28 28),(R (R Z5654 u38 38) u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2295,(R Z7434 u28 28),Z2295,Z2295⟩,Z3413⟩,⟨⟨(R u93 Z631 93),(R Z5071 u84 84),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1650,(R Z5763 u115 115),Z1650,Z1650⟩,⟨(R u121 Z2538 121),(R Z7692 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3927,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 (R u82 Z908 82) 90),(R (R Z5259 u38 38) u102 102),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R Z1869 u108 108),Z6822,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2874 u115 115),Z7834,(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4518 u38 38) u102 102),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1146 7),Z5485,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2125 121),Z6987,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨⟨(R u76 Z477 76),(R (R Z4980 u38 38) u102 102),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5677,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R Z2347 u125 125),Z7465,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3456⟩,⟨⟨Z669,(R Z5128 u84 84),Z669,Z669⟩,⟨(R u65 Z1695 65),Z5803,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u82 Z2605 82),(R Z7725 u52 52),(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4131 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z968 u84 84) u115 115),(R Z5280 u115 115),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨(R u7 Z1984 7),Z6849,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2914⟩,⟨⟨(R u71 Z330 71),(R (R Z4547 u38 38) u102 102),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1193,Z5595,Z1193,Z1193⟩,⟨(R (R Z2188 u108 108) u122 122),(R Z7105 u52 52),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z519,(R (R Z5003 u38 38) u102 102),Z519,Z519⟩,⟨(R u62 Z1520 62),(R (R Z5711 u38 38) u102 102),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u63 (R u48 Z2407 48) 63),(R Z7586 u52 52),(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,Z3519⟩,⟨⟨(R Z702 u94 94),(R Z5153 u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1758,Z5860,Z1758,Z1758⟩,⟨Z2719,(R (R Z7744 u28 28) u108 108),Z2719,Z2719⟩,Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4209 u38 38) u102 102),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u93 Z1060 93),(R (R Z5432 u38 38) u102 102),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u71 Z2021 71),(R Z6870 u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z362 71),Z4634,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1224,Z5619,Z1224,Z1224⟩,⟨(R Z2236 u108 108),(R Z7250 u28 28),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3352⟩,⟨⟨(R u76 Z583 76),(R Z5042 u115 115),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1606,(R (R (R Z5738 u38 38) u102 102) u115 115),Z1606,Z1606⟩,⟨(R u48 Z2459 48),(R Z7616 u52 52),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3611⟩,⟨⟨(R u71 Z739 71),(R Z5187 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1793,Z6724,Z1793,Z1793⟩,⟨(R Z2771 u125 125),(R (R Z7765 u28 28) u108 108),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3877,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z808 u112 112),Z5243,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1847,Z6806,Z1847,Z1847⟩,⟨(R u63 Z2830 63),(R Z7810 u52 52),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z247,(R (R Z4428 u38 38) u102 102),Z247,Z247⟩,⟨Z1112,Z5467,Z1112,Z1112⟩,⟨(R u57 Z2086 57),(R Z6897 u108 108),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u65 Z431 65),Z4933,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1373,(R (R Z5659 u38 38) u102 102),Z1373,Z1373⟩,⟨(R Z2319 u61 61),(R Z7446 u28 28),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3425⟩,⟨⟨Z638,(R (R Z5097 u84 84) u115 115),Z638,Z638⟩,⟨(R Z1654 u94 94),Z5775,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u121 Z2551 121),(R Z7696 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4056,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,(R (R Z5264 u38 38) u102 102),Z917,Z917⟩,⟨(R Z1894 u38 38),Z6834,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2878,(R Z7842 u52 52),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4529 u38 38) u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),Z5496,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2136,(R (R Z6997 u28 28) u108 108),Z2136,Z2136⟩,(R (R Z3120 u108 108) u122 122)⟩,⟨⟨(R u76 Z481 76),Z4985,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u76 Z1430 76),(R Z5693 u115 115),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u62 Z2358 62),(R Z7483 u108 108),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3471⟩,⟨⟨Z677,(R Z5136 u84 84),Z677,Z677⟩,⟨(R u65 Z1703 65),Z5811,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2635 u52 52),(R Z7730 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4146 u38 38) u84 84) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),Z5288,(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨(R u7 Z1992 7),(R Z6854 u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2921⟩,⟨⟨Z334,Z4567,Z334,Z334⟩,⟨Z1199,(R (R Z5600 u38 38) u102 102),Z1199,Z1199⟩,⟨Z2198,(R Z7163 u108 108),Z2198,Z2198⟩,(R u126 Z3301 126)⟩,⟨⟨(R u76 Z525 76),(R (R Z5008 u38 38) u102 102),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u63 Z1562 63),(R (R Z5715 u38 38) u102 102),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u63 Z2413 63),(R Z7590 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3528⟩,⟨⟨(R u7 Z707 7),(R Z5163 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1762,Z5869,Z1762,Z1762⟩,⟨(R Z2743 u61 61),(R (R Z7750 u28 28) u108 108),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3786⟩⟩,⟨⟨⟨Z141,Z4231,Z141,Z141⟩,⟨Z1076,Z5441,Z1076,Z1076⟩,⟨Z2030,(R Z6878 u108 108),Z2030,Z2030⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z366 71),Z4681,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1231 u84 84),(R Z5627 u115 115),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2240 u108 108),(R (R Z7255 u28 28) u52 52),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3359⟩,⟨⟨(R u76 Z593 76),(R Z5048 u115 115),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1620,(R (R (R Z5743 u38 38) u102 102) u115 115),Z1620,Z1620⟩,⟨(R u48 Z2472 48),(R (R Z7628 u52 52) u108 108),(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3616⟩,⟨⟨(R u71 Z746 71),Z5210,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1814 u115 115),Z6741,(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u62 Z2781 62),Z7771,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3881,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 (R u65 Z847 65) 82),Z5248,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1854,Z6812,Z1854,Z1854⟩,⟨(R u63 Z2840 63),Z7820,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z287,Z4455,Z287,Z287⟩,⟨Z1129,Z5473,Z1129,Z1129⟩,⟨(R u57 Z2095 57),Z6926,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3047 121)⟩,⟨⟨(R Z462 u12 12),Z4954,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1385,Z5664,Z1385,Z1385⟩,⟨Z2330,(R (R Z7451 u28 28) u52 52),Z2330,Z2330⟩,Z3443⟩,⟨⟨Z652,(R (R (R Z5116 u38 38) u84 84) u102 102),Z652,Z652⟩,⟨Z1659,(R Z5780 u115 115),Z1659,Z1659⟩,⟨(R (R Z2582 u18 18) u52 52),Z7705,(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4079 u38 38) u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z938,Z5269,Z938,Z938⟩,⟨Z1914,(R Z6840 u28 28),Z1914,Z1914⟩,⟨(R (R Z2903 u52 52) u64 64),(R (R Z7849 u52 52) u108 108),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4535 u38 38) u102 102) u115 115),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),Z5503,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2159,Z7006,Z2159,Z2159⟩,(R u62 Z3192 62)⟩,⟨⟨(R u90 Z485 90),Z4989,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u76 Z1439 76),(R Z5698 u115 115),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2380 126),(R Z7488 u52 52),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3503⟩,⟨⟨Z683,(R (R (R (R Z5143 u38 38) u84 84) u102 102) u115 115),Z683,Z683⟩,⟨Z1726,Z5826,Z1726,Z1726⟩,⟨Z2704,(R Z7735 u28 28),Z2704,Z2704⟩,Z3758⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4154 u84 84),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1044 u29 29),Z5299,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1997 7),(R Z6859 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2925⟩,⟨⟨(R u7 Z338 7),Z4584,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1205,(R (R Z5605 u38 38) u102 102),Z1205,Z1205⟩,⟨Z2213,(R Z7192 u28 28),Z2213,Z2213⟩,Z3318⟩,⟨⟨Z535,Z5015,Z535,Z535⟩,⟨(R Z1574 u29 29),(R (R Z5721 u38 38) u102 102),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R Z2448 u112 112) u127 127),(R Z7594 u28 28),(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3534⟩,⟨⟨(R u7 Z716 7),(R Z5170 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1767,(R Z6493 u28 28),Z1767,Z1767⟩,⟨Z2757,(R Z7756 u28 28),Z2757,Z2757⟩,Z3803⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4326 u38 38) u102 102),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1084,(R Z5449 u115 115),Z1084,Z1084⟩,⟨(R u48 Z2048 48),Z6884,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z370 71),(R Z4913 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5640,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2245,(R (R Z7288 u52 52) u108 108),Z2245,Z2245⟩,Z3378⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R Z5060 u84 84),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5748 u38 38) u102 102),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R u48 Z2479 48) u64 64),(R (R Z7648 u28 28) u108 108),(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,Z3620⟩,⟨⟨Z758,Z5214,Z758,Z758⟩,⟨Z1818,Z6751,Z1818,Z1818⟩,⟨(R Z2795 u38 38),(R Z7785 u52 52),(R Z2795 u38 38),(R Z2795 u38 38)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3885,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u90 (R u82 Z895 82) 90),Z5254,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1863,(R Z6816 u52 52),Z1863,Z1863⟩,⟨Z2854,(R Z7827 u108 108),Z2854,Z2854⟩⟩,⟨⟨(R Z296 u102 102),(R Z4494 u115 115),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1139 7),Z5479,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2117 121),Z6968,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3071⟩,⟨⟨(R u76 Z470 76),(R Z4961 u115 115),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1390 u89 89),Z5670,(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨(R Z2342 u125 125),Z7458,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3449⟩,⟨⟨Z663,(R Z5121 u84 84),Z663,Z663⟩,⟨(R u1 Z1675 1),(R Z5791 u115 115),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u82 Z2596 82),(R Z7714 u108 108),(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4107,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z954,Z5274,Z954,Z954⟩,⟨(R Z1922 u102 102),(R (R Z6844 u28 28) u108 108),(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z2910⟩,⟨⟨(R u71 Z326 71),(R (R Z4541 u38 38) u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1175 71),Z5588,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z7036 u52 52),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,(R u126 Z3202 126)⟩,⟨⟨Z512,(R Z4997 u115 115),Z512,Z512⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5703,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2401,Z7581,Z2401,Z2401⟩,Z3510⟩,⟨⟨Z691,(R Z5148 u84 84),Z691,Z691⟩,⟨Z1746,(R Z5853 u115 115),Z1746,Z1746⟩,⟨(R (R Z2715 u84 84) u115 115),(R (R Z7739 u28 28) u52 52),(R (R Z2715 u84 84) u115 115),(R (R Z2715 u84 84) u115 115)⟩,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4182 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1053,(R Z5304 u115 115),Z1053,Z1053⟩,⟨(R u71 Z2013 71),Z6864,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2929⟩,⟨⟨(R u7 Z342 7),Z4614,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1212,Z5611,Z1212,Z1212⟩,⟨Z2232,(R Z7238 u28 28),Z2232,Z2232⟩,Z3328⟩,⟨⟨(R u76 Z575 76),(R Z5031 u115 115),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1585,(R (R (R Z5727 u38 38) u102 102) u115 115),Z1585,Z1585⟩,⟨(R (R Z2452 u112 112) u127 127),(R Z7601 u108 108),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3550⟩,⟨⟨(R u7 Z723 7),(R Z5181 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1789,(R Z6565 u28 28),Z1789,Z1789⟩,⟨(R Z2766 u125 125),(R (R Z7761 u28 28) u52 52),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4338,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1098 u18 18),(R (R Z5455 u38 38) u102 102),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2075,Z6889,Z2075,Z2075⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u1 Z392 1),Z4924,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1355,Z5647,Z1355,Z1355⟩,⟨(R u48 Z2253 48),(R Z7359 u28 28),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3386⟩,⟨⟨Z621,(R Z5064 u84 84),Z621,Z621⟩,⟨Z1639,Z5757,Z1639,Z1639⟩,⟨(R u57 Z2512 57),(R Z7688 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3644⟩,⟨⟨(R Z779 u12 12),Z5220,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1823,(R Z6760 u108 108),Z1823,Z1823⟩,⟨(R u126 Z2809 126),(R Z7791 u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3874,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u76 Z796 76),Z5239,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1833,(R Z6783 u28 28),Z1833,Z1833⟩,⟨(R u63 Z2827 63),(R Z7801 u52 52),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4425 u38 38) u102 102),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u82 Z1103 82),(R (R Z5461 u38 38) u102 102),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R Z2081 u112 112),Z6894,(R Z2081 u112 112),(R Z2081 u112 112)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u65 Z422 65),Z4929,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1365 u28 28),(R (R Z5655 u38 38) u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2310,(R Z7442 u52 52),Z2310,Z2310⟩,Z3415⟩,⟨⟨Z632,(R (R (R Z5091 u38 38) u84 84) u102 102),Z632,Z632⟩,⟨Z1651,Z5764,Z1651,Z1651⟩,⟨(R u121 Z2541 121),(R (R Z7693 u28 28) u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4050 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u82 Z909 82),(R (R Z5260 u38 38) u102 102),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R Z1870 u108 108),(R Z6825 u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2875 u127 127),(R Z7835 u52 52),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4519 u38 38) u102 102),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1148 7),Z5486,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2126 121),Z6989,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3102⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4981,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u90 Z1424 90),Z5678,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2348,(R Z7466 u52 52),Z2348,Z2348⟩,Z3458⟩,⟨⟨Z673,(R Z5129 u84 84),Z673,Z673⟩,⟨(R u65 Z1698 65),Z5804,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2607 u122 122),(R Z7727 u108 108),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4137 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z969 u115 115),Z5283,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u7 Z1986 7),Z6851,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2916⟩,⟨⟨(R u71 Z331 71),Z4554,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1195,Z5596,Z1195,Z1195⟩,⟨Z2189,(R Z7126 u52 52),Z2189,Z2189⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u76 Z520 76),(R (R Z5004 u38 38) u102 102),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1553,(R (R (R Z5712 u38 38) u102 102) u115 115),Z1553,Z1553⟩,⟨(R u48 Z2408 48),Z7587,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3521⟩,⟨⟨(R Z703 u94 94),(R Z5155 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1759 u102 102),(R Z5863 u115 115),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2735,(R Z7745 u28 28),Z2735,Z2735⟩,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4211 u38 38) u102 102),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u93 Z1064 93),Z5435,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u71 Z2022 71),(R Z6872 u52 52),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z363 71),Z4635,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1228,Z5621,Z1228,Z1228⟩,⟨(R Z2237 u108 108),(R Z7252 u28 28),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3353⟩,⟨⟨(R u76 Z584 76),Z5043,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1608,(R (R Z5739 u38 38) u102 102),Z1608,Z1608⟩,⟨(R u48 Z2461 48),(R Z7621 u52 52),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3613⟩,⟨⟨(R u71 Z740 71),(R Z5188 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1796,(R Z6727 u108 108),Z1796,Z1796⟩,⟨Z2772,(R (R Z7766 u28 28) u52 52),Z2772,Z2772⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3878,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z823 1),Z5244,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1848,(R Z6808 u28 28),Z1848,Z1848⟩,⟨(R u63 Z2833 63),(R Z7812 u108 108),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z268,Z4438,Z268,Z268⟩,⟨(R u82 Z1114 82),(R Z5468 u115 115),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u57 Z2089 57),Z6898,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R Z436 u89 89),Z4934,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1374,(R (R Z5660 u38 38) u102 102),Z1374,Z1374⟩,⟨(R Z2320 u61 61),(R Z7448 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3427⟩,⟨⟨(R u93 Z641 93),(R Z5098 u84 84),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R Z1655 u94 94),Z5776,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2556 u115 115),(R Z7701 u108 108),(R Z2556 u115 115),(R Z2556 u115 115)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4063,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z924,(R (R Z5265 u38 38) u102 102),Z924,Z924⟩,⟨Z1897,(R Z6835 u108 108),Z1897,Z1897⟩,⟨Z2888,(R Z7843 u108 108),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4531 u38 38) u102 102),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1163 71),Z5497,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2138,(R Z6998 u28 28),Z2138,Z2138⟩,(R (R Z3121 u108 108) u122 122)⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z4986 u115 115),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5694,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u62 (R u48 Z2360 48) 62),(R (R Z7484 u52 52) u108 108),(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,Z3472⟩,⟨⟨Z679,(R (R (R Z5138 u38 38) u84 84) u102 102),Z679,Z679⟩,⟨(R u65 Z1704 65),Z5814,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2637 u52 52),(R Z7732 u52 52),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4147 u38 38) u84 84) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z995 u28 28) u52 52),Z5289,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u7 Z1993 7),Z6856,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2922⟩,⟨⟨(R u7 Z335 7),(R Z4570 u115 115),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1200,(R (R Z5602 u38 38) u102 102),Z1200,Z1200⟩,⟨Z2207,Z7164,Z2207,Z2207⟩,(R u126 Z3303 126)⟩,⟨⟨(R u76 Z526 76),(R (R Z5009 u38 38) u102 102),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u63 Z1563 63),(R (R Z5717 u38 38) u102 102),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u63 Z2417 63),(R Z7591 u28 28),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3530⟩,⟨⟨(R u7 Z710 7),(R Z5166 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1763 u102 102),Z6029,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2744 u61 61),(R Z7751 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3787⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4243,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1078,(R (R Z5443 u38 38) u102 102),Z1078,Z1078⟩,⟨(R u48 Z2035 48),(R (R Z6879 u52 52) u108 108),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4910 u38 38) u84 84) u102 102),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1233 u84 84),Z5628,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2241,(R Z7256 u28 28),Z2241,Z2241⟩,Z3372⟩,⟨⟨(R (R u76 Z594 76) u108 108),Z5051,(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R (R Z5744 u38 38) u102 102) u115 115),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R (R u48 Z2475 48) u64 64),(R Z7630 u52 52),(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,Z3617⟩,⟨⟨(R u71 Z748 71),(R (R Z5211 u38 38) u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1815 u115 115),Z6743,(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R u62 Z2783 62),(R Z7774 u52 52),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3882,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),Z5249,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1856,Z6813,Z1856,Z1856⟩,⟨(R u63 Z2842 63),(R Z7821 u52 52),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z290,(R (R Z4470 u38 38) u102 102),Z290,Z290⟩,⟨(R u7 Z1132 7),Z5475,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2099 57),(R Z6936 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u121 Z3048 121)⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R Z4955 u38 38) u102 102),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨Z1386,Z5666,Z1386,Z1386⟩,⟨Z2334,(R Z7452 u28 28),Z2334,Z2334⟩,Z3445⟩,⟨⟨Z653,(R Z5117 u84 84),Z653,Z653⟩,⟨(R u1 Z1663 1),Z5783,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2584 u18 18) u52 52),Z7707,(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4080 u38 38) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z940,Z5271,Z940,Z940⟩,⟨(R Z1919 u102 102),(R Z6841 u28 28),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2904 u52 52) u64 64),(R (R Z7851 u52 52) u108 108),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4537 u38 38) u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),Z5504,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2162,(R Z7012 u108 108),Z2162,Z2162⟩,(R u62 Z3193 62)⟩,⟨⟨(R u90 Z486 90),(R (R Z4991 u38 38) u102 102),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u93 Z1487 93),(R Z5699 u115 115),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u126 Z2384 126),Z7567,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3505⟩,⟨⟨Z685,(R (R (R Z5144 u38 38) u84 84) u102 102),Z685,Z685⟩,⟨(R Z1735 u38 38),(R Z5830 u115 115),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2706,(R Z7736 u28 28),Z2706,Z2706⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4159 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1046,Z5300,Z1046,Z1046⟩,⟨(R u71 Z2007 71),(R Z6861 u52 52),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2926⟩,⟨⟨(R u7 Z339 7),Z4590,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1206,(R (R Z5606 u38 38) u102 102),Z1206,Z1206⟩,⟨Z2226,Z7216,Z2226,Z2226⟩,Z3319⟩,⟨⟨Z545,Z5018,Z545,Z545⟩,⟨(R u93 Z1580 93),(R (R Z5722 u38 38) u102 102),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2449 u112 112),(R (R Z7595 u28 28) u52 52),(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3545⟩,⟨⟨(R u7 Z719 7),(R (R Z5178 u84 84) u115 115),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1773,Z6529,Z1773,Z1773⟩,⟨Z2758,(R (R Z7757 u28 28) u52 52),Z2758,Z2758⟩,Z3805⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4330,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1090,Z5450,Z1090,Z1090⟩,⟨(R u48 Z2050 48),Z6885,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u121 Z2961 121)⟩,⟨⟨Z386,(R (R Z4916 u84 84) u115 115),Z386,Z386⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z5641,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R u48 Z2247 48),(R Z7322 u28 28),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3382⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R Z5061 u84 84),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5750 u38 38) u102 102),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R (R u48 Z2480 48) u64 64),(R (R Z7650 u28 28) u52 52),(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,Z3633⟩,⟨⟨(R u48 Z762 48),Z5216,(R u48 Z762 48),(R u48 Z762 48)⟩,⟨Z1819,(R Z6754 u28 28),Z1819,Z1819⟩,⟨(R u126 Z2800 126),(R Z7787 u108 108),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u82 Z897 82),Z5255,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R Z1865 u108 108),Z6817,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2855,(R (R Z7828 u52 52) u108 108),Z2855,Z2855⟩⟩,⟨⟨(R Z298 u102 102),Z4506,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u7 Z1141 7),Z5482,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2119 121),(R Z6969 u52 52),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨(R u90 Z472 90),Z4963,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R Z1391 u89 89),Z5672,(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨(R Z2344 u125 125),(R Z7459 u52 52),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3451⟩,⟨⟨Z664,(R (R Z5122 u84 84) u115 115),Z664,Z664⟩,⟨(R u65 Z1689 65),Z5792,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2598,Z7715,Z2598,Z2598⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4111,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z964 u84 84),Z5275,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1923,(R Z6845 u28 28),Z1923,Z1923⟩,Z2911⟩,⟨⟨(R u71 Z327 71),(R (R Z4542 u38 38) u102 102),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1182,Z5589,Z1182,Z1182⟩,⟨(R (R Z2185 u108 108) u122 122),Z7077,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,(R u126 Z3207 126)⟩,⟨⟨(R Z514 u12 12),Z4999,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z5705,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R u48 Z2402 48),Z7582,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3512⟩,⟨⟨Z693,(R Z5149 u84 84),Z693,Z693⟩,⟨Z1752,(R Z5854 u115 115),Z1752,Z1752⟩,⟨(R (R Z2716 u84 84) u115 115),(R Z7740 u28 28),(R (R Z2716 u84 84) u115 115),(R (R Z2716 u84 84) u115 115)⟩,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4193,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u93 Z1054 93),Z5307,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2016 71),(R Z6865 u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2930⟩,⟨⟨(R u7 Z343 7),Z4616,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1217,Z5613,Z1217,Z1217⟩,⟨Z2233,Z7241,Z2233,Z2233⟩,Z3333⟩,⟨⟨(R u76 Z577 76),Z5032,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u93 Z1590 93),(R (R Z5728 u38 38) u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2453 u127 127),(R Z7603 u52 52),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3572⟩,⟨⟨(R u7 Z725 7),(R (R Z5183 u84 84) u115 115),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1790,Z6713,Z1790,Z1790⟩,⟨(R Z2767 u125 125),(R Z7762 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4339,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1099 u18 18),(R (R Z5456 u38 38) u102 102),(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨(R (R Z2077 u102 102) u112 112),Z6890,(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u1 Z398 1),Z4925,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1358,Z5648,Z1358,Z1358⟩,⟨(R u48 Z2254 48),(R Z7413 u28 28),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3388⟩,⟨⟨(R Z625 u29 29),(R Z5065 u84 84),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1640,Z5758,Z1640,Z1640⟩,⟨(R u57 Z2518 57),(R Z7689 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3645⟩,⟨⟨(R u76 Z785 76),Z5235,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1825,Z6761,Z1825,Z1825⟩,⟨(R u126 Z2813 126),(R (R Z7792 u52 52) u108 108),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3875,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z798,Z5241,Z798,Z798⟩,⟨Z1836,Z6786,Z1836,Z1836⟩,⟨Z2828,(R Z7808 u108 108),Z2828,Z2828⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4426 u38 38) u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u82 Z1108 82),(R (R Z5462 u38 38) u102 102),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R (R Z2082 u102 102) u112 112),Z6895,(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z424 65),Z4931,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1366 u28 28),(R (R Z5657 u38 38) u102 102),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2316 u61 61),(R Z7444 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3422⟩,⟨⟨(R u93 Z635 93),(R Z5094 u84 84),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1652,Z5765,Z1652,Z1652⟩,⟨(R u121 Z2542 121),(R Z7694 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4051 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 (R u82 Z910 82) 90),(R (R Z5262 u38 38) u102 102),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1871,Z6831,Z1871,Z1871⟩,⟨(R (R Z2876 u115 115) u127 127),Z7836,(R (R Z2876 u115 115) u127 127),(R (R Z2876 u115 115) u127 127)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4523 u38 38) u102 102),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1149 7),(R Z5494 u115 115),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2128 121),(R Z6990 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3118 u108 108) u122 122)⟩,⟨⟨(R u76 Z479 76),Z4982,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u76 Z1426 76),(R Z5682 u115 115),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u62 (R u48 Z2351 48) 62),(R Z7472 u52 52),(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,Z3469⟩,⟨⟨Z675,(R Z5130 u84 84),Z675,Z675⟩,⟨(R u65 Z1700 65),Z5805,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2632,(R (R Z7728 u52 52) u108 108),Z2632,Z2632⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4142 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z976,Z5286,Z976,Z976⟩,⟨(R u7 Z1987 7),(R Z6852 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2917⟩,⟨⟨(R u71 Z332 71),Z4556,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1197,(R (R Z5598 u38 38) u102 102),Z1197,Z1197⟩,⟨Z2194,Z7153,Z2194,Z2194⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u76 Z522 76),(R (R Z5006 u38 38) u102 102),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1558,(R (R Z5713 u38 38) u102 102),Z1558,Z1558⟩,⟨(R u63 (R u48 Z2409 48) 63),(R Z7588 u28 28),(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,Z3524⟩,⟨⟨(R Z704 u94 94),(R Z5159 u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1760 u102 102),(R Z5864 u115 115),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2740 u61 61),(R (R Z7746 u28 28) u52 52),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4212 u38 38) u102 102),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u93 Z1067 93),Z5437,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u71 Z2023 71),(R Z6874 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z364 71),Z4641,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1229 u84 84),Z5623,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2238 u108 108),(R (R Z7253 u28 28) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3355⟩,⟨⟨(R u76 Z586 76),Z5044,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1609,(R (R Z5740 u38 38) u102 102),Z1609,Z1609⟩,⟨(R u48 Z2463 48),(R Z7623 u108 108),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3614⟩,⟨⟨(R u71 Z742 71),(R Z5190 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1802,Z6728,Z1802,Z1802⟩,⟨(R u62 Z2774 62),(R Z7767 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3879,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u82 (R u65 Z840 65) 82),Z5245,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1850,Z6810,Z1850,Z1850⟩,⟨(R u63 Z2836 63),(R (R Z7813 u52 52) u108 108),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R Z269 u38 38),Z4439,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u82 Z1115 82),Z5469,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u57 Z2091 57),(R Z6899 u52 52),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u57 Z3032 57)⟩,⟨⟨Z440,Z4935,Z440,Z440⟩,⟨Z1375,(R (R Z5661 u38 38) u102 102),Z1375,Z1375⟩,⟨Z2323,(R (R Z7449 u28 28) u108 108),Z2323,Z2323⟩,Z3428⟩,⟨⟨(R u93 Z644 93),(R Z5100 u84 84),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R Z1656 u94 94),Z5777,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2560,Z7702,Z2560,Z2560⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4071,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,(R (R Z5266 u38 38) u102 102),Z926,Z926⟩,⟨Z1909,Z6838,Z1909,Z1909⟩,⟨(R (R Z2899 u52 52) u64 64),(R (R Z7844 u52 52) u108 108),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4532 u38 38) u102 102),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),(R Z5500 u115 115),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2151,(R (R Z6999 u28 28) u52 52),Z2151,Z2151⟩,(R (R Z3123 u108 108) u122 122)⟩,⟨⟨(R u90 Z483 90),Z4987,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u90 Z1433 90),Z5695,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u62 (R u48 Z2364 48) 62),(R Z7485 u108 108),(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,Z3498⟩,⟨⟨Z680,(R (R (R Z5140 u38 38) u84 84) u102 102),Z680,Z680⟩,⟨Z1706,(R Z5823 u115 115),Z1706,Z1706⟩,⟨(R Z2638 u52 52),(R Z7733 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3741⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4150 u84 84),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),Z5290,(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨(R u7 Z1995 7),Z6857,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2923⟩,⟨⟨(R u7 Z336 7),Z4574,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1201,(R (R (R Z5603 u38 38) u102 102) u115 115),Z1201,Z1201⟩,⟨Z2210,(R (R Z7168 u52 52) u108 108),Z2210,Z2210⟩,(R u126 Z3305 126)⟩,⟨⟨(R u76 Z529 76),(R (R Z5010 u38 38) u102 102),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u63 Z1571 63),(R (R Z5719 u38 38) u102 102),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2438,(R Z7592 u28 28),Z2438,Z2438⟩,Z3531⟩,⟨⟨(R u7 Z713 7),(R Z5168 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1764 u102 102),Z6405,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R Z2745 u61 61),(R (R Z7752 u28 28) u52 52),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3789⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4319,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1079,Z5444,Z1079,Z1079⟩,⟨Z2036,(R Z6880 u108 108),Z2036,Z2036⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u71 Z368 71),(R Z4911 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1234 u84 84),Z5629,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u48 Z2243 48),(R Z7261 u108 108),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3373⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z5054,(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R (R Z5745 u38 38) u102 102) u115 115),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R (R u48 Z2477 48) u64 64),(R Z7633 u28 28),(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,Z3618⟩,⟨⟨(R u71 Z749 71),Z5212,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1816 u115 115),(R Z6744 u108 108),(R Z1816 u115 115),(R Z1816 u115 115)⟩,⟨(R u62 Z2787 62),Z7777,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3883,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z853 65),Z5252,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1857,(R Z6814 u108 108),Z1857,Z1857⟩,⟨(R u63 Z2843 63),(R Z7823 u108 108),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z294,Z4474,Z294,Z294⟩,⟨(R u7 Z1135 7),Z5477,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2112 121),(R Z6961 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u76 Z467 76),Z4956,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1388 u89 89),Z5668,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2336,Z7456,Z2336,Z2336⟩,Z3446⟩,⟨⟨Z654,(R Z5118 u84 84),Z654,Z654⟩,⟨(R u1 Z1666 1),Z5786,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2586 u18 18) u52 52),(R Z7708 u108 108),(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,Z3707⟩⟩,⟨⟨⟨Z35,Z4091,Z35,Z35⟩,⟨Z942,(R Z5272 u115 115),Z942,Z942⟩,⟨(R Z1920 u102 102),(R Z6842 u28 28),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2905,(R Z7852 u52 52),Z2905,Z2905⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4539 u38 38) u102 102),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),Z5506,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2171,(R Z7029 u52 52),Z2171,Z2171⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨Z493,Z4992,Z493,Z493⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R Z5700 u115 115),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨(R u126 Z2393 126),(R Z7568 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3506⟩,⟨⟨Z687,(R (R (R Z5145 u38 38) u84 84) u102 102),Z687,Z687⟩,⟨Z1740,Z5832,Z1740,Z1740⟩,⟨Z2709,(R (R Z7737 u28 28) u108 108),Z2709,Z2709⟩,Z3760⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4167 u84 84),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1049 u29 29),Z5301,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u71 Z2010 71),Z6862,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2927⟩,⟨⟨(R u7 Z340 7),Z4599,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1207,Z5608,Z1207,Z1207⟩,⟨Z2228,(R Z7217 u28 28),Z2228,Z2228⟩,Z3324⟩,⟨⟨(R u76 Z573 76),Z5023,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u93 Z1581 93),(R (R Z5723 u38 38) u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2450 u112 112) u127 127),(R Z7596 u28 28),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3546⟩,⟨⟨(R u7 Z720 7),(R Z5179 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1787,(R Z6533 u28 28),Z1787,Z1787⟩,⟨Z2761,(R (R Z7759 u28 28) u108 108),Z2761,Z2761⟩,Z3806⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4334,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1092,Z5452,Z1092,Z1092⟩,⟨(R Z2053 u38 38),Z6886,(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩,⟨⟨Z387,(R Z4919 u84 84),Z387,Z387⟩,⟨Z1341,(R Z5643 u115 115),Z1341,Z1341⟩,⟨(R u48 Z2248 48),(R Z7353 u28 28),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3384⟩,⟨⟨Z599,(R (R (R Z5062 u38 38) u84 84) u102 102),Z599,Z599⟩,⟨Z1637,Z5755,Z1637,Z1637⟩,⟨Z2507,(R Z7651 u28 28),Z2507,Z2507⟩,Z3635⟩,⟨⟨(R u48 Z773 48),(R Z5217 u115 115),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1820,Z6756,Z1820,Z1820⟩,⟨(R u126 Z2803 126),Z7788,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3903 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 (R u82 Z899 82) 90),Z5256,(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R Z1866 u108 108),(R Z6819 u28 28),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2872 u115 115) u127 127),(R Z7830 u52 52),(R (R Z2872 u115 115) u127 127),(R (R Z2872 u115 115) u127 127)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4514 u38 38) u102 102),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1143 7),(R Z5483 u115 115),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2121 121),(R Z6980 u52 52),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨Z473,Z4964,Z473,Z473⟩,⟨(R Z1393 u89 89),Z5674,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R Z2345 u125 125),Z7463,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3452⟩,⟨⟨Z666,(R Z5125 u84 84),Z666,Z666⟩,⟨(R u65 Z1692 65),Z5794,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u82 Z2599 82),(R Z7721 u52 52),(R u82 Z2599 82),(R u82 Z2599 82)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4123 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z966 u84 84) u115 115),Z5277,(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨Z1977,(R (R Z6846 u28 28) u52 52),Z1977,Z1977⟩,Z2912⟩,⟨⟨(R u71 Z328 71),(R (R Z4543 u38 38) u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1187,Z5592,Z1187,Z1187⟩,⟨(R (R Z2186 u108 108) u122 122),Z7079,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R Z515 u12 12),Z5000,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u62 Z1515 62),(R (R Z5708 u38 38) u102 102),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u63 (R u48 Z2404 48) 63),Z7583,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,Z3515⟩,⟨⟨(R Z699 u94 94),(R Z5151 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1753,Z5857,Z1753,Z1753⟩,⟨(R (R Z2717 u84 84) u115 115),(R Z7741 u28 28),(R (R Z2717 u84 84) u115 115),(R (R Z2717 u84 84) u115 115)⟩,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4195,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1056,Z5308,Z1056,Z1056⟩,⟨(R u71 Z2018 71),Z6866,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z2935 57)⟩,⟨⟨(R u7 Z344 7),Z4627,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1222,Z5614,Z1222,Z1222⟩,⟨Z2234,Z7245,Z2234,Z2234⟩,Z3335⟩,⟨⟨(R u76 Z578 76),Z5033,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u93 Z1591 93),(R (R Z5729 u38 38) u102 102),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u48 Z2455 48),(R Z7608 u108 108),(R u48 Z2455 48),(R u48 Z2455 48)⟩,Z3575⟩,⟨⟨(R u71 Z733 71),(R (R Z5184 u84 84) u115 115),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1791,Z6718,Z1791,Z1791⟩,⟨(R Z2769 u125 125),(R (R Z7763 u28 28) u108 108),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4347,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1100,(R (R Z5458 u38 38) u102 102),Z1100,Z1100⟩,⟨(R (R Z2078 u102 102) u112 112),(R Z6891 u28 28),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,Z3018⟩,⟨⟨(R u1 Z401 1),(R (R Z4926 u38 38) u102 102),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1359,Z5650,Z1359,Z1359⟩,⟨Z2256,(R Z7419 u108 108),Z2256,Z2256⟩,Z3390⟩,⟨⟨Z626,(R Z5067 u84 84),Z626,Z626⟩,⟨Z1642,Z5759,Z1642,Z1642⟩,⟨(R u57 Z2521 57),(R Z7690 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3647⟩,⟨⟨Z787,(R (R Z5236 u38 38) u102 102),Z787,Z787⟩,⟨Z1827,(R Z6769 u28 28),Z1827,Z1827⟩,⟨(R u126 Z2816 126),(R Z7794 u52 52),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29079 ok29079)
