import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s18160 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 8855446047466539712540) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228243495) (lf 8191291192222633558024) (lf 4228243495) (lf 4228243495)) (lf 1585320401457250336) (lf 3506545)) (node (node (lf 1695889) (lf 116554004594740) (lf 1695889) (lf 1695889)) (node (lf 1564831) (lf 882806693175001126) (lf 1564831) (lf 1564831)) (lf 1630363545429098570) (lf 981879282806915083)) (node (node (lf 10671595675) (lf 1026937269984608340) (lf 10671595675) (lf 10671595675)) (lf 58829040083011) (lf 974931) (lf 1144039658134208523)) (node (node (lf 12013887651) (lf 1103490769752735756) (lf 12013887651) (lf 12013887651)) (lf 6376054855) (lf 3195149) (lf 1117024657037197336))) (node (node (node (lf 872488965) (lf 94563771777068) (lf 872488965) (lf 872488965)) (node (lf 16174686383) (lf 101164465848332) (lf 16174686383) (lf 16174686383)) (lf 15504023779) (lf 3359103)) (node (node (lf 10805715085) (lf 1080983764853276724) (lf 10805715085) (lf 10805715085)) (node (lf 5033746499) (lf 936856486981271620) (lf 5033746499) (lf 5033746499)) (lf 15906726061) (lf 128649974415371)) (node (node (lf 88521223397525) (lf 1144034160575987798) (lf 88521223397525) (lf 88521223397525)) (lf 1495239061920104516) (lf 2040053) (lf 1026906483658555416)) (node (node (lf 15503581351) (lf 7674512142180183867400) (lf 15503581351) (lf 15503581351)) (lf 6510256153) (lf 3391797) (lf 85767007666204))) (node (node (node (lf 319495) (lf 9371900847131911159852) (lf 319495) (lf 319495)) (node (lf 3557072917) (lf 1071957876316946452) (lf 3557072917) (lf 3557072917)) (lf 1099004218327990436) (lf 126450682494987)) (node (node (lf 1220629) (lf 1117024657037197364) (lf 1220629) (lf 1220629)) (node (lf 125357547602052) (lf 1071971067906293840) (lf 125357547602052) (lf 125357547602052)) (lf 132507192058031) (lf 131948912148491)) (node (node (lf 6375596055) (lf 9150593986731289870426) (lf 6375596055) (lf 6375596055)) (lf 16040714439) (lf 16712130743) (lf 125351036878872)) (node (node (lf 10994466657705893576714) (lf 7305604282303086018568) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 120410684874907) (lf 3539277) (lf 8412535038512355262492))) (node (node (node (lf 1663115) (lf 100060658843700) (lf 1663115) (lf 1663115)) (node (lf 16711622839) (lf 1071957876451164182) (lf 16711622839) (lf 16711622839)) (lf 1071983720075411622) (lf 1026906483658555403)) (node (node (lf 819742003734659206) (lf 9372026953419035902006) (lf 819742003734659206) (lf 819742003734659206)) (lf 663623) (lf 1974385) (lf 136348770959446)) (node (node (lf 123705863954589) (lf 8855473108646722584676) (lf 123705863954589) (lf 123705863954589)) (lf 6107603027) (lf 1720444884563640382) (lf 123151745466392)) (node (node (lf 97318390292645) (lf 7305703361494888349704) (lf 97318390292645) (lf 97318390292645)) (lf 69825498701855) (lf 3506533) (lf 8634031075386093895708)))) (node (node (node (node (lf 1335429) (lf 8634103132980131954716) (lf 1335429) (lf 1335429)) (node (lf 11745452199) (lf 6272559594774731063308) (lf 11745452199) (lf 11745452199)) (lf 123709890896033) (lf 3539315)) (node (node (lf 1302663) (lf 1035944469373550644) (lf 1302663) (lf 1302663)) (node (lf 17114325151) (lf 1071957877524906022) (lf 17114325151) (lf 17114325151)) (lf 13355938164155175485482) (lf 1080958476085461003)) (node (node (lf 14698127515) (lf 8412697198885266473044) (lf 14698127515) (lf 14698127515)) (lf 129206509461699) (lf 1666396739890462770) (lf 1080992560946429963)) (node (node (lf 55528894275589) (lf 1103489671583268896) (lf 55528894275589) (lf 55528894275589)) (lf 6510272597) (lf 3522845) (lf 774704902915325980))) (node (node (node (lf 10000343173) (lf 1035922479140732972) (lf 10000343173) (lf 10000343173)) (node (lf 11879686289) (lf 909804097522712588) (lf 11879686289) (lf 11879686289)) (lf 15772475619) (lf 3473791)) (node (node (lf 14026940553) (lf 1053965465221333044) (lf 14026940553) (lf 14026940553)) (node (lf 15235326147) (lf 1071965575314260038) (lf 15235326147) (lf 15235326147)) (lf 1080994218402152620) (lf 136347495333899)) (node (node (lf 121506572230797) (lf 1117015860944044118) (lf 121506572230797) (lf 121506572230797)) (lf 6376005711) (lf 8523817079) (lf 1116978477548142616)) (node (node (lf 12416508069) (lf 6124994647185017716744) (lf 12416508069) (lf 12416508069)) (lf 991329) (lf 3359031) (lf 1008892084880834588))) (node (node (node (lf 1368199) (lf 8412697176895033917484) (lf 1368199) (lf 1368199)) (node (lf 11437512784544503578662) (lf 7674737328758622568468) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 61029942616135) (lf 136347495104523)) (node (node (lf 46732801155093) (lf 8265096208204882935862) (lf 46732801155093) (lf 46732801155093)) (lf 1630279) (lf 131407411994831) (lf 116557292945492)) (node (node (lf 12819112095) (lf 9150612001129799385178) (lf 12819112095) (lf 12819112095)) (lf 7583965261) (lf 2039929) (lf 139646432870424)) (node (node (lf 15772000427) (lf 7674566185375712411656) (lf 15772000427) (lf 15772000427)) (lf 990912328639266970) (lf 3490133) (lf 9150404801462079504412))) (node (node (node (lf 95118293082253) (lf 1035927976698888244) (lf 95118293082253) (lf 95118293082253)) (node (lf 12752142506) (lf 8191246163922941165590) (lf 12752142506) (lf 12752142506)) (lf 66527500755045) (lf 1116978477548142603)) (node (node (lf 819742003734659206) (lf 126450683002956) (lf 819742003734659206) (lf 819742003734659206)) (lf 581641) (lf 62129454063665) (lf 1080983764853276683)) (node (node (lf 15100813469) (lf 9150666049822886068324) (lf 15100813469) (lf 15100813469)) (lf 14295916739) (lf 140204310257855) (lf 131948912230424)) (node (node (lf 130303739125901) (lf 936849886690279432) (lf 130303739125901) (lf 130303739125901)) (lf 123710025195679) (lf 3457383) (lf 1008892084881113116)))) (node (node (node (node (lf 1204363) (lf 8855473069064303984668) (lf 1204363) (lf 1204363)) (node (lf 16040452263) (lf 6272586616372495335436) (lf 16040452263) (lf 16040452263)) (lf 123709957996704) (lf 3424633)) (node (node (lf 1695919) (lf 1144030862041055284) (lf 1695919) (lf 1695919)) (node (lf 12819308721) (lf 891813892698193962) (lf 12819308721) (lf 12819308721)) (lf 131407411765419) (lf 1144008871808172043)) (node (node (lf 8043492070650799079562) (lf 8855446078252865290324) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1053955576127045770) (lf 2007219) (lf 1117024657037197323)) (node (node (lf 11611185285) (lf 7305541231908302716936) (lf 11611185285) (lf 11611185285)) (lf 794711) (lf 3227943) (lf 8264916049926136627228))) (node (node (node (lf 11074117765) (lf 1144008871808237612) (lf 11074117765) (lf 11074117765)) (node (lf 1974449) (lf 7305586274501646270484) (lf 1974449) (lf 1974449)) (lf 1876069) (lf 85763786211339)) (node (node (lf 10134659219) (lf 1035953265466703924) (lf 10134659219) (lf 10134659219)) (node (lf 1613893) (lf 130854232637544) (lf 1613893) (lf 1613893)) (lf 69826572574823) (lf 1026920777309929483)) (node (node (lf 121506572181645) (lf 1053968763756265558) (lf 121506572181645) (lf 121506572181645)) (lf 14027448523) (lf 8523800679) (lf 1080958476085461016)) (node (node (lf 12416491657) (lf 7305586267904576503816) (lf 12416491657) (lf 12416491657)) (lf 52232909840411) (lf 3162439) (lf 1080949679992504348))) (node (node (node (lf 1138699) (lf 9150593961442522431532) (lf 1138699) (lf 1138699)) (node (lf 105015777091735) (lf 999880488116797460) (lf 105015777091735) (lf 105015777091735)) (lf 108203214782563847118798918) (lf 85765396856843)) (node (node (lf 85771907383428) (lf 1144014369366655030) (lf 85771907383428) (lf 85771907383428)) (lf 1035941177349128326) (lf 140203773452495) (lf 123154362794070)) (node (node (lf 14966579355) (lf 9150666044325327929434) (lf 14966579355) (lf 14966579355)) (lf 132506252353681) (lf 136905708437688) (lf 116554004594712)) (node (node (lf 3288703019) (lf 828753600028393480) (lf 3288703019) (lf 3288703019)) (lf 14832853149) (lf 3473755) (lf 1026906483658948636))) (node (node (node (lf 774698310208405636) (lf 5771984948) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 434221) (lf 8781587010278994346006) (lf 434221) (lf 434221)) (lf 8121032807) (lf 94561490010123)) (node (node (lf 18143619768329) (lf 1117012562409111628) (lf 18143619768329) (lf 18143619768329)) (lf 860229) (lf 1657386792259289136) (lf 1053965465221333003)) (node (node (lf 2885984291) (lf 9150666050922397696102) (lf 2885984291) (lf 2885984291)) (lf 1744981) (lf 140204243140798) (lf 1117012562409111576)) (node (node (lf 792728653582860428) (lf 8191237149027105013768) (lf 792728653582860428) (lf 792728653582860428)) (lf 1008928926708908190) (lf 3441003) (lf 8412697168098940895260)))) (node (node (node (node (lf 1597587) (lf 9372062967922403770396) (lf 1597587) (lf 1597587)) (node (lf 11216124826914795126800) (lf 7305631306099873546252) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 7181475939) (lf 3539321)) (node (node (lf 2214731785) (lf 131948912230452) (lf 2214731785) (lf 2214731785)) (node (lf 12752191664) (lf 1071957878195994672) (lf 12752191664) (lf 12752191664)) (lf 1062978719843958954) (lf 119852807651339)) (node (node (lf 18143888187405) (lf 9372062998708729348180) (lf 18143888187405) (lf 18143888187405)) (lf 44535388921925) (lf 1859795) (lf 774704900767711256)) (node (node (lf 1026915284114751620) (lf 828743704423596040) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 712729) (lf 3506477) (lf 8855211860285916020764))) (node (node (node (lf 13221798021) (lf 9371765739143089799212) (lf 13221798021) (lf 13221798021)) (node (lf 1499315) (lf 828759098391920660) (lf 1499315) (lf 1499315)) (lf 1603338648727093284) (lf 116557292929048)) (node (node (lf 14161207443) (lf 1144039658134208564) (lf 14161207443) (lf 14161207443)) (node (lf 125908377182403) (lf 909835983359918150) (lf 125908377182403) (lf 125908377182403)) (lf 132507192090831) (lf 123151745384459)) (node (node (lf 990878240020267148) (lf 1117024657037197398) (lf 990878240020267148) (lf 990878240020267148)) (lf 13893198023) (lf 7986798647) (lf 116553870114840)) (node (node (lf 101166211170440) (lf 675614717875765256) (lf 101166211170440) (lf 101166211170440)) (lf 1558295504352788506) (lf 3391821) (lf 7822239228152575868956))) (node (node (node (lf 614411) (lf 9150620983040286703660) (lf 614411) (lf 614411)) (node (lf 9076653869361651826838) (lf 8781442895090918227990) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 135805726941383) (lf 981870486713761799)) (node (node (lf 954848892909928580) (lf 9150611981338590085174) (lf 954848892909928580) (lf 954848892909928580)) (lf 5436399685) (lf 8855513644349823500462) (lf 128649974693899)) (node (node (lf 1318945) (lf 8855491120846208843872) (lf 1318945) (lf 1318945)) (lf 1080987069898670224) (lf 1941725) (lf 1053958868151468056)) (node (node (lf 3288703013) (lf 8781397851398063046664) (lf 3288703013) (lf 3288703013)) (lf 1826911) (lf 3375461) (lf 1116978477548535836))) (node (node (node (lf 1187979) (lf 126450682921012) (lf 1187979) (lf 1187979)) (node (lf 69823216672815) (lf 7674611231267590848538) (lf 69823216672815) (lf 69823216672815)) (lf 8121098345) (lf 94563100622859)) (node (node (lf 2214797333) (lf 1117019159478976588) (lf 2214797333) (lf 2214797333)) (lf 663561) (lf 1085498367919390896) (lf 1053967664244621323)) (node (node (lf 12013838499) (lf 9372063010803357253738) (lf 12013838499) (lf 12013838499)) (lf 1098999269653364884) (lf 3482023) (lf 1117018059967332376)) (node (node (lf 1062946280693858444) (lf 8191246156226359771144) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1843297) (lf 3408241) (lf 9150566931048665137180))))) (node (node (node (node (node (lf 1106053) (lf 9150593952646429409308) (lf 1106053) (lf 1106053)) (node (lf 11879702699) (lf 936823496263729160) (lf 11879702699) (lf 11879702699)) (lf 123710025212113) (lf 3359091)) (node (node (lf 1302667) (lf 981901273039798324) (lf 1302667) (lf 1302667)) (node (lf 2089151) (lf 891813892429758502) (lf 2089151) (lf 2089151)) (lf 1630363545429098538) (lf 1008900880973791243)) (node (node (lf 120407194837147) (lf 1080980466318360660) (lf 120407194837147) (lf 120407194837147)) (lf 58829979623499) (lf 811091) (lf 1053968765970890854)) (node (node (lf 15235113123) (lf 1103490770423824406) (lf 15235113123) (lf 15235113123)) (lf 6376054807) (lf 3162383) (lf 1144050653250650136))) (node (node (node (lf 1409359877) (lf 981879282806980652) (lf 1409359877) (lf 1409359877)) (node (lf 16174686383) (lf 7305793435686459179020) (lf 16174686383) (lf 16174686383)) (lf 15772459235) (lf 3383707)) (node (node (lf 11879456909) (lf 1117012562409111604) (lf 11879456909) (lf 11879456909)) (node (lf 13356277955) (lf 936857586492899398) (lf 13356277955) (lf 13356277955)) (lf 16175177957) (lf 131948911951883)) (node (node (lf 88521223397517) (lf 1026943867054456918) (lf 88521223397517) (lf 88521223397517)) (lf 1495239061920104460) (lf 2007269) (lf 1035913683047514136)) (node (node (lf 15503646887) (lf 8191020976244990836744) (lf 15503646887) (lf 15503646887)) (lf 991317) (lf 3473717) (lf 954848888547082268))) (node (node (node (lf 581639) (lf 1008900880974135340) (lf 581639) (lf 581639)) (node (lf 1387137825643986964) (lf 7305793440084505690132) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 9003074083391570215076) (lf 126453166161944)) (node (node (lf 46732801122323) (lf 1144050653250650164) (lf 46732801122323) (lf 46732801122323)) (lf 1026937276495052932) (lf 140203907735759) (lf 136347495530507)) (node (node (lf 6375858207) (lf 8486529214475047567450) (lf 6375858207) (lf 6375858207)) (lf 16040845519) (lf 17114783975) (lf 126450682724376)) (node (node (lf 11745468587) (lf 6125039683181291503624) (lf 11745468587) (lf 11745468587)) (lf 999920078253867210) (lf 3375445) (lf 8486322014807327686684))) (node (node (node (lf 1155085) (lf 954863182198259764) (lf 1155085) (lf 1155085)) (node (lf 2039993) (lf 7305793441184017317910) (lf 2039993) (lf 2039993)) (lf 1108012517094375590) (lf 1053928081825431563)) (node (node (lf 86871553228934) (lf 9372062982216054931510) (lf 86871553228934) (lf 86871553228934)) (lf 7047094343) (lf 62129856913489) (lf 1026940568519524363)) (node (node (lf 15100813471) (lf 9150621013826612281444) (lf 15100813471) (lf 15100813471)) (lf 6107619411) (lf 1720444884563509310) (lf 125351037157400)) (node (node (lf 97318390292621) (lf 882806691161735176) (lf 97318390292621) (lf 97318390292621)) (lf 69825364451415) (lf 3539301) (lf 8855392004271011168284)))) (node (node (node (node (lf 1597573) (lf 8855464061865049227292) (lf 1597573) (lf 1597573)) (node (lf 12819226795) (lf 7231790286609372577804) (lf 12819226795) (lf 12819226795)) (lf 123709958095056) (lf 3252619)) (node (node (lf 1695879) (lf 1053958868151468084) (lf 1695879) (lf 1695879)) (node (lf 17114325175) (lf 891803992664358950) (lf 17114325175) (lf 17114325175)) (lf 130307900137643) (lf 1080958477897957420)) (node (node (lf 10671579283) (lf 9150566961834990714964) (lf 10671579283) (lf 10671579283)) (lf 129207314800843) (lf 2023669) (lf 1117021358502264843)) (node (node (lf 11611185315) (lf 134703462809670) (lf 11611185315) (lf 11611185315)) (lf 712789) (lf 3244321) (lf 7822194192156302082076))) (node (node (node (lf 11074084997) (lf 1053936877918650412) (lf 11074084997) (lf 11074084997)) (node (lf 16174686381) (lf 5903633724897170210836) (lf 16174686381) (lf 16174686381)) (lf 15504007363) (lf 3506559)) (node (node (lf 11879587985) (lf 1080987063388209204) (lf 11879587985) (lf 11879587985)) (node (lf 13624729795) (lf 999913478834339920) (lf 13624729795) (lf 13624729795)) (lf 1957999) (lf 136348770959412)) (node (node (lf 88521223348365) (lf 1144037459110920278) (lf 88521223348365) (lf 88521223348365)) (lf 5302214727) (lf 8121147495) (lf 94561490010136)) (node (node (lf 12416589991) (lf 6272568599774962565128) (lf 12416589991) (lf 12416589991)) (lf 794649) (lf 3424567) (lf 1026906483658752028))) (node (node (node (lf 1630343) (lf 8634058105779951190060) (lf 1630343) (lf 1630343)) (node (lf 11437512784544503578646) (lf 891794097059708948) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 61029942616103) (lf 136348770959384)) (node (node (lf 46732801187861) (lf 1035927976699150390) (lf 46732801187861) (lf 46732801187861)) (lf 6912925767) (lf 131407411994799) (lf 1008922874092453972)) (node (node (lf 14966595743) (lf 9371972930014716657754) (lf 14966595743) (lf 14966595743)) (lf 62128917192781) (lf 206716307161192) (lf 1116992771199516696)) (node (node (lf 8633859947400709554314) (lf 7305649318299359805448) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 999919527894007962) (lf 3359067) (lf 9371765730346996776988))) (node (node (node (lf 95118293049477) (lf 1116992771199516724) (lf 95118293049477) (lf 95118293049477)) (node (lf 12752142490) (lf 891795196571336726) (lf 12752142490) (lf 12752142490)) (lf 7047274597) (lf 1116978478823964700)) (node (node (lf 18143619768341) (lf 131948912230476) (lf 18143619768341) (lf 18143619768341)) (lf 7047012361) (lf 1657386792662138960) (lf 1117012563684425818)) (node (node (lf 15100813457) (lf 9372026978707803340900) (lf 15100813457) (lf 15100813457)) (lf 14295916691) (lf 140203773386943) (lf 136347495612440)) (node (node (lf 97318390243469) (lf 7305793433487435923464) (lf 97318390243469) (lf 97318390243469)) (lf 140202833862863) (lf 3178857) (lf 1026906483659030556)))) (node (node (node (node (lf 1335435) (lf 9150620974244193681436) (lf 1335435) (lf 1335435)) (node (lf 16040583343) (lf 7305604284502109274124) (lf 16040583343) (lf 16040583343)) (lf 123709823778976) (lf 3449251)) (node (node (lf 7600842271574581133446) (lf 123151745466420) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819308705) (lf 909820590197129258) (lf 12819308705) (lf 12819308705)) (lf 1071986469458690250) (lf 5100699659)) (node (node (lf 1286173) (lf 9150593983432754987092) (lf 1286173) (lf 1286173)) (lf 1053962173398212746) (lf 2023651) (lf 1144046255204073483)) (node (node (lf 15369347237) (lf 5534689829625983565832) (lf 15369347237) (lf 15369347237)) (lf 8120967255) (lf 3195179) (lf 8412490002516081475612))) (node (node (node (lf 13221601413) (lf 8633895976193365557292) (lf 13221601413) (lf 13221601413)) (node (lf 16174686353) (lf 675621314945531924) (lf 16174686353) (lf 16174686353)) (lf 1603338648727339076) (lf 85771235328024)) (node (node (lf 10403094675) (lf 1053967664244621364) (lf 10403094675) (lf 10403094675)) (node (lf 6778626117) (lf 8781587032269226901566) (lf 6778626117) (lf 6778626117)) (lf 69826438324327) (lf 1035927979182309430)) (node (node (lf 720662262378037388) (lf 1080990361923141718) (lf 720662262378037388) (lf 720662262378037388)) (lf 14027448519) (lf 8523800663) (lf 1116987273641295896)) (node (node (lf 12416589961) (lf 7453160220494521352200) (lf 12416589961) (lf 12416589961)) (lf 1558297154224275530) (lf 3227975) (lf 1116978477548339228))) (node (node (node (lf 106507) (lf 8486529189186280128556) (lf 106507) (lf 106507)) (node (lf 105015642742935) (lf 1071938082557460500) (lf 105015642742935) (lf 105015642742935)) (lf 108203214782563847118798886) (lf 85771235524636)) (node (node (lf 954848892909928580) (lf 8412697182392592056374) (lf 954848892909928580) (lf 954848892909928580)) (lf 126457193447558) (lf 140203773452463) (lf 125351037157387)) (node (node (lf 12819095703) (lf 9150612004428334268512) (lf 12819095703) (lf 12819095703)) (lf 131956429430990) (lf 16712106168) (lf 1008922871206674456)) (node (node (lf 26941055131661) (lf 7231871349203642138632) (lf 26941055131661) (lf 26941055131661)) (lf 15101305045) (lf 3490139) (lf 1035913683047907356))) (node (node (node (lf 774704907479523466) (lf 119852807847988) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 434205) (lf 1071939182069088278) (lf 434205) (lf 434205)) (lf 66528037642341) (lf 94567328546860)) (node (node (lf 2214797335) (lf 1035951066443415628) (lf 2214797335) (lf 2214797335)) (lf 565257) (lf 132507192107185) (lf 1080987063388209163)) (node (node (lf 2886000675) (lf 9372026979807314968678) (lf 2886000675) (lf 2886000675)) (lf 1531270608053633044) (lf 140203706269886) (lf 1144034160575987736)) (node (node (lf 1062946280693907620) (lf 882780300735184904) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 9371954918371161129118) (lf 3457387) (lf 8486484144393913319452)))) (node (node (node (node (lf 1597603) (lf 819749693805723692) (lf 1597603) (lf 1597603)) (node (lf 11879702701) (lf 7453232280287582666764) (lf 11879702701) (lf 11879702701)) (lf 6778806339) (lf 3187075)) (node (node (lf 3288473609) (lf 136347495612468) (lf 3288473609) (lf 3288473609)) (node (lf 12752191648) (lf 891809490222497840) (lf 12752191648) (lf 12752191648)) (lf 1071985919098699946) (lf 123151745187851)) (node (node (lf 2214830093) (lf 1026940568519524438) (lf 2214830093) (lf 2214830093)) (lf 44535388921869) (lf 1859763) (lf 85765396856856)) (node (node (lf 1368103) (lf 7231790284410349322248) (lf 1368103) (lf 1368103)) (lf 8120885273) (lf 3178801) (lf 9150359765465805717532))) (node (node (node (lf 1105927) (lf 1116987273641558060) (lf 1105927) (lf 1105927)) (node (lf 1466531) (lf 7231916391796985692180) (lf 1466531) (lf 1466531)) (lf 130307497435301) (lf 116557561364504)) (node (node (lf 12013756563) (lf 1080990361923141684) (lf 12013756563) (lf 12013756563)) (node (lf 125908377182341) (lf 936857581124190278) (lf 125908377182341) (lf 125908377182341)) (lf 132507192090799) (lf 125351037075467)) (node (node (lf 990879889489035404) (lf 1144050653250650198) (lf 990879889489035404) (lf 990879889489035404)) (lf 14966972619) (lf 7986667575) (lf 5771788312)) (node (node (lf 101166882275464) (lf 8781325793804024987656) (lf 101166882275464) (lf 101166882275464)) (lf 121510733373595) (lf 3440973) (lf 819740899860201500))) (node (node (node (lf 1155211) (lf 9150638997438796218412) (lf 1155211) (lf 1155211)) (node (lf 9076653868811560468630) (lf 891813891356016662) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 131407143297191) (lf 1008892084880637959)) (node (node (lf 116558702747780) (lf 9150620988537844842550) (lf 116558702747780) (lf 116558702747780)) (lf 581701) (lf 9372026984762365821102) (lf 131948912230411)) (node (node (lf 87046200935750735069642768) (lf 9150639026026098540640) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 131956429430928) (lf 16376496348) (lf 1117009263874179096)) (node (node (lf 26941055082509) (lf 7305676339897124077576) (lf 26941055082509) (lf 26941055082509)) (lf 53332690034775) (lf 3391845) (lf 1144000075715411996))) (node (node (node (lf 1187975) (lf 131948912148532) (lf 1187975) (lf 1187975)) (node (lf 69823216672799) (lf 891800694129475616) (lf 69823216672799) (lf 69823216672799)) (lf 13282196226605860044900) (lf 954857684640038923)) (node (node (lf 1677893641) (lf 1117024657037197388) (lf 1677893641) (lf 1677893641)) (lf 7047094281) (lf 132507124760752) (lf 1080989262411497483)) (node (node (lf 15235063971) (lf 9372063014101892137072) (lf 15235063971) (lf 15235063971)) (lf 9003002017000365523092) (lf 3547567) (lf 1080990361923141656)) (node (node (lf 3288719403) (lf 891787499989942280) (lf 3288719403) (lf 3288719403)) (lf 6510338129) (lf 3441009) (lf 8412724189696705167388))))) (node (node (node (node (node (lf 1138821) (lf 9371954881531346681884) (lf 1138821) (lf 1138821)) (node (lf 12819243183) (lf 999873891047030792) (lf 12819243183) (lf 12819243183)) (lf 123710025212065) (lf 3391859)) (node (node (lf 1433739) (lf 1008922871206674484) (lf 1433739) (lf 1433739)) (node (lf 17114325175) (lf 936849888703545382) (lf 17114325175) (lf 17114325175)) (lf 1630363545428901930) (lf 1026915279751708683)) (node (node (lf 10537361555) (lf 1117009263874195540) (lf 10537361555) (lf 10537361555)) (lf 99739700883462732043010058) (lf 811059) (lf 1080990363735162982)) (node (node (lf 1351717) (lf 1103475377529241626) (lf 1351717) (lf 1351717)) (lf 5839052823) (lf 3211535) (lf 774704901304713244))) (node (node (node (lf 4630683653) (lf 1008900880973856812) (lf 4630683653) (lf 4630683653)) (node (lf 1450157) (lf 7453376395475658784780) (lf 1450157) (lf 1450157)) (lf 15369789635) (lf 3408255)) (node (node (lf 14026940557) (lf 1026943867054456884) (lf 14026940557) (lf 14026940557)) (node (lf 13624713411) (lf 999907981276201030) (lf 13624713411) (lf 13624713411)) (lf 16175177901) (lf 131950724382772)) (node (node (lf 121506840682651) (lf 1053965465221333078) (lf 121506840682651) (lf 121506840682651)) (lf 1495237412451287052) (lf 2007253) (lf 1053928081825431576)) (node (node (lf 8486322024707295297670) (lf 5682272789415183171592) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 696345) (lf 3506485) (lf 85767678754844))) (node (node (node (lf 1122439) (lf 1116987273641639980) (lf 1122439) (lf 1122439)) (node (lf 1499191) (lf 7453367392674450538516) (lf 1499191) (lf 1499191)) (lf 1099008066820014244) (lf 136347495104519)) (node (node (lf 29139004497941) (lf 1008906378532192310) (lf 29139004497941) (lf 29139004497941)) (lf 1026937276495052932) (lf 140203907735727) (lf 136348770959436)) (node (node (lf 10805829787) (lf 8634103167064992415834) (lf 10805829787) (lf 10805829787)) (lf 1712209) (lf 17114783927) (lf 131948911951896)) (node (node (lf 11611234467) (lf 7231844327605877866504) (lf 11611234467) (lf 11611234467)) (lf 999920078253867162) (lf 3391829) (lf 8633895967397272535068))) (node (node (node (lf 42334217805837) (lf 100061329932340) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819259563) (lf 7674728322658879438870) (lf 12819259563) (lf 12819259563)) (lf 1108016365720617126) (lf 1080949679992307723)) (node (node (lf 100065692762246) (lf 1008922871206674508) (lf 100065692762246) (lf 100065692762246)) (lf 5436399625) (lf 62129856913457) (lf 1026940571136852058)) (node (node (lf 10805813393) (lf 9371981942711529554020) (lf 10805813393) (lf 10805813393)) (lf 5839151123) (lf 140204310388959) (lf 126450683002904)) (node (node (lf 95119232770189) (lf 891813890416492552) (lf 95119232770189) (lf 95119232770189)) (lf 123710025195727) (lf 3359079) (lf 9150539909450900865052)))) (node (node (node (node (lf 1204359) (lf 9150611967044938924060) (lf 1204359) (lf 1204359)) (node (lf 16040452267) (lf 7453151215494289850380) (lf 16040452267) (lf 16040452267)) (lf 123709958095008) (lf 3375481)) (node (node (lf 1433759) (lf 1080980466318344244) (lf 1433759) (lf 1433759)) (node (lf 17114325167) (lf 8781587019075087368230) (lf 17114325167) (lf 17114325167)) (lf 131407411962059) (lf 1116987273641295883)) (node (node (lf 14698143899) (lf 8486511196778003169364) (lf 14698143899) (lf 14698143899)) (lf 129207314768067) (lf 2007267) (lf 1117021359777448042)) (node (node (lf 15369281699) (lf 5534653800828964536328) (lf 15369281699) (lf 15369281699)) (lf 8120885333) (lf 3162407) (lf 774704903586414620))) (node (node (node (lf 13221568645) (lf 1080958476085526572) (lf 13221568645) (lf 13221568645)) (node (lf 132503030833297) (lf 828744804740546580) (lf 132503030833297) (lf 132503030833297)) (lf 15772442819) (lf 9060122635)) (node (node (lf 14027071633) (lf 1117015860944044084) (lf 14027071633) (lf 14027071633)) (node (lf 14161633475) (lf 1071971072872398928) (lf 14161633475) (lf 14161633475)) (lf 62129856929895) (lf 139646432870411)) (node (node (lf 121506840682645) (lf 1117018059967332438) (lf 121506840682645) (lf 121506840682645)) (lf 6375989323) (lf 8121147479) (lf 94563771711512)) (node (node (lf 12416589989) (lf 828744803935240200) (lf 12416589989) (lf 12416589989)) (lf 8120967193) (lf 3522871) (lf 1035913683047710748))) (node (node (node (lf 9739988966106397196292) (lf 8855419034664868462636) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11437512780695877238806) (lf 7674755343157132083220) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 57731273252903) (lf 774704900767711243)) (node (node (lf 117108525670547) (lf 1080963973643943990) (lf 117108525670547) (lf 117108525670547)) (lf 98531217821735768159698950) (lf 140203773485263) (lf 1026937269984591883)) (node (node (lf 10671579287) (lf 9150621008329054142554) (lf 10671579287) (lf 10671579287)) (lf 7584096337) (lf 16712122612) (lf 5771984920)) (node (node (lf 1417261) (lf 8191093033839028895752) (lf 1417261) (lf 1417261)) (lf 15101305051) (lf 3391835) (lf 954848888547278876))) (node (node (node (lf 6346382602072256233604) (lf 1144014369366392884) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12752076954) (lf 7674755344256643710998) (lf 12752076954) (lf 12752076954)) (lf 66528037642343) (lf 1144000075715018763)) (node (node (lf 13745439023113) (lf 136347495612492) (lf 13745439023113) (lf 13745439023113)) (lf 7047094341) (lf 1657386792662138928) (lf 1144034160575987723)) (node (node (lf 1008894837821505680) (lf 9372063007504822370404) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 14698569923) (lf 140204243271902) (lf 139646433148952)) (node (node (lf 130304007577741) (lf 7453367386077380771848) (lf 130304007577741) (lf 130304007577741)) (lf 140202833862815) (lf 3359083) (lf 1053928081825906716)))) (node (node (node (node (lf 1597579) (lf 9150638988642703196188) (lf 1597579) (lf 1597579)) (node (lf 1450033) (lf 7453178237092054122508) (lf 1450033) (lf 1450033)) (lf 1859683) (lf 3473785)) (node (node (lf 3288473613) (lf 125351037157428) (lf 3288473613) (lf 3288473613)) (node (lf 12819243169) (lf 891813893100847152) (lf 12819243169) (lf 12819243169)) (lf 1071986469458690218) (lf 116557561364532)) (node (node (lf 18143888236565) (lf 8855473099850629562452) (lf 18143888236565) (lf 18143888236565)) (lf 1053962173196812426) (lf 2023635) (lf 1144050653250650123)) (node (node (lf 15369281669) (lf 5903624711100845686792) (lf 15369281669) (lf 15369281669)) (lf 6510272537) (lf 3375405) (lf 8486276978811053899804))) (node (node (node (lf 11074183301) (lf 8855256905078282829868) (lf 11074183301) (lf 11074183301)) (node (lf 1466419) (lf 7231844334202947633172) (lf 1466419) (lf 1466419)) (lf 1603338648727339044) (lf 94567328481304)) (node (node (lf 10403111059) (lf 1080989262411497524) (lf 10403111059) (lf 10403111059)) (node (lf 6778691653) (lf 7674737355146901635140) (lf 6778691653) (lf 6778691653)) (lf 132507192090855) (lf 1116992771199516683)) (node (node (lf 990879889489084564) (lf 1117019159478976598) (lf 990879889489084564) (lf 990879889489084564)) (lf 14966989007) (lf 8523800631) (lf 1144008871808172056)) (node (node (lf 101166882275492) (lf 7674521149379438624776) (lf 101166882275492) (lf 101166882275492)) (lf 1558297154224275482) (lf 3244363) (lf 1144000075715215388))) (node (node (node (lf 221195) (lf 9150611975841031946284) (lf 221195) (lf 221195)) (node (lf 7010591510958326464662) (lf 7674593214670058078230) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 108203214782563297027211302) (lf 85767007469579)) (node (node (lf 116558702747794) (lf 8855446061760190873654) (lf 116558702747794) (lf 116558702747794)) (lf 126457663250566) (lf 9372026984762366017742) (lf 126450683002891)) (node (node (lf 14966579351) (lf 9371972933313251541088) (lf 14966579351) (lf 14966579351)) (lf 123159329751184) (lf 2007277) (lf 1026937269984591896)) (node (node (lf 3020251173) (lf 7305658325498614562824) (lf 3020251173) (lf 3020251173)) (lf 15101304989) (lf 3473761) (lf 1053928081825824796))) (node (node (node (lf 774704907278172292) (lf 123151745384500) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 368669) (lf 7305631313796454940698) (lf 368669) (lf 368669)) (lf 7584161893) (lf 819749693805658123)) (node (node (lf 1677910025) (lf 1080987063388209228) (lf 1677910025) (lf 1677910025)) (lf 7046995977) (lf 132507124990160) (lf 1117015861950873696)) (node (node (lf 11208532131) (lf 9372063008604333998182) (lf 11208532131) (lf 11208532131)) (lf 121510330671253) (lf 3195139) (lf 1026943867054456856)) (node (node (lf 1062946280693907596) (lf 7453376393276635529224) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1144037465621381278) (lf 3506539) (lf 8634058096983858167836)))) (node (node (node (node (lf 7158066364012550996100) (lf 94563100688428) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 132503030849709) (lf 765688909446594572) (lf 132503030849709) (lf 132503030849709)) (lf 6778806307) (lf 3219847)) (node (node (lf 5436219409) (lf 139646433148980) (lf 5436219409) (lf 5436219409)) (node (lf 12752126112) (lf 104465953521726) (lf 12752126112) (lf 12752126112)) (lf 16175177963) (lf 123154631229492)) (node (node (lf 1946329101) (lf 1035947767908483158) (lf 1946329101) (lf 1946329101)) (lf 42336231399437) (lf 1728691) (lf 85767007469592)) (node (node (lf 10847144907794593103878) (lf 7305577260705321746440) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 794709) (lf 3211569) (lf 9371720694350722990108))) (node (node (node (lf 73735) (lf 954857684774584364) (lf 73735) (lf 73735)) (node (lf 1466515) (lf 936849887495585812) (lf 1466515) (lf 1466515)) (lf 1099008066820260036) (lf 9060401176)) (node (node (lf 14161240211) (lf 1117019159478976564) (lf 14161240211) (lf 14161240211)) (node (lf 125358554259650) (lf 999907975907491910) (lf 125358554259650) (lf 125358554259650)) (lf 140203907735783) (lf 125353654517836)) (node (node (lf 2214846487) (lf 8412724223781565628506) (lf 2214846487) (lf 2214846487)) (lf 16040714443) (lf 17114800375) (lf 119852807651352)) (node (node (lf 101166882259080) (lf 6272586614173472079880) (lf 101166882259080) (lf 101166882259080)) (lf 122610245066907) (lf 3457357) (lf 8043600157037493141532))) (node (node (node (lf 1269899) (lf 9150666019036560490540) (lf 1269899) (lf 1269899)) (node (lf 1515703) (lf 936849887629803542) (lf 1515703) (lf 1515703)) (lf 1108016365720846534) (lf 1008892084880637963)) (node (node (lf 1237015) (lf 9150639002936354357302) (lf 1237015) (lf 1237015)) (lf 7047012421) (lf 9372026984762097385646) (lf 136348502523990)) (node (node (lf 10625756950164750401552) (lf 9150666047623862812768) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 1728595) (lf 2089087) (lf 1144030862041055256)) (node (node (lf 3020201997) (lf 7453250292487068925960) (lf 3020201997) (lf 3020201997)) (lf 69825498701915) (lf 3424613) (lf 8412670146501176623132))) (node (node (node (lf 1302673) (lf 136347495530548) (lf 1302673) (lf 1302673)) (node (lf 1564855) (lf 1071944679627227168) (lf 1564855) (lf 1564855)) (lf 1925227) (lf 94563771711499)) (node (node (lf 2214797321) (lf 1144050653250650188) (lf 2214797321) (lf 2214797321)) (lf 860169) (lf 132506990543024) (lf 1080989264223535204)) (node (node (lf 11476983971) (lf 1103490769484300296) (lf 11476983971) (lf 11476983971)) (lf 1098999269653250196) (lf 3178761) (lf 1117019159478976536)) (node (node (lf 3288719399) (lf 8781541966586139164680) (lf 3288719399) (lf 3288719399)) (lf 6510338081) (lf 3457393) (lf 8486511165991677591580))))) (node (node (node (node (node (lf 1204357) (lf 8486529180390187106332) (lf 1204357) (lf 1204357)) (node (lf 16040468655) (lf 1071931485487693832) (lf 16040468655) (lf 16040468655)) (lf 123710025113761) (lf 3424627)) (node (node (lf 1695883) (lf 1026937269984591924) (lf 1695883) (lf 1695883)) (node (lf 17114325167) (lf 101166210678822) (lf 17114325167) (lf 17114325167)) (lf 1630361895557480490) (lf 1053936877918584843)) (node (node (lf 120407060603027) (lf 1144030862041071700) (lf 120407060603027) (lf 120407060603027)) (lf 120410416439491) (lf 679987) (lf 1117019160754192486)) (node (node (lf 55528894341157) (lf 1103492969715548186) (lf 55528894341157) (lf 55528894341157)) (lf 52232641372183) (lf 3473693) (lf 6715389547731715719196))) (node (node (node (lf 9463472261) (lf 1026915279751774252) (lf 9463472261) (lf 9463472261)) (node (lf 16174686381) (lf 891789699013197836) (lf 16174686381) (lf 16174686381)) (lf 15369789603) (lf 3441023)) (node (node (lf 10805715081) (lf 1035951066443415604) (lf 10805715081) (lf 10805715081)) (node (lf 14161584323) (lf 108864000032838) (lf 14161584323) (lf 14161584323)) (lf 15906676909) (lf 136347495333895)) (node (node (lf 86322065875085) (lf 1080987063388209238) (lf 86322065875085) (lf 86322065875085)) (lf 1495239061920055308) (lf 2023543) (lf 1080949679992307736)) (node (node (lf 11879637157) (lf 5903633718300100444168) (lf 11879637157) (lf 11879637157)) (lf 8120868889) (lf 3522869) (lf 981870486713958428))) (node (node (node (lf 1237127) (lf 8265123224305089069100) (lf 1237127) (lf 1237127)) (node (lf 34638307581975) (lf 7674728321559367811092) (lf 34638307581975) (lf 34638307581975)) (lf 1892455) (lf 136348502523928)) (node (node (lf 46731190542357) (lf 1116992771199696950) (lf 46731190542357) (lf 46731190542357)) (lf 125358554259588) (lf 140203773485287) (lf 139646433067019)) (node (node (lf 10805829783) (lf 8855464095949909688410) (lf 10805829783) (lf 10805829783)) (lf 6510223437) (lf 16577781943) (lf 136347495333912)) (node (node (lf 129204227498147) (lf 7305631303900850290696) (lf 129204227498147) (lf 129204227498147)) (lf 999920078253801626) (lf 3473749) (lf 8855256896282189807644))) (node (node (node (lf 80999653353768227677749252) (lf 1008906378532012084) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819194011) (lf 7674737329858134196246) (lf 12819194011) (lf 12819194011)) (lf 62129454243941) (lf 1080949681804935196)) (node (node (lf 100066162565254) (lf 1035944469373550668) (lf 100066162565254) (lf 100066162565254)) (lf 860231) (lf 62129856716849) (lf 1053962166686400523)) (node (node (lf 123705863938193) (lf 9150639028225121796196) (lf 123705863938193) (lf 123705863938193)) (lf 14698586323) (lf 140204310388927) (lf 128649974693912)) (node (node (lf 130303739125925) (lf 909828288926007304) (lf 130303739125925) (lf 130303739125925)) (lf 140202833862875) (lf 3424615) (lf 9371900838335818137628)))) (node (node (node (node (lf 1597575) (lf 9371972895929856196636) (lf 1597575) (lf 1597575)) (node (lf 12819226791) (lf 7674512144379207122956) (lf 12819226791) (lf 12819226791)) (lf 1013431976714698912) (lf 3408249)) (node (node (lf 1695903) (lf 1117009263874179124) (lf 1695903) (lf 1695903)) (node (lf 17114325151) (lf 792726999885283370) (lf 17114325151) (lf 17114325151)) (lf 131407411962027) (lf 1116987274916986924)) (node (node (lf 14698111123) (lf 8634085149367948017748) (lf 14698111123) (lf 14698111123)) (lf 981897982089117834) (lf 2007251) (lf 1144042956669141003)) (node (node (lf 125905692565667) (lf 7231754255613330292744) (lf 125905692565667) (lf 125905692565667)) (lf 5839167513) (lf 3211559) (lf 8043555121041219354652))) (node (node (node (lf 10000375941) (lf 1116987273641361452) (lf 10000375941) (lf 10000375941)) (node (lf 1450129) (lf 7231799298206673846292) (lf 1450129) (lf 1450129)) (lf 15772442787) (lf 85770966892568)) (node (node (lf 14027202705) (lf 1144037459110920244) (lf 14027202705) (lf 14027202705)) (node (lf 15235375299) (lf 122058139566174) (lf 15235375299) (lf 15235375299)) (lf 69826572574827) (lf 100061329932299)) (node (node (lf 121506840682637) (lf 1144039658134208598) (lf 121506840682637) (lf 121506840682637)) (lf 6375989319) (lf 8121147447) (lf 1008900880973791256)) (node (node (lf 11879620745) (lf 7231799291609604079624) (lf 11879620745) (lf 11879620745)) (lf 991257) (lf 3547567) (lf 1053928081825628188))) (node (node (node (lf 79174032212100) (lf 9150566939844758159404) (lf 79174032212100) (lf 79174032212100)) (node (lf 101717107957911) (lf 909808495569223700) (lf 101717107957911) (lf 101717107957911)) (lf 61029808136231) (lf 774704907143184412)) (node (node (lf 117108525670533) (lf 1116992771199778870) (lf 117108525670533) (lf 117108525670533)) (lf 113263053914246) (lf 140203773485231) (lf 1053958868151468043)) (node (node (lf 12819095707) (lf 9150639022727563657306) (lf 12819095707) (lf 12819095707)) (lf 132506252353743) (lf 136905708437688) (lf 136347495530520)) (node (node (lf 26941055131685) (lf 6272640657369000624136) (lf 26941055131685) (lf 26941055131685)) (lf 14832853205) (lf 3440987) (lf 1008892084881031196))) (node (node (node (lf 702640716170477700) (lf 116553870311476) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11946770586) (lf 936831192845123606) (lf 11946770586) (lf 11946770586)) (lf 7584161895) (lf 94561490010119)) (node (node (lf 1677910037) (lf 1026940568519524428) (lf 1677910037) (lf 1677910037)) (lf 5436383241) (lf 1657386792661942320) (lf 1026943867054456843)) (node (node (lf 2617548835) (lf 9150639029324633423974) (lf 2617548835) (lf 2617548835)) (lf 14698569875) (lf 140204243271870) (lf 1026940568519524376)) (node (node (lf 130303739076749) (lf 7674728314962298044424) (lf 130303739076749) (lf 130303739076749)) (lf 140202699612367) (lf 3391851) (lf 1116978477548617756)))) (node (node (node (node (lf 1335443) (lf 9150666010240467468316) (lf 1335443) (lf 1335443)) (node (lf 1369121227842879504) (lf 7231844329804901122060) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 6913040483) (lf 3506553)) (node (node (lf 5435957261) (lf 128649974693940) (lf 5435957261) (lf 5435957261)) (node (lf 12416589985) (lf 936849889374634032) (lf 12416589985) (lf 12416589985)) (lf 1071986469458493610) (lf 5771788299)) (node (node (lf 15944730714125) (lf 9150621005030519259220) (lf 15944730714125) (lf 15944730714125)) (lf 8634058124478159274122) (lf 2023603) (lf 1144050654123114616)) (node (node (lf 125905692565637) (lf 6124985639985762959368) (lf 125905692565637) (lf 125905692565637)) (lf 991319) (lf 3391789) (lf 8633850931400998748188))) (node (node (node (lf 13221666949) (lf 9150404810258172526636) (lf 13221666949) (lf 13221666949)) (node (lf 3691421747) (lf 7305631310497920057364) (lf 3691421747) (lf 3691421747)) (lf 1603336999258325028) (lf 9328558104)) (node (node (lf 12013723795) (lf 1117018059967332404) (lf 12013723795) (lf 12013723795)) (node (lf 55531042086981) (lf 891820485338775620) (lf 55531042086981) (lf 55531042086981)) (lf 140203907735787) (lf 5771984907)) (node (node (lf 990879889489084556) (lf 1080992560946430038) (lf 990879889489084556) (lf 990879889489084556)) (lf 16040730831) (lf 7986798679) (lf 5100699672)) (node (node (lf 96768164659336) (lf 8191029983444245594120) (lf 96768164659336) (lf 96768164659336)) (lf 1558297154224209946) (lf 3375437) (lf 819740899189112860))) (node (node (node (lf 352267) (lf 8855473077860397006892) (lf 352267) (lf 352267)) (node (lf 9076653869361651925158) (lf 828759098526138390) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 131407143526599) (lf 954848892238331932)) (node (node (lf 116558232961156) (lf 9150593966940080570422) (lf 116558232961156) (lf 116558232961156)) (lf 1035941177349128326) (lf 9372026984762366017710) (lf 126453166162006)) (node (node (lf 14966841503) (lf 9150621011627589025888) (lf 14966841503) (lf 14966841503)) (lf 131955422773392) (lf 2007261) (lf 1035944469373550616)) (node (node (lf 3020251149) (lf 7453232278088559411208) (lf 3020251149) (lf 3020251149)) (lf 14832803997) (lf 3514795) (lf 1080949679992700956))) (node (node (node (lf 81605370723245044590002182) (lf 125351037075508) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1564735) (lf 7453250302382673575962) (lf 1564735) (lf 1564735)) (lf 8121032805) (lf 819749699509993516)) (node (node (lf 18143619751945) (lf 1117015860944044108) (lf 18143619751945) (lf 18143619751945)) (lf 860241) (lf 132507124990128) (lf 1117015860944044043)) (node (node (lf 11476967587) (lf 9150666053121420951658) (lf 11476967587) (lf 11476967587)) (lf 1098999269653364932) (lf 3449251) (lf 1117015860944044056)) (node (node (lf 1062944631225090188) (lf 7674737322161552801800) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1144036915530023070) (lf 3375473) (lf 8855419025868775440412)))) (node (node (node (node (lf 1089541) (lf 954857684640104492) (lf 1089541) (lf 1089541)) (node (lf 1450159) (lf 891813890684928012) (lf 1450159) (lf 1450159)) (lf 7181492323) (lf 3416479)) (node (node (lf 9731940489) (lf 1026940568519524404) (lf 9731940489) (lf 9731940489)) (node (lf 12349472928) (lf 891820490707484740) (lf 12349472928) (lf 12349472928)) (lf 15906726117) (lf 125351036878859)) (node (node (lf 10477894764999764770828) (lf 1080983764853276758) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 44535388872717) (lf 1108019663920054450) (lf 85767678558232)) (node (node (lf 88859811120685952352403462) (lf 7453151213295266594824) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 8120967253) (lf 3375413) (lf 819740897712701468))) (node (node (node (lf 188423) (lf 9150539918246993887276) (lf 188423) (lf 188423)) (node (lf 3557187621) (lf 101165002719252) (lf 3557187621) (lf 3557187621)) (lf 1099008066820260004) (lf 123154362794008)) (node (node (lf 7748434236364146507923) (lf 1117021358502264884) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 116561454579844) (lf 8781650092559614853200) (lf 116561454579844) (lf 116561454579844)) (lf 132507192058063) (lf 128649974611979)) (node (node (lf 6375612447) (lf 8486511200076538052698) (lf 6375612447) (lf 6375612447)) (lf 14966972615) (lf 16712130791) (lf 123151745187864)) (node (node (lf 1400875) (lf 7231817306008113594376) (lf 1400875) (lf 1400875)) (lf 122610245001371) (lf 3490125) (lf 8264961085922410414108))) (node (node (node (lf 1400971) (lf 9372062976718496792620) (lf 1400971) (lf 1400971)) (node (lf 16711622839) (lf 101165136936982) (lf 16711622839) (lf 16711622839)) (lf 1108016365720846502) (lf 1008892087766876188)) (node (node (lf 47832447000599) (lf 9150666024534118629430) (lf 47832447000599) (lf 47832447000599)) (lf 4765294601) (lf 9372022478413690945710) (lf 136347495612427)) (node (node (lf 10805829789) (lf 9372063005305799114848) (lf 10805829789) (lf 10805829789)) (lf 5839167571) (lf 1720444884563640414) (lf 119852807929880)) (node (node (lf 11068262641749675245580) (lf 8191120055436793167880) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 69825498701911) (lf 3457381) (lf 8486457122796149047324))) (node (node (node (lf 1433745) (lf 139646433067060) (lf 1433745) (lf 1433745)) (node (lf 1564847) (lf 101166076461092) (lf 1564847) (lf 1564847)) (lf 61030076604459) (lf 94567328825388)) (node (node (lf 1269787) (lf 1008922871206690900) (lf 1269787) (lf 1269787)) (lf 1663051) (lf 974947) (lf 1117018061242564708)) (node (node (lf 12013854883) (lf 1103466580496564236) (lf 12013854883) (lf 12013854883)) (lf 6376054867) (lf 3227913) (lf 1117021358502264856)) (node (node (lf 3154468903) (lf 7674755336560062316552) (lf 3154468903) (lf 3154468903)) (lf 6510223393) (lf 3482023) (lf 8634085118581622439964))))))
set_option maxRecDepth 524288 in
private def p18160 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17442f984af090213fc2af4bc9814601c25e3c27d047209a25e2c357081d2f0e14f82050825179620b843488a7114c2f285d89783089414f455384c6154a5dfc3d30ab5036e1e9837681ab036c00380d4977b12bc2b04b838bea16fc5c14bbb86ce0dda5dcc49d0ab52ede15582d6976b129c2ad4bb38b7217c2163c4a309f90af615e800b058d1b5615282be8c831b541cc8640976317442de8324975f0f3c1b38378975b148c2ad4bab821204e25d4c23109ed2e9e0e4826e974b12bc2424ba38846124a5d0c5110ab52e7e0b4829a97370f445cd4b9d8bda16da5cdc10907892e661ee83b6972f12842ad4b9584620a7a5c9c427084a00725c8c36707852e3e02c8057090908b610e822c971b142c2ad4b8b898a024a5c4c16702c2024a5c3c4790a952e062fa85bf17012e1619184e309092e0e02c805317030d241914b7f8a1a124a5bec1c909292dee211843e96f307241344b77868e0c8a5bac5bd0ba12dce0bb81ca96e301640298b6896df016402b8b6296db18442f84b6b844a0a625b4c34b064515a62b4826a96cf0a0c2b74b65866a0d440494b638832121a5b0c3610771161e02a805900a6047c19185bd0b0d2d7e019806e96bb10a42494b5b87aa04ea5acc02700dd2d161de80bc8c3f127c30f4459885e2d1222bc45708b2147a5abc5250ab52d561eb855a854f0a9c15f4b538bba173c1d94b51898615b25a7c2a315ad2d36211843c969712dc24b4b3b808e2cea59bc2810125081610281571669188e0ab862295db137426d8a258852126225cc4b90125188e1098aec8c3f108c24c40b18162038a30eca25089a28a230dc2a3059d184e21d855a8c13006c16046078a42156a301c15301cd05e60bc819885a30d0416845ff80562b922bfc153016203a201ec57f0079179e0528070855302b40b642a785520a9c28f459b81ae0f5c09b458d815a0d5212cc58d0b36085a12ac2550a2e0962033c05300cd1606196858085ef012c59b404d85f20bda01ec03d00990b3602182cc833f01040cf430580b20c122eec6130c0d175e30985e68b57184c2d545b98c2617722d7c61f0b71165e30f859680ef186c03b45a78b5e169a2c4c5af0b11174e2eb85d28b93175c2e445bf8bae16fa2f9c5ff0be517a62ff85e88b7b17fc2de45df8bfe177a2bac6230ae917b631185ec8bcb188c2f240018c3a0002284c6090a1115d63018508800315d4000454d80be1532104c05f04112b5e0258ad6861f0184187407580b601d2038c05b00e110fe291843e86230184188431580c20c520d2c0490349072e02f81ca86f314941bc40e9808e03a2039c05b00e5038e02380e2887b148c21e44458a461112220c5230881110e291844286fb14941be43778a4a0dda1bdc52506f502f602e80bc8223017408842d380960b4a16ac04b05a92d2629f8b0895df0aac5774b47805a2b9a563c049158d2d16216801c95e302c4072c04701c917f604d85fc8b3b051c073c04701cd01be02d806e8b2716742c940e1808e051c0708007008e2bc2575c40715d5013e0138045009d0b5e02582d6968712840fa4b41896e15ca59fc5150ae12cf602e815116692cee0a3809295b700b456d4b39841a137a0cec04103392cde057833301252cd6057833501252cce10f809286270184189422d845a024a598c0ab02d90c5e03083168b070cd41fb40778b0601da302c61f0c0a1422597c0b10c1516162c28076965b0f6c4aa41c180ae07023acc759018a03243f047598eb2032c3924b2b8a52152a594c6250b9b187c2e646118c2618422e2c61f0b892c9e12e8298964b05a414e4b238a660f7c2b1462188d22b4a036c0a100d9168631186210b412c8619b80928c17011c0a9825101c1164630585908aff182c2bf45fd8082008c02642198bfa086258fcacb0bb12c5e2848b170bb12c760b4829e9637009c01481388b67182c2d9458185420e1c166406780ce085c2c0859d8c3a167258cc0610662024a095c4b3105101b602d812b00d9163630d858c8b63186c2d84b178c46180a58ac6250bdf187c2f74b13842e17f603b859b0c36160a036c02f00d915e62bc85fc809f027c0274b11872e1cb2566c529159916b625e856e8af715ec2d645a18a52158a2a8c61f0b41097e2a0852104be15422a7c5210a9d2c3e29a85628b53188c2d44b0d84e61e4a585c0df04952c2629082630aa1181e3038508960f14f42b745c38b86172e31185ca960b05a420945778aee16ac1254b0384d609b411d81ca960308cc11180928a9b060c10681ca841308240e5435b8a2614342a6435386a602041ad4aff800e006415f4afd80be05dc10581ca95f70a0c1354af985ee280c17389f695ef01f404083f095eb0cfc0aa83f095e70204047816c85ef0bdc17089fa859f012c1674af1814e013a0bdc087011600720bcc17902f6147a577c04b06720b3a576c34301252bae19a8ae982960fc2573c0a715cb011402745538a42154a571c20709b92b86204855a95bf100c2ad4ad980c20a9456c4add86660b4602582a305a12b6e02280a9009d2b66198830e95af0ccc1674ad586061212569c54b086a2b4630785db8c3e176a567c30307712b362a585610c1a2b2e3118620817b02f40884927959624441c6892695970e4c1cf890295930da41b5801c958f05f410481a4958b0f6c561c3630765) (ReplayFast.packedGroup 6 0x17942588452808b0e3c1ca839b122500360168ae48007003400182e9008e011417389b88093163c0ce403b877e0442006c12d000603bc1c24003809a04b4023804b0006296c076800d156e30f42038abb1549000e006804d00960a5c00182fd1535000e044800d025a013408a80ed01360304045807b0096012401d8a1900060bf45458ab903fa17f42be8bd100ee2af2001c00f00062b645d782be80ef050403b41158096011c6294089809a012c4c54023835a10fa006c04d0096003417e8a7a801b1bd4011813d008e012c09f8a691306013409680f7018230f4201800d0d9204ec3174023811601ec1aa804d025a03dc04c8023011200f601e858a81130fe4026812d01ee02640ad800d8112044c006804b025a013408b811502220f3408c86391896288c17a8a268c73012c4c0855a822f044c08b404d825a013431c463d80ae05cc0004639808a012c02389b101de18f2026c045009618e402689f68c7318fc022804b008e26c409680c112fa271c07580450096011c4d88383072e0e2c4fc86470c72100c584851506f125f6022804b008e26c4203838313f11b764e289c905b2271a1fdc3fb13e60b6450146d193ee0bb44fd46c9811601ec53a835687fb0b644da43fb85c627ba170cb2909d50b6e2588450825b0fec0078003025a0f541e982bf001a000c069804b008a0b6c4ce82f314850b6e17482db133504b661e83fb0dba0b84368812d12fa0ff4025804718820bcc17c8ab514ce0dd41c186c8825b022403d812d02d91b46006800307aa0f4c06943fb8dba284c627897d009601141ec804713ee26c41fd838308161b42627c2e9189d284e50982e91426012c0238c5118a70bf45354c51942603d436e8abb870618f2509cabb18962aec509855a9577012c0228abb05f70b9c17889ea85c3012c17082e905f50b86025804505c2267255bc2e905f22a8a4bec2e912f9262e17982fd156d0ff61ec804b008e01144e383fd13620e0c36846f58096011402686f5189e27da37ac2e705d2280a36ec6f505d21bd40258a190dea0bf417986dd18a2100c0258ab71316156c625c08b00f6312c1ab4c5180960bf455e4c4f8096286237ac6f512fb012c0228af88b43168459546f58dba1bd4045807b009601141ab8c5105ce0bc44be8c4f13d5314655d8a1300f6022c1ab8c4f98962b7a55dc04b008a2aae4fd82db13e529d600185e7149312942ad4a13801e000c292852305851bd6022804b13f20b9c50246dd8dba2aac50986f494330be417e8aba85f7292417d8a4a94270e5c3684385870a18f2170c2e113411b761fc86dc93df0b744f74465884210fa230c4650a26118208bc07b000601ba08ac11514ea045c50c4115823204545094c4d8a52157a36ecaab07520e4436e4c4b801e000c25182c0988f022c0078c4698930f3c2ad4c47893a0c424f2ca9f13c93116251843c9887105c2194c3f84560a7a61dc99d05b2266a54fc2e505de2a7a555c263155601142a78c3f18760b941718a0498830e741c586d08c7f18fc1cc83ab0da118fe31f83910c7930fe04580890a7a0fd2555cc231556022c04483f49557098c045807b06aa2aaa61ec07b01160d5261dc04b154930e62a0854e986f0f440848134986b0a0c14e4c3387a2156a618c4a7088930be210846295430b7c5504c2d8a7a153a615c23904d530a60a680e298270f5c1bb4ad586820b5a49bc2a5061d247e2a2856e833f07fc0cf48cd806e0b02246c33d091a0abc18845018a5a14bc29388cd0a02247c1f38c128a0314b429788cd05161402475cb89182d140629685010a4e14bc2958933119a15bc25584c7047224dc134826b037e03fc4758acf15aa309e2f985d0984b097414d4c238a7a2c22610c4bd183f150c2b64c1d8a0a090a60dc2b5183310642194c1787aa103a60ac54518270a142b84c11856611dc2194c0d87ba30342818501181f120458a855e981b0f745e58c0498171564604c137026a00bc0384c0788d6105c21983210bc316fc2f046d5887e10f401c86d4980b0f741d94c03895a107c2404c01806601d2512c06100be28925ffc5b90bf516b62a185ac97fb0d242754bfb95961582500c49d14012fe611884fc97ef126424d849d09b92fd625585608cff037c33f4bf3895615ba5f8c19303e12d2e02d805f04562d2a34ac05b00ba1a525f7c41908691a561ea8169026d195e18184808c770c0c1d9463780c201741e78bea8c6718cc32b8637019618ea32bc0c7018a1a52319c6330ca6032432b4b0b8a762c2a5f6c303090d166e02d8011000a01742cd813297d70d9c1e44b4b894a07d230cc05f00b618622bdc57b0a952806030805f1695186611281f48aef15dc313457b8af61862277c5dd0c4d0ffe10a84ee865b12dc27c41818302060c28f407780b20cb403b43fd87fa0ffc50041e3805e028c0f1807097d314c42b04be78292024a5f2c0ab17c7052c0494be186820b522d0c5a10c192f7e20c8ad297bb11cc5edc43915a32b442a54bd9883210da505cac7036d164e2c9809300ba09ba18dc31b0632282a5b6cb6d09052f5e2768b298af218521dacb2907692f5601a80d697a7116c0d24bd1880e0d522c9c05f0416024a215c071094a0d6210bc42b0a8e147a0e0c1fb042e164c0e04bcf829a02d40744bb786722eda5e6c277037e09a25e5c5d30c56)) (q (ReplayFast.packedGroup 6 0x1f8234bc4190d2e306a35bc2770b411a861458c2a8d370cf427c4699845207e234bcbb3090d193632684888d0f0b2c2284489883e12cc244467d8bba17c42434675844a07e2287c3c50a1e156a338cba5095e198e2f986290ac118463088b2a8c9b17742f8464789622fa231fcb8d0ae118f60c984428c73064c0fc46318ae615c42a182088c5f14f42b8462d8a5214bc43646178006024a033c09500cd011e233804685b714c416d46018566301a025c4a100951756020863c8b830ba44c54581895e3032021c0430b0116661e785988077054401d40b5816a30a22c4c4670bc9161e1088bd28afb127c5d1454d82a22d12247c48f0a9901ce08f842b00e101b60ec806d00e61274250858e89ab0c4c1888367090b0a941bd442b8012002c200c1cb01220c421f9c55906e304241e281598a3a09ba08fc07f0102072c00d831080e701b403981d881370d0c106809280e709c403983f300b2014c04d868909461354342409b87e6016402984a7094a135437d40738e121294343406d83b20fcc2ac805500b2015c242807307b201b41b883b70dce026c2db85bd15961754138811f0d0e04242c3857d069610040ac813703d201a40358a7714f20cec215458787b215641f381690e1e1b6409b853303da158c13b8b248137121402c83f30ab2014c04d4371890a0fcc2ac805900a617442de809b96e20c8c2be8345082605a408f406d80e6076425083d9090a156402a805904e2047c03685b71596172c1db86810212026c33d83670792122c5e3826d0cea09dc1418b0f0d21026e242809b0afa0e2433e409b8ab205a42098137014a302a036c4850c1612841f9805900a60c9403682b70cf501b602c805307e60c8c1a28325056212145b8857d0942156402a805708260df406d814b00da0d9c04d8a1509162842039c1d9090a0fcc039857d16e216ec2db86111596172c2c383710b8218042c482830ae209c431646018ab204241e283c70a3a2bec135826f04ee122c36c8b230e1d170625086cf07121b621b8c48507e62dc42c385bf0c0216dc2e5834b0ab2015402c83710b321624250870f17321b9a2c4c27100aa01643488b990d010dc62ac828306e215c428a851715f604841bc4587890a047a1ffc51704d10dc61418573053a12ac1ff411f84e609c433184a10c9901ce0ec848507e61564205840d068a0564056816302d20dc430b807304e6198a039c05900a60fcc1a283230b8216242ac8055094201cc2c380c1023e09c4326458780aa0164029837906fa2ebc05e8ad914290dc60ec837101aa161c25080730c5e032406586308c5f016402980571412122c50645878cc61d642c3460b8c161a1424f86868c2f1b3c25082710cf5182e25384a10df115f637884a104e21a0a242c3f3090a09c42be84a70c16016402b8b6f174a1c02305cb8307e515f602c805300ae1a445c08ba4890b0fcc138805900ae15f425382830c1618bc30b85f50c5a2fcc242462f87b2015402c85bf0ba62dc41db868307ce1a02316c5270a8614f4320868d08da152a305c05900ae15cc2b884ab0a4e150c29e84850c821a342f8846d0c22152a2bec3f300b2014c02b857d1702121a2fec169182d166608481168b2b145c57d458b844a2c922bec05500b2015c281841f083219042a182830ade15c425584850bea16fc2e98b71077215f437743f387e6129c2c543f387e61aea2bec3e70dc50fce1f9857c8b1f09c4344457d8afa162e13886788afb129436044d78472095a1f9c27107e6128433c43f384e211d433c86bf16de17c42f986110c5209cc32a822509ae1b0c59583a907e62c9435c44d784c60a7c14c86b702d209dc1f98b230d710fce14186c683b31a4c26b86710afa1a8c1f9858b0d3e0acc0ec458b80b2014c2be86a306920c8c2db85ed0b96015402b849f0d42121c2818acf0b161a620ecc05900a60d2419185bb0b7211d40ec843889af016402984a70942135a2c5c57d0d46016402b848518062e9425586410d5a307c2a183e716121a6c34b83930d5115f602c80530af90fce02c805307e61a8c2bec49d0946135e35086930d3e13565b785f50b7e0acc19243f38c5a014402c805300ae1354350857d07e6190426b8485174a2dbc24384ab0d5a1a7c20a8543183e129c22f845d0ade068408a833f02ae024c54780a31439135e1f986410afa1354350805500b217d42f785d30bf213b425584af0d5a307c1ec83b70d320f9c34d84d70d250fce2be84d50d42016425683f3180515f626a86a100a6015c23a869f094e19c4349857d03be06142c5846f0c81162e349805900a6015c210844105620c942db85ed090a2e9425584530d5915f602c805300ae16542cc85ed0b7e2e1226ac49f0d3e135423384730c822d2435444d58d26127c34f82b309a9135e1a58b7109e216fc30044d5894219c402982750ca21a4c2ac8059064a16fc30084f1068a0d2c582869a88a7150c5b34403850a247a1f9c5ef0bf213b21c2c423093e10fa104c33d041a124426c419f8686055c2b583f282fb05cc0cf4175856e2f620adc27304ea20ba0a0c3d306f104fe23a846f08f2258a09ecaf905d22862096c09f16b104663c48793056e1e2a08bc367078904560be82088137048405e4089816a182a03dc3d5149101de0ba81a4809b135404884d6809707240f94047882e) (ReplayFast.packedGroup 6 0x60c08e812b03021e7408c84a501b22d243cd40d9823212942aa8c470ab218fc06c87870a6a08dc20c84890bb215d41af878c830309cc04b412b823212940c1809709462c3208ec4a505fe047420c812b056e09cc3ca879d03ba10020bac23109f504ae25282730f11047625184a51619025e08c84a50306128c17f8097091a047415b812b16c6075c0ea869a82570adc0ba411d84ea1e8206cc54700c225f45e383c10856060410b801c812f0464252818309460bfc413881d10620c5c15b812b012e2d2441740978232129417f806d09461e14413881d083214d415b866f0ab218fc2708345095613cc19e8481062217d42f9800b054a16fc31480d9064a0c842af8561012e0474194827904f6086451d4345894a128c413881d056e0bfc11884fb068a0c8430385ba825712942518827083204ac414848103bb07742f843f387be157a0c1c55903060fca3d5c2750f59123613a87aa862f128c252855505fe209c40e881b056e08e44318547062e0cf42468311055a147a18bc2ab062d218e25284a3104e10640958829090217c42dc843308d2097c417428f821a0a3c59f83c490b7061c310c4170a561882412c52b10d11ebe11882988f2f0f0428f479390b609c445f46078b72122623b8c1a87130e9c3a0412b825620c21b8c3250bc210da08cc489023107762dc846b0865046e29588b2823304641b88389023607743ac87a283bb046c1c4827303b9046e08c83710712046c3d78797104a181a363c2710f35181e1c4811906e2046c3d7886d0f5e0aac13882ff0f261e6c3ce860707762f1c431826f04da1e1c312851b04ee14d42b084ab09661b1c3ca486d84e20dc41c6878c90c710642f7886309011ebe155806105fe1ed43d788810a46260c188809106620cf443687ad096610042f9862917d209dc58183bb0ab5220617f87af0f421eac15b841904622ea427e84ab068a12045ce832086e30f441b8411b8712046c415c273105521b62328461034e13ea08dc273023620964c1878b901e0c42200c41f0966120208dc11905560e2417f811b08020eec136826f04ee146c11c878b083209d40ad8831103614d444584ab09661b1c414440182360e24303815a82370e2408d83cd04ea0e7c412411b82320e2417f855b0a2209a43c5841904ee100415b8275106214a443683250642046c1a288811117158458a8480910312ac27c8295057a2622436c5290b6e2b2c2b0886389562ea23c5c275104d100613a881c83071004215807310c504661c4811910da060c287875984e21e2a0c1c3890802060c0df82ff10de222c3d1888707a210645b186070be21d64447486d84e60e2408c81dd84ea207a08cc3890802060c0df82ff1102143c50a850f03ba22a45b185f504e216fc3c4811910d907763d087850f560adc5b181758be217d42dc85bf02ea07741924a158f5e1e5e1388796915309c43c94881871210040c181bf05fe09cc44044d78a8e135a440c881105709d4415488184ea209c40e82b716c617d42df886d86420d145fc48638212035c09c480f86620cf427a4401802e006420041838856260c188817b030605dc15f84428f8300c403743898712143c11386b983e607d427e8191014a01ba34dc1750bc20c921c4c389044e193418882af0da91a5e1e6855a8c9b0cc434d463f86de043c1e243898456122434b850f0c9a18fc24483890d7206fc28782ff08322d8c13985f10f9a1f943acc5b918211936244822b0c9a1a5e5a48a148c030d1c300464d8c7e12241c4822b037e143c17f864d0d2e21b440a4697891209cc1c4464d96c609cc2f885f50b7216fc50c87d9074e1c7231fc4890712143c31f8273101118fe24483890a1e18fc13987dc8c7f12241c481bf0a1e0bfc31f8607077625f45a48273101e1f0440382370c9a0d7c3f5463f89120e24287827307462032244c2830c7e15c41dd8594871308ac0df82ff09120e24445889116c617cc3148697111e181c1e683bb110a25f43ac84ab09ed1d6643185350abe0f7c440469785fe06fc4458b630be216e420c8c1110dd0e2634b8759117e181c1e688a90712225a511c33106211a5e11581bf05fe2d8c2f885f50b7216fc34b8a19856e05d4192818500c607e234bc2ff037e2d8c2f9862910fe1a5c43e8607079a21d450c8b4910f1286625985310abe0f7c438469785fe11dc34b48b98a5222ce234854a89130bfc44388b9074622dc30383cd114a12245a488b0891322cc0df84b3091214c42f986290abe0f7c44a4a1589fa13dc1988b388673089c27e42178472085a155c2ab06720c42509c51d04d5143e1e881090a1d28260c981f28c7b0a9431e4a038a2e09ba1ffc3ff0ae127de0308ac906ee0de415280cd003927ce1f183b293df14bc3e5448580c2007406884849393089c27d49c787521dd61d7877492370f7c48d49c584ba09524dac0b301a124961d483971249267600c800b01ad090e2598942811708dc121400f801e022a4cdc22703f1262e297854a862f068c230408b81160c5a326c41f0a6219324c1c2af054a10f2308c6110c4d18c61418630930311cc276497d84fa30aa48fc33d09b521b61c687ec8eb30e3444b470f88421b1a384c0ff04ee177411a826a8deb17bc367c5f909d518e611286388d9314c4258855e8d8f14fc22e46c39482139c51e46b984e6))) (q (q (ReplayFast.packedGroup 6 0x128c2918c990326089c232843f0846323a3cdc54703461e6a04fc09f00e1328e0b48b949943111421f8425057d323e6358c8e993f020c1fa4b5b82d22d6a64ec36106e5326e2a384629933148c2518c9798d6285264ac01d020a246a466c8cd10a1324e15c836906f5324602e805f04dd32260308c8898eb055c1354107820e31d2101c203040e12525c1c07d1705323e1aa8c8309ed323613b8acc991700e421e4c89854a0072464c3a91191321e28c83c8985301f46144c858426137a0bdc3d106de041c0bd8c7995760f220bdc3d118f20f14188810702f51d8608183c486ab13f41aa84f68a3f0ea43b040b98172147a019c0330bcd320e03f808109bd0d5619b835499030cd41aa49b993720e1c4fd4c7f8e7a0f8c39d4c7d806e035a63dc5ab0c4d233e29488ce98f30f441e14c7780d204da63ac36f078931ce0c981f68c231844626463d894218f4638c523186518f60e484230942126424a833d0c7a0c3a59bc27f166d31be080826c98db1284635c3d50ab531a6034822903e9319e1cb8898979b2f345de4c6584ee2ef262ecc5d074a299244bc397112d1ce61d7873898c70e8c630c3af0ea1317e1cb83af0e5920f61d1839710791e163c283f698bb24141cc875a94cb0e2c3b54a63907e21141c7873285cb29944d782e514c5304620c8c1091c314a429788e098b711a423988ba98b304241e44b6580062d925c4c40b08260fac5c44593869e0d442c94c578832120262ac1bb0bfe06d2629c46b12e12d1650a8b45047a314a612c16904fa30925e6cbcd17f1314e0b483d502122e72343c4ad0d0d313e42e818711811b3e2ed86ce968b28541ea810916891e160808784919f14cc29a88ce876b14cc1f18363076a157a614c08107ed306e20c8c1a90d30a344348268984f309c5674a15942a30a439fcc4f1852285439f4c298aa628546144c5187561dfa50ac3a90aa623342a982711429313e138884390860e6c3974c4b821209aa623c47715a51e8e15887a292570e5c4954c2184ba1eba427cc21109d310611b85350bb92c562578ad1162a120a61ec85504e222da615c09d0381308613888a2897b12f461084f7040a13d2614c85104e222b260fc2711089306e60585ce981b13145808b75901e024a190cb7506412fee5fd85f6981708dc29d85dc8303060444f48a1963e2fba3d5c7ab11412d165a28096980f09c442b46638cc62fe620c848297e72ffc2784beb960e0d0c3174be986760fc25ebcb6117a7309c2404bd187ae04245f54bb386060c825a2c009002e2d125d1c34906412e7609a8137170b00bc06b49f393e60f225c1c08f06a92e06048820d16df0fc42b94b6d811e0d625b3c4af0f392d662e580ff15152d1606b80a0967f098c5ca4b23814200cc09c4b0d8a2e153a581c30318052be625884ec95a312bc29a855e90db0a0c4364abb86760c4255bc17711012a962108440823306fc08c4a9b89461192547c4a30889171e2de85c6814304d409c80a100e12a2e1b08ace94f312bc2754a778012006c15f4a75805a06da534cb6d0a95296e52d88ad073a223a52dc3a9110b0e8c44248c9874623223c2c0830f09290611d82689227244c1ce83a90eb60114482491392260e8c520491391fe0e5c4894a43859e1182520c38b125128f607182549477224c1cb88ac944f0cec4244a1985be299a50ac89b072a1d1a4fbc41f095a120a432c52f0a5a21924f9c33b07e90686231845d0342136a363c3030d8d26264c4873f8e7e0e6c44941ad853606b414e4989875a0e4c39d492387ae0df240fc81f075209c4466491b84d609b402f823a919b1ccc1ca8844918b017402f826c903f1d8440f48b386862ba23b0c3af072e1d8211dc23b047a0072436c26d04d6017c43645958b2a212a454c2830535222e3b383030e99220610181ca90db145c1418b0304da21a6106856e90c70fc4429c3430add213604883f0891f09a4247851e90970a0c2b84849854a0c42418c4af189920ae1818580903f09c4428481b8352153a407c1650539117e2a381a30842117a3d5c27110991e8e1ae83768f3b2f5c595479b88c6117c1a082ce8f2b0f5c3c4c4a317591e16046815716050b861a6847905c22caa363c36307c62f2c1d9469b86c627ca337c239051609a2157c2af0879193616582da8c7f0a9418a463184e2212a06cc63101b113ce1ee891a890b0f8c1ee8928855b1eac414420b95ca06f204bc26f04d6082c0e5400f89e6025c18a801b0016003c15683d713ed0ab6189831500360ab40058019001e12142ac880e8c0f0f8c49145bb8a3609a20adc15b0f65155613986c689e7025c1e785250ab6128c1e7836706ee2ebc15288cc89af09c43c44427884e063421f44898a4a1294624442b879e0d9c01c803506f5100625189828783098c11881b4868b12cc2008b1517d10c5e25184f4851f2b4460c421988022c540c141dd84e622a20ebc2730f2905d61388852812f025c1898331067a05d20eac2371189060e25985310abd060613888488257068c26b411f8c9a0c4a08cc23504dd025e08f8119094a060c04b812b094a1d62095c273023f04642528183012e047640f82750f45025e08c80970ab20a3c1418c47094a01842b983ff067a131408f809281b30a0c1ff4097823212940c18097142a12944154097812e09c404b8119094a) (ReplayFast.packedGroup 6 0x33b600e810f123533ae2538bac8c3f108c00c81c9047a2df430f826f067a043c1874ce780be018430f419b88ea066a672c0a70bfd316e62d88b108da22d2671c52308ee11c44584ce18bb610e266fc3270bc210e24e4c9c914292dd60498b7498c331844824cdd82d2103266dc1c9178d201658b84328237046c402419d83fa0672483c3a3120d335e3a381870ef1334e3f280c90f65332626284f699870e9c3b147518e761c7c065875084b7151c12d48a191422ef2656c4a117d710a424a4b07982a2f942014a9d950e297c1238a9c94d3107c256846d14d105160a581450b2918be1418beb0c5e32b45834cb984c62daa656ccb911512dee2568b7b18052d562928b5498eb131c2294c65850a2daa626c283053131260e2826e8c1300243044bf38326129c21f4be586862f925aecbf308712d5e0a88c748d0f11bc3434b478a4a312204fc3dd1899009e013809e967f00c42f34ac1806e0dda31dc3630c751e5e257848281771e5c137403b8942072413682690a3602ec01d849895370d0c4244a6b805e179a531c3d706f5294625a8b5c9467017c1068cbe8aaf155c09a4981963e1e0a45cc04d09b20d0c2b8433386660b52033c6ff0d1e061c35540218042019a424c21309b520f61e98b5682bb27e41d889f4807b00f40ae47ff8ffe28ca400c3d302aa0de41b580e28fff29441c38a4a85fb0bf41748a6a8ffb0b0400c80d08ff701f404783568fd30cc442447a9800e1ea215cc15501cd07fe01c801d0572158a0e0c171039e0702024c1ff00911ea600c82c0805300a406b45d589462ea2020c49f19a500fe01f8041049901262ea80488f2312940f9465f84e6207232ec21100ed158e01c819889df13bc2b1465b86760c3a13dc83d14c5066e1a482b3029313ac5ff84328237066c32f87a90236200c0a4827b100105261318231167e1ebc0de814908ab029c0b643c1856610ca13dc7fd04f6089466f427b84c60a6414f82770c8e18a41e087fb0a9e06f42898b470881046e0cd84550f521ff40cd8791100211b4258865d0cb61fec3f4825d159a336c08d87bf04f609e44c047e98ff61e4454d88008f231294251849d0f221fec3ff84691582183c45c47a983361fa43d4819a9583176c6708bee8f5320045a488030a521ea456087fb08e62cac138860f0c2a1e442f7857909421ffc3e78c47895e0a3c62b8b7b863213aa560c8010aba2d24401849f0ffe1f3c257835308f20d245608c8d195a32ac0b64a9b8a5211cc595860d1596336c3c8822509420a6463287fe8cbf061422a87fb0cbe1ff45a488030a522a6c4008bdd05661f3a54dc65f0ffa2d244018529093a1ffc20c8c468cbf197c40087e9894a337a32fc4170a6212c42c48b1f08ce176c13b8ad30bf2200c2768263198511562538cde878312c423384170bbe17a416dc57908660b6c16c84ea8337335c30a860d0bd215e4565865f1692098c3fe853115361fec20b8b7b0336200423384b10c8e339c276419b96921ff411883c109ee066c255845505961fa25bdccd70c1e2a6c3fd8b490ffa176c0c28589100208c466e4a9b84c6153c2898ce48cbf157432f8cc90ff62a6c66b8b7b19c533a6112804a99c718542bc84eb06921f3a5bdc4ab1752200467184af16f61ffa664ccc919bd339e13b8cc29993339c400865f1006335c3068acb0c2a15e430785db044a33ac6648ce89303183456586150af213ac6268b13130133262578cc899d70734294865d0cb6061421a8bef082a1ffc0e48b7d178e12ac3df84eb189a15844c0814304f22c4a674c04b0ffd339e11888030a52335c3068acb0c1e17bc27e84f70956158413b8cdf19aa02b40b6814504da06fc0e48bf90ffd197e401852919ae1834565860f0bde197c0018ce70ff611a423987fd100208c427e84f7095612d426085610ffe09dc5fc81bf19b1339e401855d19ce2a6e4008ce31535339e23687fd0842339621f8ce38326337a670c1870f512a6e1188a9b09fa13dc21f8445066e108c26f8c83042200340db4cd799ae337e3c88cdb84e21ea266cc26d053a051465f4cd7844a335c3fd8cdb030a337466c880299bb197c0018b4904c61ff414c829f04ee052458f880109fa13dc1098cbe963f191c58f858899b708940f98cdb036a200a66dccd70ff6336623b8b2a99af08940c981f3036a200c595843f084211c43fe41b59692098c12f8ac703692c4e04e83291625332620c85df0be6332421a4c8d895e323414e82150f393356115829c8deb1bd42404c89807232222e2c44f08962a9a120c5db0b8a10e412083728aef14d42bb8b0e99a7108c24a4cd1896e13da08bc3cf022d333e2148b7c9427042450945698a2e145408485691735333617f8492999712441884cc997f206140df81f2998f12dc2be4cc5894a08ac27b4cc3842a0a62660cb7d039216ea5bec4a116f9011e298804698b30f4462c410787a2041a5ddc3cf1775024e114821b0125034e01b8aff01a5134e2a184d30add12f625184bd0b5932fe0568b20997b070c13648698ade0834434826d0176044265dc4a3087d2e2e2618b8a99730a645f2c20717c932de1448287012532d60b5829c99670e8c1d4890e99630f745874caf978e09f40f0829c8d3301a434c4cad80fe020426d4cab811a023c26d4ca98946329e2918c6a994b017403083c8991f)) (q (ReplayFast.packedGroup 6 0x96625784b112dd076e4ba897b095a25e204ac1db012a0962347c4af0d9e3062345cbfb09d509361cb8c62841f037c1264173841e0692024c173009119fe1818c27090119de25885908ce70a0c321c64310950c7e24f831e89ff105427f8bf5092919ae0848c288ccf08bc14f464f82ae15ac32781370686194e08483f68c9f0f441ea819e89a3150c1f584d10ad9190e14d829917ca15ba12bc2570c86031c06587428c871d5c06288888c7312bc5fc4637896e100a31ac5430ae116d6198830e805f04dc0178134827300d4018813887d32ce46428268816702cc088413f827e0fa423b847112c10fa609f85b512d10b061f482c08b6b10c409f8c528b6711cc566459b894207240fb4591869613aa2a7c5db0aa2307421a42439296090c4a2453f894a06444cd44df896e15ba1b4c3690f3508861108cc889b712d46674339894a0ce225cc4bb0971125e15b843288ff006400580d087432174428834b1075011602283a1074e0eb447f446580c20cec5f143a1808a24a402283a1120903ee0a88be881eb03d451680fb135903d607a80ef1331118e115829888bb0c0c5e583b68293119c20b814886430c0c190863a88b712b423784ea87eb129c221413380e204ca1c0c4a103921262197c4a703261192109c21317cd0cae02684dd067a126218fc42308850c760018a32863712840fc4207815e081a188c56d0a26124a103c20716410c161e9837a8173116c56a40ab81562cea05bc0b701710826106833d09220824188831300360eec52481ca859b0e8c1d783a90ea50b0e03b81bc81fb03d407d80fd14550b061e88760857b0d8c0d042a18636291a130c261149a0c745074261863e0c64506414f84de053c13442578e461f7c06487ac84a70614025425196ae0fd2105c6d505790086105802104a1082e105859b0042194c5a582750ce5008613980210416016c02e82570266094a12bc20b0022001412b425384e22d2c3274021804211e412942578b360342129c20b04e6166c333420b8042082c128825304ae11c4382842117e609c434542578416094c01084770df9094e23c802084a3008423c86a4848b129c31c420b84162d2c50a420b848a01e400280131696066411888c50526082a0e0c09d0381091629184a3118a0a5457084fc83f70a4c46241d380b6017c5a141a186062f4c1d940218042021c00a82ce82fb128451241598a2e146c22e40e995da125a010c1590d560084139866a8043044c074805b00be23142cd8293052a05f45488a95143e07ec0e9802082fb0bac074415980be01745018b0881d3073c074817d02b21084673808700be0174462828304de145c11881a082b303a40be824500be0174462828302b1091602d805f048a129c63942458366017c02e826f161a094a0bec15d118a0a0c122805f00ba056613781590a2e05f2122c8c501d20914141825104a71aac138868e82b302140748ce7010e137c00981a502b21aca128cce7010e021438782510946136a0acc44d02b10946210853f08c6206c232424580b6017c5f840e980f2001457280e882bb01e40028ae481d30574074824504be2752122c25f0e0d073e11c8c9082bb03a40ae81cf048a0564226817d96121c1a0acc085010e017c02e815909be19dc0be4159810a004c0d2806113ae017402f815913b21124381867709350916122844d18461c1a122c0850026069400a800505ba0b044e941cf8a2e32420bec087010a018402f8bf682b3273c23f89d881d3017c02e8a0300be0174074867708b903a60e7825102b2091407488c502ba021c0428061000a017c0098aed109212840be425182b20914074815d000a004c5a5817d9692019c0cc86e1070e27320acc06100be01740be8159079505f60e7825700c2017c02e83cd02b20f22074c15d002a00140be80e9048a18dc16e82c3135d09160e7867e81d323140e7808701060184008805d01d20fd41fb8253079a321c64d417d918a018402f805d02fa26f44ee89ab13be0ec4122417d84c22314041801102fa03a4030825113cd05f64628245010600440be830301d2151c1288253193610a42a7870c848b020c00880e900c201742a3825104a6326c28c83cb0a9e1baa0bec15d05420cac462844701060044166832f060a16d42c882dd01d20914129817d13a50cbe02e82dd137e0ec44f842cd802a00141604261888e0574030805d134a26dc4d983b1065e0a8413083050b6a16cc1c082cc84c301844d9805b131a0054002831d058226ba12bc087193d06a62a381a8839f017c02e828304d906a60d184630a36095a0aec643035205742ac8a25039e1c320aec15d0c6a150c130856b118918d60ae8635194a19fe043808307ed18d602f805d02b1057602e89c100c20572130c05f13b601844fa89fd08ba11fc214870c839f01844fa86ff0d8a1b5c15989ea835314fc2a7853f00be276c02d867f035606a413089e103e2272c0e786348cff017402f84630cef146c13742618106004413080e91362017c4ed805b035606a44f081f11396073c33f86768c87005400286430582016c4c8806113ea27ac18e846b0d79275623586fe8daf005400286c5058a0c0c31b86ea82bb0f1c0ae86ea8d6727f422589d48c871c1c041801104be1acc32180e91362037c36b4c0b86c60c0c60585f1090133b667681c51481) (ReplayFast.packedGroup 6 0x46c19787548e5f02940fa43e5821e0f9208dc11b0e8a093425ec4a31079046e3a28021097a323c1d783a90e5e09d408d43e587a60d9c08b83c907ca11fa3a2c397075e1dd22a3c5571429117e362803316b50a9e1c6889885471e6415182a6861705a450a429f811a213205bca25016d085e0358ca08347024c65a413b806200d409d40b7842e02dc14f830b0a46068c1b4c4791091075e13881d6842f11e410b42a384e21e6210bc471053e085c05b830b04e620441388857094e064c4be81050889085e05b830b0a46068e2108369042e1e6a05bc479016e0a7c44683a708f20a7c3a280b788f20c2c05b842317e60a7c0d1827108e2215a0d1c30b0dfe108c2a381a3185e0a8c3cd40b7816e0e9c14f80b70736240a05bc0b7053e11c43bd40b7853e0c2c29185470842068c22f8c2f068208e405b484988e222ea3e0c25d044a2c72153c2750f61096e0ca818d003902de2a38cab109202dc12d424f849e0a9a14fc30b0042097411885d518420a7c163400f9576003a231c7c103e911160108445087e0aec4ef4213998a0ce41098462920308c4163442b8856330c480430b8616291e13e8c20853f084c14f4481890224f2520ca2d01a128ce3d48110945b2b041bc4a2b8ab2104a483c03914e91dd623b87628e730e8c39c475d920e0e341cd875c82f30d9c0bc4755875211dc3ba4403982a0d0c201442b87360e343aa430b8a9204ac09f430787ca0f0c2fe83070616288a0bcc525085605e2095c27d04ba04aa512c0210b75287e45888b584e6201a405c8b51015199e0b58666941f12840e48ccf18d2283a509cccf141f132426589b918de185a25ac4b517511b3e0b486950d9e1aca506c9a50b4126ae26484cb0c2d11fe23f8aba89bf12dc24e84df1682145c28989ab04d5282636b8a14940b012c35248b9917215ba501c5d90bda2fe2500c28307ae05a40b2815f140204842ca8afb04da145c04d856e94030de428a8862939f040404941ed82ca057c574809b021209b20f4c28303da07a461a812304d9135614a84d49393116424d48b38ae222cc2b743698a320da2321c08d0c850dee1bd880f84620a0c462829d101e27240af8569139e15ba4e4c283118a0a74407815f139e2dbc2b9833513910dee14188c502d20a74111837a90c70a0c431884a93fb0ef406c83c293bb23144d7c22f13b9123e2a68111047a123a1f3c16b0c2d0dee35983e706f5155e14188c502d20f5461a821f0d66104c1f3c3ed135d038e1f380e286f70f542ab400380060dea04dc003013519ce001867289ab000c26a40cb8006032a317c0030c5d084e00182128d9f000c36744658006119225cc003097127ae0018b1893cf000c64442078006081a4f2c00316e927860018cec93bf000c5c949dd80062cca4edc003160d12f600184bc83ff000c0ff49d980062902049c003012527560018cb693a7000c65f49cf80062e2a4e6c00317c9272e0018cd8937b000c64a49b980062cda2c9c0030b2526de0018c0c8477000c11d491b8006246a116c0030459188e00186229367000c59e49af80062cd2475c00316010076001801c8dab000c564456d88b22df22abc00317110efe00183d1096e12745008bb90a16143436a84df0ada124c65b83bf046605942ab882d026e29ac27c46438006023c3fd88ea8b232ffc2c845bb8a8a16ea24bc503092d16ee00182850c850816001849d096e13d41048a010622124c102851309bd0c7e0e485bb070101d603a8c0100620c7a4d6ca1318b111660018458898f131c66749ab81f6124a2c6c58d09f1082624e8cd081c7212c2858515050618d42b983ff0b2a0f3410483c2816f02dc0714687883e1a1a4d2c3d90d65266e250849493332c2428a81409323129c5aa498d882e119c219482d82ca31da413c4a117422e9a246c1dd091a209a05ec36701791e663cc8273105919ce14188c50ce50c6618c84ea8e8714b43a1497987a60df21bdcac906f5068620f84ad034125de2958a6892c30e0419e8b7c92ab012c2cd831f01462d7a3b4c3af072e1da245ac273116910be4dc8a04838f128421781c7092924160e48b4291ff0cf466548d1821e0dbc05f409b80be026a303c07d16d91206303895486330c6424048bf850609a244bcab10b8a2a1a434c97512f6119c4b6485590b22174233885489ab15bc5f2857083b709640ed447f88fe1352428c81b082e2c5a40dc46b082e0f023c8c34b09e11d8619e830e8dd7064c1138a8f058e1bac0fc40f381e6264a065c18b03220072063c0cb19a6031c062888e81971d6c39480cb0e8d1d5e2118bf28ea72b1c0d2821100811d0e297852911a11c8e467853b11c50c861ed83470641084e056821287e714cc1f9417b802e05ea368c08d0da115ae2b58a9a8e1f0974632470d84561e42382c4a513351c0e1e78b908dff127c5a646fd893a2942375c0a516bd0a36146886882f7001c0bd46d1850e2e021fdc24d18b90b0e16181ba81f70efc07d42f9841a12445b942f385e60ba41fd42f385f20bcc36842f9956a0be44f546e193ca2a8a36bc4a516a90ef628e851510960ef457d464384ba190a36ac3ef16a11b3e1ea8bc3173d1b161ea8b0488a30b6422846bd83462712359c3d519b9084e19b82128d4b154c44b88be88a3105c23584508967129c1128a0884b309644b884b312ed)))) (q (q (q (ReplayFast.packedGroup 6 0x1a6402d806b0f0a26e44b0851b08b204145d342c18d2a0f5418382c08483176c120476d8a4a1db2392c72507361fb21d9c50307651e160e4831f04da330419e89ce8eeb176c60886a4863312bc18c476d89422efa39ac879056e2222120c2b704811cae39a83a7108119d6475879a88f323ac3ba445b8dae11e204dcaf701350eae1d5841287eb2ff45d183e78956333219ac397075e1db2099c5190266298a057c6c5015e1aca16fc3a91255053612e827d16d502fe0b483d5181102be05782de802f0cd41128016816b08e413e8bc7022a02d200bc335070a02fc13e8bc712fa220408a801704ba27140a68a3c873f289c5dd4335817e09f45934131875e116a096c16307cd02fe09680bf132222d205fc0bf026223220e2c1bf12ed04c6096852307aa2ed409683850e560cd40b488ca825f20cc646883881bb09c441a40bf825a22d42538b55025e2124297812d0f0a22d446888cd0a9618342d484a70a9212cc33a805f038a01ac1cf83f50a32146c21289df137a041413b8131017e0374125823714b50e7e253867500c612cc0df832f109214bc2a5860f0b5e0ac46598977073e0c941938303069624fa1cfc8f3073e239a097c12d116a129c291812f025a1e146478926825f156c1128675025e30d2468c12d0c7a22d2466c8cd116b1e1450a4823820a2c8a3c2c823025a155c19ac12d116a1acc36283350f0a04b41ea88b511a1240e1388c5e91a304245a282a51775208e2538822919b1e1c09648cb919621b41418c35020a087c63e8aa50882144c45c48cb82d20f5409a8283186a04044ee83eb104a17f245ac49f1047329c09647a7893e329a395cca902591c6e41182750f4d077613981dc808312dc02044df8506137a1b4c16b097104b60a384a70cea12cc19782250259047615683a706d20472156c71b04e60ab238dc72b04ea1c6a26bc4d70f41197e13a865e9133127c5d648698506127c21188a900460a7242bc3ed0c2d2136291869690930e1408d439387262332421cce7099d20a63b883030e9d209619b83350ae503ee07d80d88f17280c5f740a182720282267c4cf099a185a0f5c03103d50cb624e832c89a70a1c26943ad87a6324a032c84500ca23b21c9c843075a0e4c39646dd8dfe046a2dac5b509e90c2618484cd092504c60988cea8cb7159432d8492816b02d41354603834e13da150c2d30541053e04681cb029d07060e084ec85830b0430b45ff92761e0c06f88e2828f0ebc0a3433397c20ccc27a41af8bfe06bc1a884fc8b8f04241e8836d061a0f2226ec07f010213722e0c7810efa26043bc448b891621a21e5c3c5079615643c54147962209d40a3448b8b8e11b4239896486af2cb44a542fb93e60f12172c2b70eb50b7e19a83568543170417d860284ab0b9412a86dd01d60a8212ac0ed04aa0b7a150cc3b1341098613082a114890b7e51a82df146d095607b80f1145e0b7c51840b5816a09521fec48b04dd084e1098c3e85df2bbc5f0857c85cb0b9417783fc8f471dac3b883e30f050ff61fe89b082df147c0b7479b93720a62225c79b08961134554479b9506112454446e186ae0cdc4f5808713910cae195849485532b8415442139696084a345c07f011a05b20f0c1e1156d0bbe1778a188c07170455543ab866a103216cc4af0d15067637082d9154227a20b7c16f07560e443b5416f8eee0e64494409582de02540ce42b98c060ae42b842f785ee103a16cca9f05b2278a3cccaa915121134558479594c229742738a56892f0ebc1cb8762854b0d9c25682a50791090624b824083ef017c02d81f68f0f129c6384479894611e4650474d895e2ff22bac41908661e8c2ba471f879e1e22256c36718f2045a22dc3970e99051e1cb871e8267033c06689de81cf039c5e78af100fa051c099445184e61a92085c4ad08a2116a008c01102151c8e296872283fb0f445d5417b803205ea04ac1fd0129026646289ca807b026401e428d811a0a32343c8c513c114de29b86868ecf0ebc1cb87668eb3129441e4037806e0b123aac283117119ae33585fc8e3312bc1f946eb80c60c9a2e3c96b08d225ca0f5c1eb179114fe1418634825b04b450544f391560e7c446448189e6120223cc06b0a7d08b611681e1029d042e00c800713b2246c0e1810b0c2d118e297882483af14ac0eb4437847a23421bdc503086d0da61398758855b09c438c41dd84e21e1a0ebc52d0a5e232a0bac5c70649046e0eb811b08ee11c40ba836911621e5423b847111621dec23882ac82eb11c423c811b02ea0e5c499417583ae077436b817483bb077408d875483bb075c29281dd09462efc50a41dd88ee077210bc4a7042d07ce23181f283af046c23c847103ae0e8c48a41d783ae046c1bd86eb094a046c010822709ee13f41a8834f164a275464246eb8eaa129423884770dd622c23aac4a50dd611c423b88b486f7075c1bd8754842f085c0fc437b8236089c2528cc506f6320c1aa475582361d540eb877b894a1baa0ebc47108ee046c0eb88b119c60da42518c970f5a11c413a882883af11c423c811b180e05d62388477023628540eb83d50f1205d20ebc4710236075a3bac9b905391d562388477143d1cbe397835487cb0f945208bae8237046c23c87688a031404470448f82a2123a3a2c32f1429046e126852502361d141e98a488e8b) (ReplayFast.packedGroup 6 0x89418381c9120a2de418f8191031609b411e89e7024e000a01fc173018602bc01f83a91656183c000810304820e8c472424196561834565860f0bb609043658171121e128418381c9030a31a42c4843509fe243413b8ccf18de26aa0b8cb2b0c2a15e430785ef0a52311a081c8f504822442067c18504ee13fc21a403f96561834565860f0b9a176c2948173044a073406180af000213cc44281710d4a0c1c0e484a103a606146348bdd0b1210d439a84150a0613fc667803f04ee26ac067810304d905ce05783a90e7d033e39e83a7110502be00080af044a033c17086c500022c9413f81730502160a0b9c3d5021220b415640cf800202bc1128b2504ee0b841ec85a10eb902265978089026902be0618431019e12a40008b550186000435980af07b2000459286b7054d033e00080c3015e000434a8b2505020b045aa81730102033c1fb82e18d660002067cbaf0212171c5e880cf04760ff20b9c001164a0b0413f82810d2a030c4dc80bf020a099c362833713d61b8424d8009019e14642148173120e0c12160c2770002283415342bd82a2190a156c36705810a9e153842a83bb2bdc64040c38002030c40780010462030c0ebc1691869030e0618001141200041188b250d2a0a0413f86b316ca1b12061c0c3059904760e48c6881871d740008231164a09dc506409f84ee2c7a04ec23d019500fe04f83e7180900960b18368800311dc000811d03ae013c0c282bd0c42077413984d70fae1f3c1c48273199e131c25582e10fb5000623b811d03ae0e2415e811d03ae0ab41b9852f046e013c0c2857b007e10a4569854b04e6106c20e860f0c2a195426b87d70a9e33842bc876d16fa131c01287cd09561f6c06185b30c221e742758001028609e4194809d0b090af615e811d03ae0e261b9852f009e0614569827308321f521b9c2730f6d0af608582ad823a075c02781850c42077613987d2823b075c0ee811b08e611a408e41dd83ae077443a88610a5e1e8402781850a96183c30685db0b9a09d45658bef103a1a9425082ad08522b4c28184db03920e042638ccf10f60bfc43f84ab180a13fc3ce887304ee0854186890500621a1a156c1d7009e0614430852f0a96183c2ed85e510f107760eb81dd088e0ab408d847302390ab60eb88610a5e013c0c28ad308321a94156872d10dd0ab63d0876d0cbd07760eb804f030a188443c41d788ee075c13981dc854718242b141dd809e061443282a283af11dc027818503ae0ab415e83730712013c0c287cb0f7e18843e181dd0a860a0c26385ad0ade1f143e384ab0b222fba1b9c04f030a0dcc1c4c52f05470a8c2a54373830a1eec296837317be1f121b9c76d03b90af6027818506e60af4297854b15a6183c20c82410fc10dce0278185057a14bc31083730a96183c1208c750fbd0dce3f382b717b50af63dc838d0f75075e15687b5057a11cc0eb87b0857b0ab43da879f0a5e013c0c282bd17be1a9215ec04f030a188463a87ac855b11dc027818516560a8e30785db056610e211fc3e3057908ce15b837283af088c08d419b883212bc0cd404f809e147a08ec87b10f2042e24e84b4809f013c0a68146809f042c00b804f095a046a085c477009f005c027810b04e61c841cd87ea82171d041cd8894809f013c08581d7044a130408e804f03ae1db413983d30e86152c307860d0bb608fa0ebc27104e60ab41cd878c809f013c085811d03ae0a8c112876d09822194352828f0832152c3068acb0c2a15e430785ef07120e6c119874918fe20c21c4c89d063221c2151c2ad0736208413a87a483af2194151887b0a961db43ba860e823b042c00b81d708c604741c482730fba1c841c787ea823b04740e682250a021304139862d0a5227ba316c2730a96183c30a85ef0af21c743f087cd188e1f9a280c6a502e2130626884d3050604b20b8c4190c5a10ac2a58ad3095e2d9c30786150bde15e43cb84eb02e230aa256cce90919118e674811c88571d241d3889083af013c0eb82730fc60e9c39342a784e21caa0ebc2a71119042e25680170a0210ac3b6823303ae152c30785ef021609cc2318809100e1f4458187f088c709cc0eb854b0c1e176c30683d3047f1c9411f8bee8217140421581d70a96183c2f78017095a1db411986a5021622c443b8b03113d042e215850103ae152c30a85790bd2183c2ed810a8857140425682250e36118c139842b098214ac29787c28857005c21544c18a96183c260871d874e090438e44c18a9618542bc860f0bde1f843e687df16f60a3a231c01708c61a941c4854b0c2a15e430785ef051e1cd45bd84c10e5b0e9c39b471b99d212b21c4c389110d140602780170a02152c307871b1015042e0eb84ad0eda1a94147810b182221e211fc23f0ae91c6e2ed871b04e6204440d87d68e3722ec40d887a898317bc4378b7b1409013e118804f028e2d2c19c8cc506a20d3c260870d8c2e0a04096c8c5025a0a72027c231095a1c343828ac7009e06da256c017075e0e5c39d872d0ec6216c3b2437786f228b43fe8376854b0f3c152447f879e12b2184c42d061107b61a181ec83470cec23f407980f2068a261c4c3136d0f9638d827104e61e3a119c367079e0f92111c205041212dc24e8223046613d44f582890ade2d0428b89b315f51e6e0e4803b07fd0c1e250804b0b36)) (q (ReplayFast.packedGroup 6 0x2d24010829905b232ec25182ad04f6092401282ed13322bfc53b8411081a308c584834f07aa145c04b83e9045a13da176c27b04920ba620683d507a60352173c931123a0c0c4744211937626a4108825f03490b8e635825685b30d6c14c42ad8532128c1ad843c853709cc43e4299897a0fea147c8290efd06be645843e805b09ec12484a3035e10fc5478425005a2b6c14d82be84f7128c2918adf120109a621782fd05d20e0c55e42498946148c57084a304922eb2012c231094613dc67384fd06a212e4012825985020a72124c40506e5091e22588968437156c288826881fb03f446c41c1895e07020fac24903e9080e4d58cce82af055c329417f958e08440d2817f04d1065e3ab86a4831f108c1c0818f032e187c186801c8387070c13f826c83e7046c147401b8026017c00280610332128424c400b8036002c0cc415598b60ab2035c06b03e904761e8811c80ef01dc1088602815314ac1c7400d801a17143cc400d801a02a45a7815483e309c413d415582aa2a02054ca8305ce2a1a006c00d150a02a4540415585e22a1a091c3430c2d0206445875e801b020400640a985da2a1a040c0a9150a02040918a8705da186c540412381522a1454182e3150d02a605489d102aa2d3c091415593a22a0c1758a8682472a0417a8a86823b04244134103840607ca06cc8bd01b20e8a076c28304560ce4662833713723214052890481b303b414183cb01b212943838339198a0cdc4dc811d190903b61e580d9198a03b41e580d90456040c4b781c9024312ec04c410381da03641e58cd5045622f4383847d07460cdc592815f09860c741f4826d0a220e9a076c0d906720f2a06cc8bd01da0e8a008c0110c2e044465e403b89420724660831f0076036419e84dd15c607ca076c25912e20f2c05a810300fe02440e1821b04da2c9408488f906b2255c4a6834b02aa0484091877d179e2d0c0f8896f06260a641818a6d0362293407689fe82ab09641e5810304360a72081c25912e20f2c081808f020209ac1cd826d0a2e255c30381c9069a13642b783cb04b2040413681c9016a2b1c1cd895704d6147446d897503b62a34559824714e205545cd8abf07ba2532081c2590796040c16c896f09422de40e4851b06550b6608182d9065225d412c897112ae16044a68c4b0212147417d432984b2162c1e5410385b2096405a88db117a08dc1e5870713ca0204081896f1172145c2938569117e253449a81bf06c619f420c896313220ca216cc25907960bfc18f89ad12de253418188f884b325c41e580b511b609dc13f828312ea14d412c896305b225bc5de86250bde0f840df8797082a2fca1f0c4b307950b6625381c906090966141827f07961c1c12c84a103920cac28d826f020a0e8c45e425992e20a0c4ba80b511b614d413b88bd046e25bc12c8419177a18942f7860518ae0d7447c82ff117a09cc181881318b225320e0cbbd0c5215e433188a103820b621e5c85904e222f21d3ca1519aa049452443a384e6204a1cdcb2502d20f5401781370146162c038438f8a7214c4471438984e620321b9c2310816156427e430f9156119c45242ad855a22da05cc587003602e202dc62300b6193a163c2070686103a157c8f911f61b2447e42a182362b320adc55502b509261338136844305a40d6420b86c60f8c5a942058c7a2552100c535049231ec58741fd8c7a1e6a0e5c4a3050608c42ea82c7084e088410481cb0131059e0c9801682c3098c109411582362d9a01cc061094604544c18039062a0c3c040808f040100e6251803907762eb201cc4a302c210fc01c81618946260c28c842315760f2a01cc4a31306311401c891a822b128c08a84230dfe0cc449b871f0415045651187e9055d03ce0798481125d00c61c48204805728541ea878906e6002c01c802b006a00c409d81fd02ce05841c7811516e602441068a4305410e3e02f849d17720e2425c8b7e8713127424885b486e705dc0cc4173850605cc3cd4357974e146c1c0418788322b3c33f85cf0ba216e42de843309c62eca0a7c47505662ff45ff843881fb061c43540f98236152a079c48106ad03be07e80f301de03e44d340f381fa03cc4ca4097829e044404b416f8d8628e205ac25f07f6097405e816f07a633ac05a42fb87a20bea1b4ccd70e650a6e1e9840e817b09f412e829b02de058c12e8b9f04be0fec1e9897d017a0dda0b7c25f02dd0d060df89f6865324d41c58916816b148c2ad849f01690c16211832a8403127425c84f4820b10b40828459019601ac2cd404788ce17942588b1f008e17642ed8201159617e436484eb09da0f8458942e184e61ca216fc40307e23052160c36316a50ab6460846711790a9e1a48b5c854b23f415b89188483017c02d81f483ab0414137403f88ee00fa0e9c2cf15ae0cfc2fe418b867e0d042b941738f0a24120b8cc69137100fe01f8171000208940b98b55094230d40678a0082e700042ab82cc82e305c4000803f0aae152440f4171800200fc2ab89888207133c66040af844a075a01fc0af05be0ea401f40cf82120d9c061c2a5182500fe000803f07ae2cac30785db0c1a14a40b980c3015e040c4c480cf0aea05c40ea40cf96561834565860f0bb60004067892482070f5c56588d5115608dc067857512b1033e11281d309420c1c0e480cf07ae) (ReplayFast.packedGroup 6 0xeec50841df83b212442ea41d980b6326403a80170846128c37e84930c82197437f82d101a1003e02d84a3004a003c0ec801715fa07845b9829d012208342c641d980b6046c02c80571525003e200800e833b1a8c2c784a70a46016402982730cca31ac3608b770de502e6291805500b225f452386a304e21a2425382730cca31ac08481010de61ba416f80b9076d04a6307805b016a00fc0ec81df049a04a40fe85cd0b5e0164029821b0dce038c0ce421b80aa01641dc83630db104a60e6860b00a21be4141817303921e6c13681290435093630781d903be016c01f860d159616bc02c8053049a1ac437c87010a5e072413e824f04ee084c3778b690d75093e2b08647049d09f633082730d3d093e2558cad0c8106760ce86f082070724081424d80b6059c0ec41df80b600fc2f7805900ae2e9424389f7171e140c32084ab08a61c0435684a70a46173402a805907721bb41398c330cd9076602d803f0c1e17bc02c805703b22e944fb8b8f0c8212ac0ef84530e01077e02d8017030a17bc5c784ab00ae27dc3208059174a077c229869083bf17bc5c785af0b2e0164029805703be139c13883230d25076602d803f03b21a143058523049a1a0433c805900aa183c2e68b610cf616bc5b88bbf0d050936291860f0b5e19e45b886970d050766138805b007e1a7c0ec852304ea325c328423b81d6016a0cecb690d7d03a65db824681731c4c1ef86da810b2d84366405b8aa6016c042866880b7067402880b901d2016c3858c6d0a1a07d64b08171894207240b8405b81d202e413b819d07aa05a402c805705060a0413e827f0e2a1ad429a86710e222924252822b0a2207d42c98069182e016c27c40b98d52067459282250171084e636851116f106762a98649033a154c1ca86de833b154c37b415d80da2d1a068c05900a6187450d40a382120f44028805500b2014c02b855b0a1e14444c2898712fe0cec06888ff0146029427c40e98d5202e6138868c810b09cc354402187b216543d140098012084c50a40098f5e0a0413f8b95004a328c33380090b260d3c204851d0cea0ddc0104009846213ec33387af050209fc5238c55017202140ae8ae50cea002425f81a4810b08c41098025037a0a8c0ce405f80be0184042808701d107ce14d87d8803b007411d8c48835312543b0849882970a1412e81a8804303540108633147d048e0a581228263233c391893a81b7153451689b506f103464dc826a815f09dc1274035815e07cc01a8767015e046c19a82b902622cac594874c806b02bc12681f3092e20f41e9801719d610ec06d897906d600d42a380d083e715244e38989002e09c40c98392815f1d9c12681f30592147c29283d30ab600fc057804f03ce19ba057c51f059202bc0f942c992060a2e1d7808081371514350828b0cde30540a8809b0add07ce16481f30a520cd2164c2b302610ae63b48025092d0ab652a844f14cd040e211899b060a1374081407f85061d5461a856f00fe01f40b642a788ea0acc153424f88ea093c32342998d8a05a4019813684f726442538bd518fa110a0c7cce7031d045623e811484d3319c46041ed8a26196a03ec16903d901e603e807884bf02dc59542058ef6064c22d40d386ea034a0e2c41f0cad065e0cb8a3a8337291c01f4197832e22ac0b08a14832f065c4538b4904bd065e0cb88a5033622b4102803e833728540e286290d3a098c65c82770c8e18bc4574197942a066c0cb41c5942a07144568205007e059c452425f915a081401f8745114908160cd86a519b628520fec28303f907160cd86a5142a07143ab88a4838b21d450a819b0d4a128413485790b7a177c1e082b3082a0fd20cdc19b038a097c45641c5840a285419788a703362854259825f037e25dc456419b942a066c452827b115a0cbc25981c5114d09ee50a819b114a06d611284b3032606d20cdc86709c200fc456889304d221d40cd88af0a7a020415c80df06920d4c537419b833621d2134c43109c20c3c5a488a684af2f2c31d424f882e12c431286270c52176c2eb82da840b22942a480eb1159063e0c78204849308ac3978338845b26fc16e89c080cb01943f741b78692206c15985e1064d05e60bc81b681fb03f441b421184e21cca0d7c1af0e6503de07b8728835f09c404040f784e6020604085530e8d03ae05a803e81cb0d1c19385e11035025e031890481030e5c39d40778f4e2622021c7a702d23234352402589462134012402d821e11fa012c27b04920a645a4802507a61032012c4a305320b6465d82ad00ee020429180250c7e06bc07280f7012e1524016827b049210c427082e901d60b2c23d85eb0b620bac4cf89a30086264a075c2eb133e265c22682e681030a6425182d919762d24040807784be01da040c299055a00b4012863f049e2d2407b809705d603ac0408765089a275a075c299055a128c16c81af049200b429180e5169203dc04b82eb14ee08b42268449042203ac4e1424f812e0b2c116c29909462d2429182e281cb2bfc0728c390a82093a07bc2ad053200b45a482ed13322bfc04b82c9004a18fc13d8249081a2c241ea854101ca03bc07b8a4f0ffe020207bc25705961d4204bc4a3004a0ab431f8299005a09ec124809716920ccc1768ab914f627ec525899901ee2bfc0408b090a82039413440978532))) (q (q (ReplayFast.packedGroup 6 0x214c2b8406d8ade15cc5b7830903d9016e19f8310802b00540b483d500520054019c28302d20f5434a8b2501460fac019404f8a8a097433940158136005403c805b05061e6c05c851715f622fc285804f03c2079c14e806d0222001c00c87a905a60aa404c40b9851a1d5204ccae705e5016e03c833904563314252805b0506026461a806d063901e603c803f091901e62dd8013000a0664027401580f202e426880c3002a0b3c0a540c38b7601e601f848d0172134426982830a7e231403c885681730a0c05c803f013612342a1856f0c6a0d0c112806d07e102e604d8c15050a1af457a814a816f128430c8b8d099e27542b740a393ba0a7204dc283118a16ec01f80e30136271a03fc06d01c60f3c24489fd0aca01fa04dc09b01c60b3204dc017079e148c3098bba812f0ea41ce890a81232d2c19c8b83008d02160a6803e8083062c16b403985d60b744f8403189462d1c01c8025010a00ac01880250baa240411885671706274c14e403989462d1c14180250ae20774480403180ba21b2015c02b198e1004020871f006100ae0208039070a00ac06a4039998e100425b8cc70846339c1c283170122082412d8331086e23ac0a980388123311456c8316810b02340488287098a2dba021c02518ce010c1f240478672274c662400f801e011a040c00f162501d65f580d880e71574611805080db051461a405b898a087427b40598506088202bc517117e1b442a1828309b215cc5ab8b6e80a70a0c02b84c7007501463b98399124100f601e8a9909d22ab201ec4e309ca2a5a01bc53d0ad2056a019c573040e103a014c2810202096409a813703c609b2008c8c50021008640b8815095e206200fc08100a6008400f836704e61ca42cc839f18b1007e029877f0e9e00a43c0801f0eee1dc44158783051e0084040827104e61ccc39483d719d6026c3b587790e960d8c60d8ac48053008400f808104e62824394402194ca1d6a00fc0f7003e00843c381ae8043007c01287810e9e0164029877f0ee200843ad802900662a9406c403386c226940d040298ee200843ad8053051e007c012878102d20f543a7877f05622bfc5d18b9d16b216da010c053051e007c012878102d20f543a7877f00420ac45d185b70b9617b40148c0301fe036409a8421019a09ec14c4021803e016432581330881007e3a78779056600840848021003e0d9c02980c28043014c0b483d50e9e1dc41478033026e018c19285b70b961dac0108ac28067014c147877100661de43a780590efe03fc09380290b9e17442dc85bd0be62f6460c8bb318ae0da427187050f0100a602987710e9e1dfc0288ace803f00cc060877902d20f543a780530efe1d6c15b801f00c604dc07f80290ee232742e18a8a805305a41ea801f00c6042409b401f8066267401b87790e9e1d6c15b80c102d2044c1fc805300b605ec5c2802901ae285c4c7801f0079016e3a780530ee20a3c0ba8c9c80671de402d83d502d204d407f8b5b00c61d3c029877f186e1dc4147806d0eb62d5436b81e900661e02036c2b717622a2a02dc16916b6018c029877f0ef210643a78369186e0a3c1b8845f12460b9202cc08105c201642ec85cb0e9e016c06081af00a61dfc1ea816916b604d461b81ef01fe1dc45aa8a8b0eb5016e0d78185010201642f185a704e61ca40b48caf01161d2a02cc0590ef2014c3bf818517b20acc3a74059835e148c253808118d60b82029c08105c2014c3bc80810c7a0842029c0530f060204325827104e61ccc3948057850605cc0e483ff198201a41368151099d014e040805309420842029c00f0aba10c402987810102192c322827104e61ccc39481c9060e31a40c2805501b2170413b8213008e1dda02ac1c91425014e040821100ae10a406c822b0e9e01543bc80530eee0acc04b80e480af1d3c02a877900a61ddc08580d90c020bfc1c04055884602045f9821080a700943bc874f00a61dc408580d904461e0c2988417010202d43a5823708d60acc402849d168e1d6c1af876a80a702d41118783004a02043a58535046e042c06c874f0ef22144028c3630ed500ce3b5877f0f061d3c3b8828f0f46095a007c05b001e00cc028811b0476014c4c586b080a3016c07580510066003c02d80550e0201b4595405580b600cc028849d09be20f4366838d0da5014e02d800f04be014401980550e01014603a805b001e00cc37d803f04be1c4c02885ba806701d401986a300b6059c2c7403380e6016c48085d502ce0214029811b016e1b740858ad915ba00cc320865d01a1014e480805b02ce02142ea805900a6015c59f8a1d05f228a2042c01700b501d602d800f170e016c296852f0d5e016c295812b0c8101ce02d80b5007e01cc1cb86d280e702d4007805b0a4601cc07186970e86127c07c407382ba0b3402d406d88e2127425a864080ab18dc01a400f8252003c03a80850476014402a805900a6015c34f82730cc20f44084806d0ab625fc28780a30a22261c4c2833b0b8e312c03989b903ca1a62042c60f0b9a016c02a80590172291c01f80850dc502e630785cd0bde016c05c819b00aa015c37186f90d762b3c2818bec817312745aa80b500b600fc13e407580b603ac37d400f8c1e17342d7805b017206740b3800f0846326429184a30ab60154029805700ea076420081df0352) (ReplayFast.packedGroup 6 0x202bc1170001014646f88dd1056231a018c22502d230d4018816907aa0894592805b105a055c028805680b708945928695137100c61ea81690755005e018801680a304241e881070b322e72018cc3d003e00c44a98395125900c602d88d907aa01444b388b7046e00c4032896912da14d42c58277177a189c2d5824b0ef2037c496405b8f8230f201cc05b00720ec41164039807227e202dc9ed05ba27d202cc5ef0bb6106418c8c18806f00dc5cb4051806e31b2027c03708ad010e01b80ba807f00dc6354031806e2922012c53b041d005e1c488b6802b226c06287ee8007000c00b803f0a921ce40c981f08007000c00b803f0326051a001c03f002a127c00b80250062109c15d8ce7000500c601f86ff0029000e0ff80cd000500960b3803e802b00fc0b3828b002e046c00a8185004a14bc2a5860f0aa2022c060803114290096012811b002a09c4185812e80630f5c0b4813b16b6028403885e70cd50096012854904d203742a4802504d2005c0c2811b007e0054470854b0c1e15441eb808b142a09c406081690e620eb45ad813b16aa074c07385e7004e10ec12a4017802e00fa012c03f004a0b3401f8167007e00c46478146807f00fc24b40018aa6000201ac4af0d49000e0c683d71926000c411825a8003010c02780010dca073c01f4001809e0164042804f002a014402d811b16561834565803500b2089402180011286090c4a28183159a09dc59280f280b700dc01a8059044a010c027801500a2000407580b518da0c1c469889f128624f40c288ef00ce2cac30786150aa215e4045805b0cee251a02dc89f00b60002033c0eb12860724250846d128e13dc19c80ed02410166021804f01d6060201ac04f00b200d202dc6d70ede032448440598002283c027812b007e0604021c04f0002016403b804280b3010c027800102ce09c43d383a9108d010e027800102ce00540218c8f0f55010e0278167009e046c00a8051000228541858043191a18c2027c059009e252402d88f112a20d2423a82b3030a213c000806700a21a3c183894e80cf213c032c2250009016e000884f030a00dc11384a503f201a403d835480b323c402789490566213c02c895108ea0d24153814f19be08540318905129e12bc002805080b300dc427800100f61b5c04b894080af05a435986c50052160a027c037109e129c47880010c7a08144a7895118d625041a58193048a004403185f50b7e0c9c1588c30808b12ac258807480830adc1bd82328003000413983e50082227c0da81671145010600082730082154c451404188620102000c3e500021fe40da87f1008a2d243f9404580e601440b08cb9015e1fda000c0b507ca00043f880450eae1fd2022c3e5016a00043f882050fee005402887bd0a5e19640e6847d022a12bc08d86110542152c0a182790c2a15e40408a788083010407587f0808309cc075889e806f148429283fa805718f40814013895e17c43138bcc80230cbc259834101b100360b8842912c100160028c34800f144c28b800680170014454400796f2159c5be40058506231400580e302d205ac002884b0ade0a340914005801605a4611801501c60014141816b028a145428b8afb01660444003801900de0c5400680c7002600441228825058a09840f9400d81c602cc0a0400b8016003401b8283109601f42b7400d800a002c1418145166205b45798455015a00342d6802b0ade218c03f80b5039605fc0bc402b850616b428a851715f624041bb82d5079e28cc179400d95e60014005800d077a0f3c4fe81a301b60f22006c28300ae22ca005cc23002a011400f400598ea0054002826303f60a4c00f800b001a05a40af84cf009e01040158053183d00ae002826304ba005400f800d02d200ac1ca88d6806f15a4500402b800a00540068293001607ec0af84cf0ade15cc01583d107de02dc01b402b800a098c00a801f01be097406c800d02d20a4c00581fb02be133c2b78573009e0104289859d15d201b414f8aeb031612840158ac700b209c41d04059855a29c2020c0150082226a027c49d077e01b2020c395032d0036005800504c60a4c0fd800d02c6133c2b9840507d602dc009c01502b50036005814502d9002e0028297015a0cb40b28263002a07ec029815a800b00141c28ce5185a005400f8005016a127c21387530dfe148c06c81bb045e156c2ce800b1086057c06980f4801703a42be4005802a30b406c80050e1e0894250824116d60a1c14482c3014e275426781c7034a00345db805a800b31340278c2d002a0a540028a7f00ce276c26a80fd0a2e002c56388be801706e40708a9c800b013c00581a703d628840208013000a0662020c295043e08bc00a8c2d01b201046168015154e091c26689cd099e02ac557815f14be0e1c032404f985a088c09f402b8ae6119424d4015802a059c00a8017142a00ac141856f00f2212c46280150a46026c02c83ed051a123c30b886d02d621a2015c02b002a005c14181ac80570054015849f006900ae015816302d2145c04d804f0032044457d404f805620f400a8017032a144c15f843c8057005402780990056145c57d80fb0afa22fc2a18869028a115418e82ef0279026600a804f093e148c2ad851715f60494434404f802a005c04d8517117e1b445b94015809e00fc00a89c680f3)) (q (ReplayFast.packedGroup 6 0x2e0138553001603a4014400b8032154c013807b0016075c13a80788017154c01382690012097405d807b00460f6400c801f012e002c1ea8169164a02243d3827700e200d42b58b0f0c4e16ac06e80df1616296428281d11629009e2a980f70012097400c8553003e009c138807c804f2c9413b816907b2009c11b80df04e215dc61a80ae804f09c404240238aa6006401181d701ed008e2a9802d004609dc2a98017001209741ec801504e202cc06d80af010a08dc58782010c4a18a42ed85510b5e15e404582b3069211d44c68327012a13c2011c55300322c9407b401b84e601d2005c55301ed00262a98019163a03dc2a980190012006c00a8bc1080a101c01b80710ad633ac00580ed002e09dc0b7803d017a15fc3ca80f50206070200dcb1d16d603da00cc019044a154c36780f68033154c1128231003208bc0d58291052e231401385590036023c5e28151005603da00dc21f135e006c230833f05ed00660118553045e08c401f802b003200ca013c553044a009a01fc22501ed009e01f80f68047154c06c8023044a08c42378106804701442a9823100460f4c013804d113203ca026c553003e013455883d3052e104a026c231002a2ac414b81b314a6281c53e87fb01e202c4539402791320132011c051002a009c3d3849f084603540118a3e804f08c42a980f3009a036401380b9044a08c410a80fd0a62157c05b862881730f6400a86b301aa294a05bc57909da035a013c225046208542a9809704d2009c2fb8acb0d920f642a986b301ed01462a980d9044a08c410a8017082e02dc0738051012e09a401380dd0bf6175c3264051844a08c410a855301fa02e43148271016601f436483d907c6014407b40b98bbe15e42f28af901f102de06c80170196030415a80b904e202da060c0171886176c2fc802704e202bc57c80b2804f025c57c8268802b009c00a8553018d009e61280c102d20f5409a803116b62f3c2a9801f004e03ba00ac0c10aa6007c00a8169021100562a9801f07320052084c3d306fa104c2068adb100203ba076c0ed04d1041e06b8268820b02b456280e280db01b404e40fd84e202ba073c0e702a903b601882730185039e138810681af09c405940cb81b211ac00b40bf81d602841ed80a2814b0d840c34001878a000204fc3c7000102761e4800081230424000408786da0002041c36f0001019e1e8800080c70f3400040538a66082a006c17d001900460da80108037023c00d404382fa080a015c031017d006e04382c68033020c15e400f80ba0412003c065001e035c2708019002e001c01a801a80330814134832f094e025c270802b01b201c420f84b101ae037411f8001008618a436483d900320e2c05c40198326129c00c8703088a0bfc1a486f4808717a429b403b883e14c40e2830306c217c45eb87090689001e003800f807209a2003c4a103921384074800f00a6025c02280b5017614d40038001044a00ec6678429099613241c082ff008618942af856107ba09dc0968196807708940258185039212cc00b84e101b2027c01d400f81d2138425081c9039a039c31e8017006231a40298307032e015404b8185001e0362021c4e101d2010c02980968087173400380010d360372014c03901ee00fc1ea8169005228ac1d5835108f100b600f839901b9006e23a8349012e2ff42fc85af05661a3c038814f030a0894375831a800f001c2cd84a103ee047402581c900362584033401b805a018c0c78017085206dc06c4007800e04740524007831e001c048801b0702010c186809c8123072428d842d19220242052c0a5030a063c00b802d16fa12ac0a740a58942138402f81c90a3610b4048c26f021e032a016c04f01ad006600c802c811b034405383df07e61c6407e84ab199e01c2027c2730191011e11e81d48073129401c8031169608ac19c8cc50d720d3c1a8820d0e1900e64898759008e00e43828b4b0672331419b80a5137100e602384890012023413381bf0002081400b8b4b045612940c281770362064466286d50956067c07682650392013c038811f08321e2c24185f10b722f6415882f5007102362528248808f1b5c5a58cd5011a1a2c023408d99aa023404840cf80e20acc19080cf000101462cc80008007000c02840178006005a022c003008900560018014820f000c42a401180060042010c0030041007e001801e8207000c09840d98006036207ec003055d03ee00182a481f3000c62740f78006056a07ac0030bfd031e00180c681e7000c0ed40eb80061212074c0030d55039e00186a681cb000c38b40e3800624e2070c00312510376001889a81b7000c41d40d7800621f2069c00311d9034600188fa819b000c47b40c980061f62062c0031005030e00188168177000c43540b98006223a05bc003107d02ce001885c815f000c42f40ad80062572055c00312f5029e00188fc8147000c49d40a18006257a04dc00311c502660018918812f000c4614085800620da040c00311bd01fe001881880fb000c422407b800620ba03cc0030f6501de00187ee80eb000c3e4407380061f92038c00300e201cc0188c5112b501ce0018451102901c6001879280df000c46e88df095e238a01ac003118600d4134406d86ce0002001c0b50005019e114809313720434136404387020724021405b8786) (q (ReplayFast.packedGroup 5 0x174c13b862b196100560068003002a01c400d80cd0d8e038200dc0710026005c20c882b01a620ac27083630a66023431285ef0c0a04643cb401589c2000c25081c9174e017c136800f8a3607d2001c00d01fe00e400180ad019a003c03884a1039201141da80e0801f03ac22e4003807203fc0068013002e02d4003800f00e210640388003046e004441584af076a034a008c0d10606014c071400f816a00341ee810101fe12840e4800f063e330417f84ab1732174c315855f015203646348042801f017400781f4801b00e40068067002a004407280190a3a021c041826b003a04e40178b1b05260a540de401980ce070c4168055013a0004155891f06760564128400d802a029c0098017001a01c420c830312fa026c0038237017e028c08182c0801b005400881c9001a09b200ac01101ca040400a81c90852010c4b0806901262d0a00ac09101fe029c05580a10026005c0388015019e028a00ac0a7013203ec0524011814e0064033809101b2004c00b80390156004400d807101e600540a482ff00da03ea00cc01900e200e400dc013002e029c25080d9082e028407280ab0022122c00d85f90bb610cc5aa80fa8037072402384a109d61e44255821500d615b200cc0a700260c0c01c801588fa005c06c841701560044079848b0de9004e4c88193044a085a008c0ab06960282005c09100ce027a004c0090d6500162a98031001603240058553000e00c40048019002a00440a680750046154c018800b0032001403f803900e20084009801719d60cbc1e9806301b200ec03940138016154c01c8019006200140108071029a01d400384190026302c03b40138aa601c420c800b007200640188009000a008403f814d00ea030c0038063002617c42f9862918822b441bf80768027106431c8c57037e0bfc5e3805b00ea0d7428e82370a6a177400940118062001403f80390186001c2d185a70be6006c03880210022005c20c863918ae06fc17f8303178e018c03a805b046e14d41ae8508803716942e485a30bbe00c400a876d00961d5c03981850082005a005c55304e6001a004c5530016001c2a9800b0062013c2a9801f0032002412e800b003600c401c83d9002a009c03880050052018c6758103002e00942cf8acb04e603b4568807e804b01c420c823704e6022c076807f004201dc0c48ad1181e2c5431286270c520c0430285ab0af20d94012805908ce0122014c553003e0064004825d001600c400d802700e2001401c83d9060609cc076807f004214d45e583b3181d009e11b80150eda00dc202829d04ee008c2cf85a916160e94630402384a6022a00dc0310035) (ReplayFast.packedGroup 3 0x2a98003000e09cc0018001000a000a000c001018a0e4403b400381ee002450a800180ca00c401c8013002e003c03884190006019c048800d12fa233c00082770022002c04e83d906ba1474277826f037e198c003823700dd004600080030122019c416806113720cec02b89128003003c038800300ce024400688c504d6147404e800100320bfc1ec821901b1003e0018067006d000e001801103920d5c5d3826d00c2003a008c0390026005c03880150006003405680d106060044040823904de06fc5b185f50ba60412008c0d10606004c00b84190022141c11a8c0504d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18160 : (runProg 6 (evenMask 217) (s18160,get4 s18160 0) p18160).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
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
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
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
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h64 h76 h84 h90 h93 h96 h100 h102 h107 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s18160 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z5039,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1146 7),Z6875,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R Z2478 u46 46) u64 64),Z3831⟩,⟨⟨(R u71 Z322 71),(R (R Z5373 u90 90) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u96 (R u93 Z1582 93) 96),(R Z7589 u28 28),(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,(R (R Z2740 u54 54) u61 61),Z4223⟩,⟨⟨(R u93 Z628 93),(R Z5755 u107 107),(R u93 Z628 93),(R u93 Z628 93)⟩,Z1877,(R u57 Z2940 57),Z4691⟩,⟨⟨(R u65 Z854 65),Z6074,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u44 Z2194 44),Z3373,(R Z4901 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5199 u90 90) u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1215 84),(R (R Z6999 u28 28) u116 116),(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R u121 Z2535 121),Z3880⟩,⟨⟨(R u71 Z362 71),(R Z5394 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u1 Z1672 1),(R Z7743 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 Z2807 126),(R Z4299 u90 90)⟩,⟨⟨Z679,(R Z5795 u107 107),Z679,Z679⟩,(R (R Z1945 u46 46) u54 54),(R u126 (R u121 Z2992 121) 126),(R Z4745 u76 76)⟩,⟨⟨(R u84 Z950 84),Z6743,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u44 Z2255 44),Z3564,(R (R Z4941 u90 90) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5276,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u30 Z1305 30),(R Z7136 u28 28),(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R Z2610 u116 116),(R Z4031 u76 76)⟩,⟨⟨Z440,(R Z5415 u90 90),Z440,Z440⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z7848 u116 116),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,Z2858,(R Z4543 u102 102)⟩,⟨⟨(R u7 Z723 7),Z5821,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u71 Z2022 71),(R u121 Z3048 121),(R (R Z4793 u76 76) u90 90)⟩,⟨⟨(R Z1044 u29 29),Z6772,(R Z1044 u29 29),(R Z1044 u29 29)⟩,Z2339,Z3679,Z4960⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5316 u90 90) u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1429 84),(R Z7256 u28 28),(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R Z2662 u116 116),Z4099⟩,⟨⟨(R Z540 u76 76),Z5507,(R Z540 u76 76),(R Z540 u76 76)⟩,(R u44 (R u36 Z1823 36) 44),Z2878,(R Z4616 u107 107)⟩,⟨⟨Z788,Z5854,Z788,Z788⟩,(R u57 Z2089 57),(R (R Z3233 u61 61) u64 64),(R (R Z4869 u76 76) u107 107)⟩,⟨⟨Z1103,Z6832,Z1103,Z1103⟩,Z2411,Z3782,Z5017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5043,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1167 71),Z6889,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2495,Z3841⟩,⟨⟨(R u71 Z327 71),(R Z5377 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u96 Z1589 96),(R Z7596 u28 28),(R u96 Z1589 96),(R u96 Z1589 96)⟩,(R Z2745 u61 61),Z4243⟩,⟨⟨(R u93 Z635 93),Z5762,(R u93 Z635 93),(R u93 Z635 93)⟩,Z1909,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4711⟩,⟨⟨Z884,Z6318,Z884,Z884⟩,(R u44 Z2243 44),Z3458,(R Z4926 u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5203 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u96 Z1222 96),(R Z7025 u116 116),(R u96 Z1222 96),(R u96 Z1222 96)⟩,(R u121 Z2544 121),Z3884⟩,⟨⟨(R u71 Z367 71),(R Z5399 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u65 Z1695 65),(R Z7753 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2821 u102 102),(R Z4307 u90 90)⟩,⟨⟨Z687,(R Z5800 u107 107),Z687,Z687⟩,(R u7 Z1986 7),(R u57 Z3019 57),(R Z4749 u76 76)⟩,⟨⟨(R u84 Z998 84),Z6751,(R u84 Z998 84),(R u84 Z998 84)⟩,(R u44 (R u36 Z2259 36) 44),Z3572,(R Z4945 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5286,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1363 u28 28),Z7153,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2619,(R Z4043 u76 76)⟩,⟨⟨Z456,Z5466,Z456,Z456⟩,Z1765,Z2863,(R Z4554 u107 107)⟩,⟨⟨(R u71 Z739 71),Z5826,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u36 Z2042 36),Z3071,(R (R Z4798 u76 76) u90 90)⟩,⟨⟨(R u93 Z1058 93),Z6788,(R u93 Z1058 93),(R u93 Z1058 93)⟩,(R Z2346 u125 125),Z3713,Z4964⟩⟩,⟨⟨⟨Z287,(R Z5322 u90 90),Z287,Z287⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z7275,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,Z2668,Z4115⟩,⟨⟨(R Z545 u107 107),(R (R Z5720 u102 102) u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,(R u44 (R u36 Z1827 36) 44),Z2897,Z4639⟩,⟨⟨(R u96 Z800 96),Z5860,(R u96 Z800 96),(R u96 Z800 96)⟩,(R u121 Z2117 121),Z3256,(R (R Z4873 u76 76) u107 107)⟩,⟨⟨Z1112,(R Z6843 u28 28),Z1112,Z1112⟩,Z2431,Z3789,(R Z5022 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5048,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1174 71),Z6920,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2505 u108 108) u128 128),Z3860⟩,⟨⟨(R u71 Z332 71),(R Z5381 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u96 Z1637 96),(R Z7645 u28 28),(R u96 Z1637 96),(R u96 Z1637 96)⟩,Z2761,Z4251⟩,⟨⟨Z647,Z5771,Z647,Z647⟩,(R Z1920 u102 102),(R u121 Z2953 121),Z4723⟩,⟨⟨(R u84 Z902 84),Z6724,(R u84 Z902 84),(R u84 Z902 84)⟩,(R u44 (R u36 Z2247 36) 44),Z3501,Z4930⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5207 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 (R u84 Z1226 84) 96),Z7046,(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,Z2560,(R Z3975 u76 76)⟩,⟨⟨(R u65 Z415 65),(R Z5403 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1712,(R (R Z7768 u28 28) u116 116),Z1712,Z1712⟩,Z2830,Z4347⟩,⟨⟨Z696,(R Z5807 u107 107),Z696,Z696⟩,(R u71 Z2007 71),(R u57 Z3029 57),(R Z4781 u76 76)⟩,⟨⟨(R u84 Z1010 84),Z6757,(R u84 Z1010 84),(R u84 Z1010 84)⟩,Z2310,Z3642,(R Z4949 u90 90)⟩⟩,⟨⟨⟨Z194,Z5296,Z194,Z194⟩,⟨Z1373,(R Z7170 u116 116),Z1373,Z1373⟩,Z2634,(R Z4059 u90 90)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5480 u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,(R Z1814 u100 100),Z2868,(R Z4594 u107 107)⟩,⟨⟨(R u71 Z746 71),Z5835,(R u71 Z746 71),(R u71 Z746 71)⟩,Z2076,(R (R Z3120 u108 108) u128 128),(R (R Z4859 u76 76) u107 107)⟩,⟨⟨(R u30 Z1078 30),(R Z6808 u28 28),(R u30 Z1078 30),(R u30 Z1078 30)⟩,(R u126 Z2384 126),Z3738,(R Z5006 u102 102)⟩⟩,⟨⟨⟨(R Z296 u102 102),(R (R (R Z5364 u90 90) u102 102) u107 107),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z7286,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,(R u36 Z2674 36),(R Z4191 u90 90)⟩,⟨⟨Z551,(R Z5730 u102 102),Z551,Z551⟩,(R u44 (R u36 Z1832 36) 44),(R (R Z2904 u54 54) u64 64),Z4659⟩,⟨⟨(R u1 Z817 1),Z5866,(R u1 Z817 1),(R u1 Z817 1)⟩,Z2136,(R (R Z3260 u125 125) u128 128),(R Z4881 u76 76)⟩,⟨⟨(R Z1123 u94 94),Z6860,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R Z2449 u107 107),Z3805,Z5030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5056,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1205 u20 20),Z6939,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u57 Z2512 57),Z3864⟩,⟨⟨(R u7 Z339 7),(R (R Z5387 u90 90) u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z7696 u28 28),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,(R Z2770 u125 125),(R Z4283 u90 90)⟩,⟨⟨Z663,Z5788,Z663,Z663⟩,Z1925,(R u121 Z2961 121),(R Z4734 u76 76)⟩,⟨⟨(R Z915 u90 90),(R Z6738 u28 28),(R Z915 u90 90),(R Z915 u90 90)⟩,(R u44 (R u36 Z2251 36) 44),Z3533,Z4934⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5221,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z7118 u28 28),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,(R (R Z2586 u54 54) u58 58),(R Z4010 u76 76)⟩,⟨⟨(R u65 Z428 65),(R Z5407 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1746,(R Z7821 u116 116),Z1746,Z1746⟩,Z2854,(R Z4527 u102 102)⟩,⟨⟨(R Z703 u94 94),(R Z5814 u107 107),(R Z703 u94 94),(R Z703 u94 94)⟩,(R u71 Z2016 71),(R u57 Z3033 57),(R (R Z4789 u76 76) u90 90)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R Z6762 u116 116),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R (R Z2320 u46 46) u61 61),Z3672,Z4956⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5305,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1392,Z7247,Z1392,Z1392⟩,Z2656,Z4089⟩,⟨⟨(R Z491 u90 90),Z5497,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u36 Z1819 36),Z2874,(R Z4607 u107 107)⟩,⟨⟨Z758,Z5847,Z758,Z758⟩,(R Z2080 u102 102),(R u126 Z3207 126),(R Z4864 u76 76)⟩,⟨⟨(R u30 Z1087 30),Z6817,(R u30 Z1087 30),(R u30 Z1087 30)⟩,Z2401,Z3775,(R Z5010 u102 102)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R Z5368 u90 90) u102 102),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1571,Z7338,Z1571,Z1571⟩,(R u36 Z2683 36),(R Z4211 u102 102)⟩,⟨⟨(R u44 Z559 44),(R Z5745 u102 102),(R u44 Z559 44),(R u44 Z559 44)⟩,(R u44 (R u36 Z1836 36) 44),(R Z2928 u128 128),Z4679⟩,⟨⟨(R u65 Z845 65),Z5871,(R u65 Z845 65),(R u65 Z845 65)⟩,(R Z2185 u108 108),Z3335,(R Z4892 u76 76)⟩,⟨⟨(R Z1128 u94 94),Z6866,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2454,Z3827,Z5034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5040,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1158 71),(R Z6876 u116 116),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2482,Z3833⟩,⟨⟨(R u71 Z324 71),(R Z5374 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u96 (R u93 Z1583 93) 96),(R Z7590 u28 28),(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,(R (R Z2741 u54 54) u61 61),Z4227⟩,⟨⟨Z629,(R Z5758 u107 107),Z629,Z629⟩,Z1879,(R u57 Z2945 57),Z4696⟩,⟨⟨(R u65 Z856 65),Z6206,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u44 Z2196 44),Z3382,(R Z4903 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5200 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u96 Z1217 96),Z7009,(R u96 Z1217 96),(R u96 Z1217 96)⟩,(R u121 Z2538 121),Z3881⟩,⟨⟨(R u71 Z363 71),(R Z5395 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u65 Z1689 65),(R Z7749 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u126 Z2809 126),(R Z4303 u90 90)⟩,⟨⟨Z680,(R Z5796 u107 107),Z680,Z680⟩,(R (R Z1948 u46 46) u54 54),(R u126 (R u121 Z2996 121) 126),(R Z4746 u76 76)⟩,⟨⟨(R u84 Z952 84),Z6745,(R u84 Z952 84),(R u84 Z952 84)⟩,(R u44 (R u36 Z2256 36) 44),Z3568,(R Z4942 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5278 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1312 u28 28) u58 58),Z7145,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,Z2611,(R Z4032 u76 76)⟩,⟨⟨Z450,(R Z5417 u90 90),Z450,Z450⟩,(R Z1762 u100 100),Z2859,(R Z4547 u102 102)⟩,⟨⟨(R u7 Z725 7),Z5823,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u71 Z2023 71),(R u121 Z3055 121),(R (R Z4794 u76 76) u90 90)⟩,⟨⟨(R u93 Z1051 93),Z6780,(R u93 Z1051 93),(R u93 Z1051 93)⟩,(R Z2342 u125 125),Z3707,Z4961⟩⟩,⟨⟨⟨Z247,(R Z5317 u90 90),Z247,Z247⟩,⟨(R u96 (R u84 Z1438 84) 96),Z7265,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,(R Z2663 u116 116),Z4107⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5508,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,(R u36 Z1824 36),Z2884,Z4627⟩,⟨⟨(R u96 Z794 96),Z5855,(R u96 Z794 96),(R u96 Z794 96)⟩,(R u57 Z2095 57),(R (R Z3234 u61 61) u64 64),(R (R Z4870 u76 76) u107 107)⟩,⟨⟨Z1105,(R Z6840 u28 28),Z1105,Z1105⟩,Z2413,Z3783,Z5018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5044,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1169 71),Z6893,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2501 u108 108) u128 128),Z3854⟩,⟨⟨(R u71 Z329 71),(R Z5378 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u93 Z1592 93),(R Z7616 u116 116),(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2755,Z4244⟩,⟨⟨(R u93 Z637 93),Z5766,(R u93 Z637 93),(R u93 Z637 93)⟩,Z1911,(R u121 Z2949 121),Z4715⟩,⟨⟨(R u84 Z891 84),(R Z6646 u116 116),(R u84 Z891 84),(R u84 Z891 84)⟩,(R u44 (R u36 Z2244 36) 44),Z3471,Z4927⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5204 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u96 Z1223 96),Z7038,(R u96 Z1223 96),(R u96 Z1223 96)⟩,(R u121 Z2547 121),Z3885⟩,⟨⟨(R u71 Z368 71),(R Z5400 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u65 Z1698 65),(R Z7760 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2825,(R Z4308 u90 90)⟩,⟨⟨Z689,(R Z5801 u107 107),Z689,Z689⟩,(R u7 Z1990 7),(R u57 Z3020 57),(R (R Z4768 u76 76) u90 90)⟩,⟨⟨(R u84 Z1001 84),Z6752,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u44 (R u36 Z2260 36) 44),Z3575,(R Z4946 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5288,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1364 u28 28),(R Z7156 u116 116),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2620,(R Z4044 u76 76)⟩,⟨⟨Z459,(R Z5476 u107 107),Z459,Z459⟩,(R u36 Z1773 36),Z2864,Z4564⟩,⟨⟨(R u71 Z740 71),Z5827,(R u71 Z740 71),(R u71 Z740 71)⟩,Z2044,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4811 u76 76)⟩,⟨⟨Z1072,Z6799,Z1072,Z1072⟩,(R Z2347 u125 125),Z3733,Z4965⟩⟩,⟨⟨⟨Z290,(R Z5325 u90 90),Z290,Z290⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z7276 u116 116),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,(R u36 Z2669 36),Z4116⟩,⟨⟨Z547,(R (R Z5722 u102 102) u107 107),Z547,Z547⟩,(R u36 Z1828 36),(R (R Z2899 u54 54) u64 64),Z4644⟩,⟨⟨(R u96 Z804 96),Z5861,(R u96 Z804 96),(R u96 Z804 96)⟩,(R u121 Z2119 121),Z3257,(R (R Z4874 u76 76) u107 107)⟩,⟨⟨Z1114,Z6856,Z1114,Z1114⟩,Z2435,Z3793,(R Z5023 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5049,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1175 71),Z6925,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R Z2506 u108 108) u128 128),Z3861⟩,⟨⟨(R u71 Z333 71),(R (R Z5383 u90 90) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u96 Z1638 96),(R Z7676 u116 116),(R u96 Z1638 96),(R u96 Z1638 96)⟩,(R Z2766 u125 125),(R (R Z4271 u90 90) u102 102)⟩,⟨⟨Z652,Z5772,Z652,Z652⟩,(R Z1921 u102 102),(R u121 Z2955 121),Z4727⟩,⟨⟨(R u84 Z903 84),Z6731,(R u84 Z903 84),(R u84 Z903 84)⟩,(R u44 Z2248 44),Z3519,Z4931⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5218,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1228 96),(R Z7051 u116 116),(R u96 Z1228 96),(R u96 Z1228 96)⟩,(R (R Z2581 u54 54) u58 58),(R Z3976 u76 76)⟩,⟨⟨(R u65 Z418 65),(R Z5404 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u36 Z1724 36),Z7790,(R u36 Z1724 36),(R u36 Z1724 36)⟩,Z2836,Z4352⟩,⟨⟨(R Z699 u94 94),(R Z5808 u107 107),(R Z699 u94 94),(R Z699 u94 94)⟩,(R u71 Z2010 71),(R u57 Z3030 57),(R Z4782 u76 76)⟩,⟨⟨(R u84 Z1013 84),Z6758,(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R (R Z2316 u46 46) u61 61),Z3645,(R Z4950 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5298,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1384,(R Z7172 u116 116),Z1384,Z1384⟩,Z2635,(R Z4060 u90 90)⟩,⟨⟨(R Z488 u76 76),Z5482,(R Z488 u76 76),(R Z488 u76 76)⟩,(R (R Z1815 u100 100) u107 107),Z2869,(R Z4599 u107 107)⟩,⟨⟨(R u71 Z748 71),Z5841,(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R Z2077 u100 100) u102 102),(R (R (R Z3123 u108 108) u116 116) u128 128),(R Z4861 u76 76)⟩,⟨⟨Z1079,Z6810,Z1079,Z1079⟩,(R u126 Z2386 126),Z3739,(R Z5007 u102 102)⟩⟩,⟨⟨⟨(R Z297 u102 102),(R (R Z5365 u90 90) u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z7292 u116 116),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,Z2677,(R Z4192 u90 90)⟩,⟨⟨(R u44 Z553 44),(R Z5733 u102 102),(R u44 Z553 44),(R u44 Z553 44)⟩,(R u44 (R u36 Z1833 36) 44),Z2908,Z4663⟩,⟨⟨(R u1 Z823 1),Z5867,(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R Z2161 u46 46) u58 58),(R (R Z3261 u125 125) u128 128),(R Z4882 u76 76)⟩,⟨⟨(R Z1124 u94 94),(R Z6861 u116 116),(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2451,Z3806,Z5031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5193 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u96 Z1210 96),Z6965,(R u96 Z1210 96),(R u96 Z1210 96)⟩,(R u57 Z2515 57),Z3866⟩,⟨⟨(R u7 Z340 7),(R (R Z5388 u90 90) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R Z7716 u116 116),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,(R Z2771 u125 125),(R Z4287 u90 90)⟩,⟨⟨(R u30 Z666 30),(R Z5790 u107 107),(R u30 Z666 30),(R u30 Z666 30)⟩,Z1928,(R u121 Z2962 121),(R (R Z4735 u76 76) u90 90)⟩,⟨⟨Z917,Z6740,Z917,Z917⟩,(R u44 Z2252 44),Z3545,Z4935⟩⟩,⟨⟨⟨Z88,(R Z5266 u102 102),Z88,Z88⟩,⟨(R u121 (R u93 Z1279 93) 121),Z7120,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,Z2605,(R Z4012 u76 76)⟩,⟨⟨(R u65 Z430 65),(R Z5409 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1758,(R Z7825 u116 116),Z1758,Z1758⟩,Z2855,(R Z4531 u102 102)⟩,⟨⟨(R Z704 u94 94),(R Z5816 u107 107),(R Z704 u94 94),(R Z704 u94 94)⟩,(R u71 Z2018 71),(R u57 Z3034 57),(R (R (R Z4790 u76 76) u90 90) u107 107)⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z6763,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,Z2330,Z3674,(R Z4957 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5308,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1393,(R Z7250 u28 28),Z1393,Z1393⟩,Z2658,Z4093⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z5501,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,(R u44 (R u36 Z1820 36) 44),Z2875,(R Z4611 u107 107)⟩,⟨⟨Z780,Z5848,Z780,Z780⟩,(R (R Z2082 u100 100) u102 102),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z4866 u76 76)⟩,⟨⟨Z1088,Z6822,Z1088,Z1088⟩,Z2402,Z3776,(R Z5011 u102 102)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R Z5370 u90 90) u102 102),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1572,(R Z7472 u116 116),Z1572,Z1572⟩,(R Z2688 u20 20),Z4215⟩,⟨⟨(R u44 Z561 44),(R Z5750 u102 102),(R u44 Z561 44),(R u44 Z561 44)⟩,(R u36 Z1837 36),(R (R Z2929 u116 116) u128 128),Z4683⟩,⟨⟨(R u65 Z847 65),Z5872,(R u65 Z847 65),(R u65 Z847 65)⟩,Z2187,Z3339,(R Z4895 u76 76)⟩,⟨⟨(R u7 Z1132 7),(R Z6867 u116 116),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u44 Z2459 44),Z3828,Z5036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5041,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z1163 71),(R Z6881 u116 116),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2484,Z3835⟩,⟨⟨(R u71 Z325 71),(R Z5375 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u96 Z1586 96),(R Z7592 u28 28),(R u96 Z1586 96),(R u96 Z1586 96)⟩,(R (R Z2743 u54 54) u61 61),Z4231⟩,⟨⟨(R u93 Z631 93),(R Z5759 u107 107),(R u93 Z631 93),(R u93 Z631 93)⟩,Z1893,(R u57 Z2946 57),Z4700⟩,⟨⟨Z864,Z6246,Z864,Z864⟩,(R u44 Z2198 44),Z3384,(R Z4921 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5201 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u96 (R u84 Z1219 84) 96),Z7016,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,(R u121 Z2541 121),Z3882⟩,⟨⟨(R u71 Z364 71),(R Z5397 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u65 Z1692 65),(R Z7751 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 Z2813 126),(R Z4304 u90 90)⟩,⟨⟨Z682,(R Z5798 u107 107),Z682,Z682⟩,(R (R Z1949 u46 46) u54 54),(R u126 (R u121 Z2997 121) 126),(R Z4747 u76 76)⟩,⟨⟨Z969,Z6748,Z969,Z969⟩,(R u44 (R u36 Z2257 36) 44),Z3569,(R (R Z4943 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5283 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1341,Z7146,Z1341,Z1341⟩,(R Z2612 u116 116),(R Z4041 u76 76)⟩,⟨⟨Z452,(R Z5457 u102 102),Z452,Z452⟩,(R Z1763 u102 102),Z2860,(R Z4548 u102 102)⟩,⟨⟨(R u71 Z733 71),Z5824,(R u71 Z733 71),(R u71 Z733 71)⟩,Z2030,(R u121 Z3057 121),(R (R Z4796 u76 76) u90 90)⟩,⟨⟨(R u93 Z1054 93),Z6785,(R u93 Z1054 93),(R u93 Z1054 93)⟩,(R Z2344 u125 125),Z3708,Z4962⟩⟩,⟨⟨⟨Z267,(R (R Z5318 u90 90) u107 107),Z267,Z267⟩,⟨(R u93 Z1484 93),Z7267,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R Z2664 u116 116),Z4111⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z5710 u102 102),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,(R u36 Z1825 36),Z2885,Z4628⟩,⟨⟨(R u96 Z798 96),Z5856,(R u96 Z798 96),(R u96 Z798 96)⟩,(R u57 Z2099 57),Z3254,(R (R Z4871 u76 76) u107 107)⟩,⟨⟨Z1108,(R Z6841 u28 28),Z1108,Z1108⟩,Z2429,Z3784,Z5019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5045,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1171 71),Z6895,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R Z2503 u108 108) u128 128),Z3858⟩,⟨⟨(R u71 Z330 71),(R Z5379 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u93 Z1594 93),Z7626,(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2757,Z4247⟩,⟨⟨(R u93 Z641 93),Z5769,(R u93 Z641 93),(R u93 Z641 93)⟩,Z1914,(R u121 Z2951 121),Z4716⟩,⟨⟨(R u84 Z894 84),Z6714,(R u84 Z894 84),(R u84 Z894 84)⟩,(R u44 Z2245 44),Z3498,(R Z4928 u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5205 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1224,(R Z7043 u28 28),Z1224,Z1224⟩,(R u121 Z2550 121),(R Z3911 u90 90)⟩,⟨⟨(R u71 Z369 71),(R Z5401 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u65 Z1703 65),(R Z7762 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2826,(R Z4311 u90 90)⟩,⟨⟨Z691,(R Z5805 u107 107),Z691,Z691⟩,(R u7 Z1992 7),(R u57 Z3021 57),(R (R Z4775 u76 76) u107 107)⟩,⟨⟨(R u84 Z1007 84),(R Z6754 u28 28),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u44 Z2261 44),Z3579,(R Z4947 u90 90)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5289,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1365 u28 28),Z7158,(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2623,Z4055⟩,⟨⟨Z473,(R Z5478 u107 107),Z473,Z473⟩,Z1791,Z2865,Z4567⟩,⟨⟨(R u71 Z742 71),Z5830,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u36 Z2047 36),(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z4850 u76 76) u102 102) u107 107)⟩,⟨⟨Z1076,Z6803,Z1076,Z1076⟩,(R u126 Z2377 126),Z3735,(R Z5002 u102 102)⟩⟩,⟨⟨⟨Z294,(R Z5326 u90 90),Z294,Z294⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z7278,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,Z2671,Z4119⟩,⟨⟨Z548,(R (R Z5723 u102 102) u107 107),Z548,Z548⟩,(R u36 Z1830 36),(R (R Z2900 u54 54) u64 64),Z4647⟩,⟨⟨(R Z806 u76 76),Z5862,(R Z806 u76 76),(R Z806 u76 76)⟩,(R u121 Z2126 121),(R (R Z3258 u125 125) u128 128),(R (R Z4875 u76 76) u107 107)⟩,⟨⟨Z1118,Z6857,Z1118,Z1118⟩,Z2437,Z3801,(R Z5025 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5052,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1182,Z6926,Z1182,Z1182⟩,Z2507,Z3862⟩,⟨⟨(R u7 Z337 7),(R (R Z5384 u90 90) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u96 Z1640 96),(R Z7690 u28 28),(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R Z2767 u125 125),(R Z4276 u90 90)⟩,⟨⟨Z653,Z5780,Z653,Z653⟩,(R Z1922 u102 102),(R u121 Z2956 121),Z4731⟩,⟨⟨(R u84 Z906 84),Z6733,(R u84 Z906 84),(R u84 Z906 84)⟩,(R u44 Z2249 44),Z3527,Z4932⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5219,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1235,Z7074,Z1235,Z1235⟩,(R (R Z2582 u54 54) u58 58),(R Z3984 u76 76)⟩,⟨⟨(R u65 Z424 65),(R Z5405 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u36 Z1726 36),Z7798,(R u36 Z1726 36),(R u36 Z1726 36)⟩,Z2852,Z4363⟩,⟨⟨(R Z701 u94 94),(R Z5809 u107 107),(R Z701 u94 94),(R Z701 u94 94)⟩,(R u71 Z2012 71),(R u57 Z3031 57),(R Z4783 u76 76)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z6759,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R (R Z2318 u46 46) u61 61),Z3665,(R Z4951 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5301,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1388,Z7222,Z1388,Z1388⟩,Z2639,(R Z4079 u102 102)⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z5491,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,(R (R Z1816 u100 100) u107 107),Z2872,(R Z4603 u107 107)⟩,⟨⟨(R u71 Z749 71),Z5842,(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R Z2078 u100 100) u102 102),(R u126 Z3204 126),(R Z4862 u76 76)⟩,⟨⟨(R u30 Z1081 30),Z6811,(R u30 Z1081 30),(R u30 Z1081 30)⟩,(R u126 Z2390 126),Z3761,(R Z5008 u102 102)⟩⟩,⟨⟨⟨(R Z298 u102 102),(R (R Z5366 u90 90) u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z7300,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,(R u36 Z2678 36),Z4195⟩,⟨⟨(R u44 Z555 44),(R Z5735 u102 102),(R u44 Z555 44),(R u44 Z555 44)⟩,(R u36 Z1834 36),(R (R Z2925 u116 116) u128 128),Z4666⟩,⟨⟨(R u65 Z840 65),Z5868,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2180,Z3319,(R Z4883 u76 76)⟩,⟨⟨(R Z1126 u94 94),Z6863,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R Z2452 u107 107),Z3808,Z5032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5197 u90 90) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1212,(R Z6980 u116 116),Z1212,Z1212⟩,(R u57 Z2516 57),Z3868⟩,⟨⟨(R u7 Z344 7),(R (R Z5389 u90 90) u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R Z7739 u28 28) u116 116),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,(R u126 Z2800 126),(R Z4288 u90 90)⟩,⟨⟨(R u30 Z669 30),(R Z5791 u107 107),(R u30 Z669 30),(R u30 Z669 30)⟩,Z1931,(R u121 Z2963 121),(R (R Z4740 u76 76) u102 102)⟩,⟨⟨(R Z940 u20 20),Z6741,(R Z940 u20 20),(R Z940 u20 20)⟩,(R u44 (R u36 Z2253 36) 44),Z3546,Z4936⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5268 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z7132 u28 28),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R Z2607 u116 116),(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R u65 Z431 65),(R Z5410 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z7830 u116 116),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,Z2856,(R Z4532 u102 102)⟩,⟨⟨(R u7 Z710 7),Z5817,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u71 Z2019 71),(R u121 Z3045 121),(R (R Z4791 u76 76) u90 90)⟩,⟨⟨(R (R u84 Z1022 84) u116 116),Z6767,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,Z2334,Z3675,Z4958⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5310,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u96 (R u84 Z1425 84) 96),(R Z7252 u28 28),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,(R Z2660 u116 116),Z4095⟩,⟨⟨Z493,Z5504,Z493,Z493⟩,(R u36 Z1821 36),Z2876,(R Z4614 u107 107)⟩,⟨⟨(R Z784 u32 32),Z5850,(R Z784 u32 32),(R Z784 u32 32)⟩,Z2083,Z3211,(R Z4867 u76 76)⟩,⟨⟨(R u30 Z1093 30),Z6823,(R u30 Z1093 30),(R u30 Z1093 30)⟩,Z2404,Z3778,Z5015⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5371 u90 90) u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u96 (R u93 Z1580 93) 96),(R Z7488 u116 116),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,Z2719,(R Z4219 u107 107)⟩,⟨⟨(R u44 Z564 44),(R Z5752 u102 102),(R u44 Z564 44),(R u44 Z564 44)⟩,(R u44 (R u36 Z1838 36) 44),(R (R Z2930 u116 116) u128 128),Z4684⟩,⟨⟨(R u65 Z849 65),Z6002,(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z2188 u108 108),Z3351,(R Z4896 u76 76)⟩,⟨⟨(R u7 Z1135 7),Z6868,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u44 Z2461 44),Z3829,Z5037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5042,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1165 71),(R Z6883 u116 116),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2489,Z3837⟩,⟨⟨(R u71 Z326 71),(R Z5376 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u96 Z1588 96),(R (R Z7595 u28 28) u116 116),(R u96 Z1588 96),(R u96 Z1588 96)⟩,(R (R Z2744 u54 54) u61 61),Z4239⟩,⟨⟨Z632,(R Z5760 u107 107),Z632,Z632⟩,Z1908,(R u57 Z2947 57),Z4704⟩,⟨⟨Z882,Z6270,Z882,Z882⟩,Z2207,Z3455,Z4922⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5202 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1221 84),(R Z7020 u116 116),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u121 Z2542 121),Z3883⟩,⟨⟨(R u71 Z365 71),(R Z5398 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u65 Z1694 65),(R (R Z7752 u28 28) u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 Z2816 126),(R Z4305 u90 90)⟩,⟨⟨Z683,(R Z5799 u107 107),Z683,Z683⟩,(R (R Z1950 u46 46) u54 54),Z3018,(R Z4748 u76 76)⟩,⟨⟨(R u84 Z997 84),Z6749,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u44 Z2258 44),Z3570,(R Z4944 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5285,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1358,Z7147,Z1358,Z1358⟩,Z2613,(R Z4042 u76 76)⟩,⟨⟨Z453,(R Z5462 u102 102),Z453,Z453⟩,(R (R Z1764 u100 100) u102 102),Z2862,(R Z4551 u102 102)⟩,⟨⟨(R u71 Z736 71),Z5825,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u36 Z2041 36),(R u121 Z3059 121),(R (R Z4797 u76 76) u90 90)⟩,⟨⟨Z1056,Z6786,Z1056,Z1056⟩,(R Z2345 u125 125),Z3712,Z4963⟩⟩,⟨⟨⟨Z268,(R Z5320 u90 90),Z268,Z268⟩,⟨(R u93 Z1487 93),Z7273,(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2667,Z4112⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z5712 u102 102),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,(R u44 (R u36 Z1826 36) 44),Z2888,Z4635⟩,⟨⟨Z799,Z5858,Z799,Z799⟩,(R u121 Z2115 121),Z3255,(R (R Z4872 u76 76) u107 107)⟩,⟨⟨Z1109,(R Z6842 u28 28),Z1109,Z1109⟩,Z2430,Z3787,Z5020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5046,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1172 71),Z6896,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2504 u128 128),Z3859⟩,⟨⟨(R u71 Z331 71),(R Z5380 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u93 Z1595 93),(R Z7641 u116 116),(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2758,Z4248⟩,⟨⟨(R u93 Z644 93),Z5770,(R u93 Z644 93),(R u93 Z644 93)⟩,(R Z1919 u102 102),(R u121 Z2952 121),Z4719⟩,⟨⟨Z897,Z6723,Z897,Z897⟩,(R u44 Z2246 44),Z3500,Z4929⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5206 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u96 (R u84 Z1225 84) 96),Z7045,(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,(R u121 Z2551 121),(R Z3974 u76 76)⟩,⟨⟨(R u71 Z370 71),(R Z5402 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u65 Z1704 65),(R (R Z7766 u28 28) u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2827,(R Z4335 u107 107)⟩,⟨⟨Z693,(R Z5806 u107 107),Z693,Z693⟩,(R u7 Z1995 7),(R u57 Z3022 57),(R Z4777 u76 76)⟩,⟨⟨(R u84 Z1008 84),Z6756,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u44 (R u36 Z2262 36) 44),Z3620,(R Z4948 u90 90)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z5290,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1370,(R Z7161 u116 116),Z1370,Z1370⟩,Z2632,Z4056⟩,⟨⟨Z484,(R Z5479 u107 107),Z484,Z484⟩,(R (R Z1813 u100 100) u107 107),Z2866,Z4575⟩,⟨⟨(R u71 Z745 71),Z5833,(R u71 Z745 71),(R u71 Z745 71)⟩,Z2064,(R (R Z3119 u116 116) u128 128),(R (R Z4857 u76 76) u102 102)⟩,⟨⟨Z1077,Z6806,Z1077,Z1077⟩,(R u126 Z2380 126),Z3737,(R Z5005 u102 102)⟩⟩,⟨⟨⟨(R Z295 u102 102),(R (R Z5363 u90 90) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z7285 u116 116),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,(R u36 Z2672 36),(R Z4189 u90 90)⟩,⟨⟨(R u44 Z550 44),(R Z5726 u102 102),(R u44 Z550 44),(R u44 Z550 44)⟩,(R u36 Z1831 36),(R (R Z2902 u54 54) u64 64),Z4651⟩,⟨⟨(R u1 Z814 1),Z5864,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u121 Z2128 121),(R (R Z3259 u125 125) u128 128),(R Z4877 u76 76)⟩,⟨⟨Z1121,Z6858,Z1121,Z1121⟩,Z2441,Z3803,(R Z5027 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5054,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1203 u20 20) u32 32),Z6938,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,(R u57 Z2509 57),Z3863⟩,⟨⟨(R u7 Z338 7),(R (R Z5386 u90 90) u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u96 Z1649 96),(R Z7692 u28 28),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R Z2769 u125 125),(R (R Z4279 u90 90) u107 107)⟩,⟨⟨Z657,Z5781,Z657,Z657⟩,Z1923,(R u121 Z2957 121),Z4732⟩,⟨⟨Z909,Z6735,Z909,Z909⟩,(R u44 (R u36 Z2250 36) 44),Z3528,Z4933⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5220,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u57 Z1239 57),Z7075,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2585 u54 54) u58 58),(R (R Z3988 u76 76) u90 90)⟩,⟨⟨(R u65 Z427 65),(R Z5406 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1729,(R Z7801 u116 116),Z1729,Z1729⟩,Z2853,(R (R Z4519 u102 102) u107 107)⟩,⟨⟨(R Z702 u94 94),(R Z5811 u107 107),(R Z702 u94 94),(R Z702 u94 94)⟩,(R u71 Z2013 71),(R u57 Z3032 57),(R (R (R Z4788 u76 76) u90 90) u102 102)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z6761,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R (R Z2319 u46 46) u61 61),Z3671,(R Z4955 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5304,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1389,(R Z7238 u28 28),Z1389,Z1389⟩,Z2651,Z4084⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5492,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,(R Z1817 u107 107),Z2873,(R Z4604 u107 107)⟩,⟨⟨(R u71 Z751 71),Z5845,(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R Z2079 u100 100) u102 102),(R u126 Z3205 126),(R Z4863 u76 76)⟩,⟨⟨(R u30 Z1084 30),Z6812,(R u30 Z1084 30),(R u30 Z1084 30)⟩,(R u126 Z2393 126),Z3763,(R Z5009 u102 102)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z5367 u90 90) u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1553,Z7337,Z1553,Z1553⟩,(R u36 Z2680 36),Z4196⟩,⟨⟨Z557,(R Z5736 u102 102),Z557,Z557⟩,(R u44 (R u36 Z1835 36) 44),(R (R Z2926 u116 116) u128 128),Z4667⟩,⟨⟨(R u65 Z843 65),Z5869,(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z2183 u108 108),Z3333,(R Z4887 u76 76)⟩,⟨⟨(R Z1127 u94 94),Z6864,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R Z2453 u107 107),Z3826,Z5033⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5198 u90 90),Z35,Z35⟩,⟨(R u96 (R u84 Z1213 84) 96),(R Z6994 u28 28),(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,(R u57 Z2518 57),Z3875⟩,⟨⟨(R u71 Z361 71),(R Z5391 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z7741 u28 28),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,(R u126 Z2803 126),(R Z4291 u90 90)⟩,⟨⟨(R Z674 u46 46),(R Z5793 u107 107),(R Z674 u46 46),(R Z674 u46 46)⟩,Z1937,(R (R u121 Z2964 121) u125 125),(R (R Z4742 u76 76) u107 107)⟩,⟨⟨Z943,Z6742,Z943,Z943⟩,(R u44 Z2254 44),Z3563,(R Z4937 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5275,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u30 Z1293 30),(R (R Z7135 u28 28) u116 116),(R u30 Z1293 30),(R u30 Z1293 30)⟩,(R Z2608 u116 116),(R Z4022 u76 76)⟩,⟨⟨Z436,(R Z5413 u90 90),Z436,Z436⟩,⟨(R (R Z1760 u100 100) u102 102),Z7847,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,Z2857,(R Z4539 u102 102)⟩,⟨⟨(R u7 Z714 7),Z5818,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u71 Z2021 71),(R u121 Z3046 121),(R (R Z4792 u76 76) u90 90)⟩,⟨⟨Z1023,Z6771,Z1023,Z1023⟩,Z2336,Z3677,Z4959⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5312,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u96 Z1427 96),(R (R Z7255 u28 28) u116 116),(R u96 Z1427 96),(R u96 Z1427 96)⟩,(R Z2661 u116 116),Z4096⟩,⟨⟨Z503,Z5506,Z503,Z503⟩,(R u36 Z1822 36),Z2877,(R Z4615 u107 107)⟩,⟨⟨(R u96 Z787 96),Z5852,(R u96 Z787 96),(R u96 Z787 96)⟩,(R u57 Z2086 57),(R (R Z3232 u61 61) u64 64),(R (R Z4868 u76 76) u107 107)⟩,⟨⟨(R Z1099 u54 54),Z6826,(R Z1099 u54 54),(R Z1099 u54 54)⟩,Z2407,Z3780,Z5016⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5372 u90 90) u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u96 (R u93 Z1581 93) 96),(R (R Z7529 u28 28) u116 116),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,Z2735,(R Z4220 u107 107)⟩,⟨⟨Z599,(R Z5754 u107 107),Z599,Z599⟩,Z1871,(R u57 Z2939 57),Z4688⟩,⟨⟨(R u65 Z851 65),Z6038,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u44 Z2190 44),Z3353,(R Z4899 u76 76)⟩,⟨⟨(R u7 Z1141 7),Z6869,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u44 Z2472 44),Z3830,Z5038⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18160 ok18160)
