import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s32371 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 702645108646051864) (lf 57349) (lf 57349)) (node (lf 810742502000967812) (lf 8855355984270085161004) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 52232775721031) (lf 1130517866014703642) (lf 52232775721031) (lf 52232775721031)) (node (lf 1859763) (lf 972870983906541610) (lf 1859763) (lf 1859763))) (node (node (lf 1155085) (lf 8412724187497681911832) (lf 1155085) (lf 1155085)) (node (lf 12148170899) (lf 1080976068271767610) (lf 12148170899) (lf 12148170899)) (node (lf 6241869853) (lf 7453115184498247565320) (lf 6241869853) (lf 6241869853)) (lf 3514795)) (node (node (lf 29139004497941) (lf 8043735265026314502172) (lf 29139004497941) (lf 29139004497941)) (node (lf 125908377247941) (lf 8412697198885266473044) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108474425509) (lf 765688907164893196) (lf 128108474425509) (lf 128108474425509)) (lf 3350935)) (node (node (lf 1269787) (lf 119860458373196) (lf 1269787) (lf 1269787)) (node (lf 6375989323) (lf 1117018059967381604) (lf 6375989323) (lf 6375989323)) (node (lf 16175177957) (lf 8781695096670051434518) (lf 16175177957) (lf 16175177957)) (lf 3408249))) (node (node (node (lf 1204359) (lf 123155503644696) (lf 1204359) (lf 1204359)) (node (lf 58827831894059) (lf 9150593961442522431532) (lf 58827831894059) (lf 58827831894059)) (node (lf 1108007568621101206) (lf 1130525563267301412) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 974935) (lf 936856480001867844) (lf 974935) (lf 974935))) (node (node (lf 918828892453707908) (lf 116558702215196) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12013854871) (lf 1080987063388209210) (lf 12013854871) (lf 12013854871)) (node (lf 123710025195735) (lf 972852292208558088) (lf 123710025195735) (lf 123710025195735)) (lf 3293455)) (node (node (lf 117110136316053) (lf 9150566931048665137180) (lf 117110136316053) (lf 117110136316053)) (node (lf 14564335753) (lf 9150666041026793046100) (lf 14564335753) (lf 14564335753)) (node (lf 56631493189671) (lf 7674521155976508391444) (lf 56631493189671) (lf 56631493189671)) (lf 3178833)) (node (node (lf 18143888236565) (lf 125358687682646) (lf 18143888236565) (lf 18143888236565)) (node (lf 12396716465226540220432) (lf 1130514566271811592) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16108085478) (lf 7674728324857902694426) (lf 16108085478) (lf 16108085478)) (lf 3408255))) (node (node (node (lf 4630814725) (lf 810731499703140376) (lf 4630814725) (lf 4630814725)) (node (lf 97318390292645) (lf 7822338320538517733428) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311441764505) (lf 1130531061228175402) (lf 119311441764505) (lf 119311441764505)) (node (lf 1121531563521933528) (lf 999913472794427462) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 3288473613) (lf 774704904928591900) (lf 3288473613) (lf 3288473613)) (node (lf 4094124061) (lf 8265105227498765598796) (lf 4094124061) (lf 4094124061)) (node (lf 12986944727638820388896) (lf 666609712812425228) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3195173)) (node (node (lf 10256777031044749778950) (lf 116559775957036) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 113813212455107) (lf 1035945569153761366) (lf 113813212455107) (lf 113813212455107)) (node (lf 1108016365720846502) (lf 8559982887014198624278) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3490139)) (node (node (lf 2080595991) (lf 126459138850916) (lf 2080595991) (lf 2080595991)) (node (lf 16174948497) (lf 1130500272888872972) (lf 16174948497) (lf 16174948497)) (node (lf 132507192107241) (lf 96761721258016) (lf 132507192107241) (lf 132507192107241)) (lf 12080701492))) (node (node (node (lf 1122439) (lf 9150503878454858579992) (lf 1122439) (lf 1122439)) (node (lf 7449468971) (lf 9150539922645040398388) (lf 7449468971) (lf 7449468971)) (node (lf 51133398212635) (lf 1130522267282505802) (lf 51133398212635) (lf 51133398212635)) (node (lf 25636487262) (lf 8781650092559614853200) (lf 25636487262) (lf 25636487262))) (node (node (lf 1543675923) (lf 1008892084880883740) (lf 1543675923) (lf 1543675923)) (node (lf 15235375299) (lf 8855464088253328293964) (lf 15235375299) (lf 15235375299)) (node (lf 15369789635) (lf 7453160222693544607756) (lf 15369789635) (lf 15369789635)) (lf 3244337)) (node (node (lf 1677893641) (lf 126455917625396) (lf 1677893641) (lf 1677893641)) (node (lf 100344827939107644646129676) (lf 1080983764853407834) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 59930564976683) (lf 7969876227838769135638) (lf 59930564976683) (lf 59930564976683)) (lf 3391851)) (node (node (lf 11476983971) (lf 810742498040643628) (lf 11476983971) (lf 11476983971)) (node (lf 48933972254741) (lf 137998775877654) (lf 48933972254741) (lf 48933972254741)) (node (lf 811091) (lf 999917870841004064) (lf 811091) (lf 811091)) (lf 963869285364187188)))) (node (node (node (node (lf 548869) (lf 8264843990133075312664) (lf 548869) (lf 548869)) (node (lf 8412526040113556504708) (lf 8412670155297269645356) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 47834326425623) (lf 137999715434528) (lf 47834326425623) (lf 47834326425623)) (node (lf 958565) (lf 8781650071668893925418) (lf 958565) (lf 958565))) (node (node (lf 81000834017446539126980612) (lf 9150593950447406153752) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3557187605) (lf 116555346772026) (lf 3557187605) (lf 3557187605)) (node (lf 6241820749) (lf 7674512142180183867400) (lf 6241820749) (lf 6241820749)) (lf 3260681)) (node (node (lf 46732801122309) (lf 954848890023739420) (lf 46732801122309) (lf 46732801122309)) (node (lf 12027664488512300269574) (lf 1008922871877861460) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 128108474179749) (lf 1044912086343794700) (lf 128108474179749) (lf 128108474179749)) (lf 3162439)) (node (node (lf 50029859659795) (lf 13691076684) (lf 50029859659795) (lf 50029859659795)) (node (lf 7449862223) (lf 9150666050922397696102) (lf 7449862223) (lf 7449862223)) (node (lf 15906676909) (lf 999883785980084250) (lf 15906676909) (lf 15906676909)) (lf 3506553))) (node (node (node (lf 1597587) (lf 131951596797976) (lf 1597587) (lf 1597587)) (node (lf 11544125602) (lf 9150620983040286703660) (lf 11544125602) (lf 11544125602)) (node (lf 66526426882133) (lf 1130500274633703462) (lf 66526426882133) (lf 66526426882133)) (node (lf 2040055) (lf 8191291225207982391364) (lf 2040055) (lf 2040055))) (node (node (lf 385035) (lf 125354795368476) (lf 385035) (lf 385035)) (node (lf 16577257623) (lf 1117018059967332410) (lf 16577257623) (lf 16577257623)) (node (lf 123160269373654) (lf 7674728314962298044424) (lf 123160269373654) (lf 123160269373654)) (lf 3227927)) (node (node (lf 117110136283269) (lf 8855446047466539712540) (lf 117110136283269) (lf 117110136283269)) (node (lf 118761216049288) (lf 981902373625217110) (lf 118761216049288) (lf 118761216049288)) (node (lf 131407277777123) (lf 972858889278324756) (lf 131407277777123) (lf 131407277777123)) (lf 3342673)) (node (node (lf 33537051025421) (lf 136353804124246) (lf 33537051025421) (lf 33537051025421)) (node (lf 132505178595533) (lf 1130525561388253192) (lf 132505178595533) (lf 132505178595533)) (node (lf 16040902862) (lf 972862187813519386) (lf 16040902862) (lf 16040902862)) (lf 1105931))) (node (node (node (lf 13221568645) (lf 8486313005409049673752) (lf 13221568645) (lf 13221568645)) (node (lf 97318390243469) (lf 8412634130898297126964) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564384921) (lf 1130517867491098672) (lf 14564384921) (lf 14564384921)) (node (lf 892989) (lf 1044953867785797702) (lf 892989) (lf 892989))) (node (node (lf 5435957257) (lf 7822230220953321111580) (lf 5435957257) (lf 5435957257)) (node (lf 11658617006051033448476) (lf 9150548943038434689100) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 140752589668568) (lf 6493920523659648335884) (lf 140752589668568) (lf 140752589668568)) (lf 3227943)) (node (node (lf 14429642899) (lf 125355869110316) (lf 14429642899) (lf 14429642899)) (node (lf 981897982156300482) (lf 9150666042126304673878) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 66528037642343) (lf 936831191234117654) (lf 66528037642343) (lf 66528037642343)) (lf 3408225)) (node (node (lf 53328528777233) (lf 15435907174) (lf 53328528777233) (lf 53328528777233)) (node (lf 6107619411) (lf 1103500665357533196) (lf 6107619411) (lf 6107619411)) (node (lf 132507191877809) (lf 936856480001851424) (lf 132507191877809) (lf 132507191877809)) (lf 14362402902))) (node (node (node (lf 9739988966106397196292) (lf 8412670144302153367576) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11216124826914795126800) (lf 9150548929844295155764) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122610245066955) (lf 1130525566220091472) (lf 122610245066955) (lf 122610245066955)) (lf 17248952545)) (node (node (lf 10403094675) (lf 1080949679992553500) (lf 10403094675) (lf 10403094675)) (node (lf 11953940561512599404548) (lf 9150621000632472748108) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1035953273856082082) (lf 7453178237092054122508) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3391797)) (node (node (lf 5972959257) (lf 13690830906) (lf 5972959257) (lf 5972959257)) (node (lf 130305886822541) (lf 1026943867457142880) (lf 130305886822541) (lf 130305886822541)) (node (lf 13355929156955920744490) (lf 1044917583901933590) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3342703)) (node (node (lf 15235113123) (lf 954857684640153644) (lf 15235113123) (lf 15235113123)) (node (lf 102762974708232082422267924) (lf 1130517865746268182) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056437) (lf 1071984262045827104) (lf 2056437) (lf 2056437)) (lf 1008922873824018516)))) (node (node (node (node (lf 286739) (lf 9150287705672744402968) (lf 286739) (lf 286739)) (node (lf 1324114368157466630) (lf 8265105209906579554348) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 119311441748119) (lf 16844898336) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007269) (lf 999895880608301104) (lf 2007269) (lf 2007269))) (node (node (lf 95118293049477) (lf 1035911484293300248) (lf 95118293049477) (lf 95118293049477)) (node (lf 93091568025196665124454420) (lf 1008923970718318650) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53332690034775) (lf 675614713043927048) (lf 53332690034775) (lf 53332690034775)) (lf 3195149)) (node (node (lf 99516339626131) (lf 8265105201110486532124) (lf 99516339626131) (lf 99516339626131)) (node (lf 98531217821735768159698950) (lf 1026937270387376212) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9003056068993060733092) (lf 8191291194421656813580) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3293511)) (node (node (lf 85232590957989897410068490) (lf 119860995244116) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14966972619) (lf 1130485978969063432) (lf 14966972619) (lf 14966972619)) (node (lf 62129856929895) (lf 7674611231267590848538) (lf 62129856929895) (lf 62129856929895)) (lf 3391869))) (node (node (node (lf 872488965) (lf 7527046284777389129752) (lf 872488965) (lf 872488965)) (node (lf 1400994) (lf 918833285130829876) (lf 1400994) (lf 1400994)) (node (lf 66526426882073) (lf 1130522264866586662) (lf 66526426882073) (lf 66526426882073)) (node (lf 2039929) (lf 8781623064364780814404) (lf 2039929) (lf 2039929))) (node (node (lf 81605370723245044590002182) (lf 136349911810076) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 20938948632) (lf 136347495776314) (lf 20938948632) (lf 20938948632)) (node (lf 1843297) (lf 8781587002582412951560) (lf 1843297) (lf 1843297)) (lf 3277083)) (node (node (lf 7822230218758660702340) (lf 1035913683316555804) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1044953874766004360) (lf 8486511197877514797142) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 135805324288167) (lf 8191237155624174780436) (lf 135805324288167) (lf 135805324288167)) (lf 3490133)) (node (node (lf 86322065875085) (lf 14630600794) (lf 86322065875085) (lf 86322065875085)) (node (lf 15101206733) (lf 1103463281961631756) (lf 15101206733) (lf 15101206733)) (node (lf 62129856913457) (lf 7969930273233320935450) (lf 62129856913457) (lf 62129856913457)) (lf 1035911486239457304))) (node (node (node (lf 11074183301) (lf 954846689523875864) (lf 11074183301) (lf 11074183301)) (node (lf 1062946280693907620) (lf 9150503893848021368884) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16711885013) (lf 1130534361507938372) (lf 16711885013) (lf 16711885013)) (node (lf 2056429) (lf 8191291228506517274698) (lf 2056429) (lf 2056429))) (node (node (lf 9731940489) (lf 8412526031313100505116) (lf 9731940489) (lf 9731940489)) (node (lf 4765294659) (lf 8855419052257054507084) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 7674512144379207122956) (lf 6913040483) (lf 6913040483)) (lf 3162411)) (node (node (lf 1677910037) (lf 136350985551916) (lf 1677910037) (lf 1677910037)) (node (lf 119860459299010) (lf 8855446081551400173658) (lf 119860459299010) (lf 119860459299010)) (node (lf 136904835916005) (lf 1071939182068498454) (lf 136904835916005) (lf 136904835916005)) (lf 3375461)) (node (node (lf 1335331) (lf 16643981418) (lf 1335331) (lf 1335331)) (node (lf 14295916691) (lf 1130485979774369812) (lf 14295916691) (lf 14295916691)) (node (lf 9445818464107210014928) (lf 118753161953312) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 15435874315))) (node (node (node (lf 1188963496839159814) (lf 8043744270026546003992) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 16174686381) (lf 8486511179185817124916) (lf 16174686381) (lf 16174686381)) (node (lf 1126021967331868874) (lf 1130531064315183192) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3187075)) (node (node (lf 12013723795) (lf 8043699236229295472668) (lf 12013723795) (lf 12013723795)) (node (lf 117111747289283) (lf 8043744303011894837332) (lf 117111747289283) (lf 117111747289283)) (node (lf 59930430971973) (lf 882782497342226444) (lf 59930430971973) (lf 59930430971973)) (lf 3178809)) (node (node (lf 119307280507017) (lf 15033172026) (lf 119307280507017) (lf 119307280507017)) (node (lf 1062962225558880396) (lf 8855473106447699329120) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7315742797) (lf 7969930271034297679894) (lf 7315742797) (lf 7315742797)) (lf 3457393)) (node (node (lf 10773348923200854310916) (lf 94565114003500) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117112149942421) (lf 1130534358420930582) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056439) (lf 8781559997477323096102) (lf 2056439) (lf 2056439)) (lf 1008923970718318603)))) (node (node (node (node (lf 1106053) (lf 112160387203096) (lf 1106053) (lf 1106053)) (node (lf 126455045701766) (lf 8855419034664868462636) (lf 126455045701766) (lf 126455045701766)) (node (lf 1108007568621101266) (lf 138004279394336) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 991351) (lf 8191327243009885143088) (lf 991351) (lf 991351))) (node (node (lf 774704907479523460) (lf 94568469331996) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1098977826827436180) (lf 1008926169741606970) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510338127) (lf 7969669054559328321544) (lf 6510338127) (lf 6510338127)) (lf 3162383)) (node (node (lf 99516339658901) (lf 8412697168098940895260) (lf 99516339658901) (lf 99516339658901)) (node (lf 15638143173) (lf 8855473099850629562452) (lf 15638143173) (lf 15638143173)) (node (lf 61029942616163) (lf 8560262104693537964044) (lf 61029942616163) (lf 61029942616163)) (lf 3342667)) (node (node (lf 14631010459) (lf 14227947604) (lf 14631010459) (lf 14631010459)) (node (lf 1712209) (lf 1130494775062216712) (lf 1712209) (lf 1712209)) (node (lf 7449960551) (lf 792718201510559770) (lf 7449960551) (lf 7449960551)) (lf 3506557))) (node (node (node (lf 1409392645) (lf 8264916047727113371672) (lf 1409392645) (lf 1409392645)) (node (lf 24741897609229) (lf 1035926877187293236) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526963769369) (lf 138000118366250) (lf 66526963769369) (lf 66526963769369)) (node (lf 13872496543863466164312) (lf 999910174259494982) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 13825605766) (lf 8043555121041219354652) (lf 13825605766) (lf 13825605766)) (node (lf 1414163272303001626) (lf 954875278302806092) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 53332287299617) (lf 8781650052977196253192) (lf 53332287299617) (lf 53332287299617)) (lf 3211553)) (node (node (lf 47830836387863) (lf 1116978477548781596) (lf 47830836387863) (lf 47830836387863)) (node (lf 58829979639883) (lf 8486529212276024311894) (lf 58829979639883) (lf 58829979639883)) (node (lf 9076870068535266394278) (lf 8191327227616722354196) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359067)) (node (node (lf 10537304204) (lf 126458870415456) (lf 10537304204) (lf 10537304204)) (node (lf 123709085556881) (lf 137998104789004) (lf 123709085556881) (lf 123709085556881)) (node (lf 13577312605488510992464) (lf 8191327230915257237530) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 954848891969896476))) (node (node (node (lf 73735) (lf 1080947480969297944) (lf 73735) (lf 73735)) (node (lf 3288719403) (lf 8412670159695316156468) (lf 3288719403) (lf 3288719403)) (node (lf 136904298930329) (lf 138003608223814) (lf 136904298930329) (lf 136904298930329)) (node (lf 140754267570412) (lf 8781695125257353756746) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 14026940553) (lf 9150395794262824747036) (lf 14026940553) (lf 14026940553)) (node (lf 13624713411) (lf 1008918473831350348) (lf 13624713411) (lf 13624713411)) (node (lf 7181492323) (lf 8781316788803793485836) (lf 7181492323) (lf 7181492323)) (lf 3391789)) (node (node (lf 1677910025) (lf 117659824472116) (lf 1677910025) (lf 1677910025)) (node (lf 44535388921869) (lf 9150612001129799385178) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175145189) (lf 8560081966206000955414) (lf 16175145189) (lf 16175145189)) (lf 3506533)) (node (node (lf 11208532131) (lf 7896017206044386557996) (lf 11208532131) (lf 11208532131)) (node (lf 14698569923) (lf 1130496974890811412) (lf 14698569923) (lf 14698569923)) (node (lf 9445818464106941382832) (lf 1071967769371164704) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 16107044875))) (node (node (node (lf 106507) (lf 8855401009271242670104) (lf 106507) (lf 106507)) (node (lf 3959857203) (lf 8855473082258443518004) (lf 3959857203) (lf 3959857203)) (node (lf 9224371956382669815962) (lf 1130534363252768862) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3285391)) (node (node (lf 7748434236364146507923) (lf 918820093004709916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13758931077) (lf 963886875604074580) (lf 13758931077) (lf 13758931077)) (node (lf 107598678058756990325784612) (lf 999876089398689804) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3391803)) (node (node (lf 118757524684948) (lf 16107044922) (lf 118757524684948) (lf 118757524684948)) (node (lf 5436465223) (lf 9150666047623862812768) (lf 5436465223) (lf 5436465223)) (node (lf 7584194605) (lf 8191327228716233981974) (lf 7584194605) (lf 7584194605)) (lf 3391859)) (node (node (lf 99517413499013) (lf 7896125292435443646508) (lf 99517413499013) (lf 99517413499013)) (node (lf 9002984002601856041108) (lf 1130496975293464602) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056419) (lf 8781695105466144456742) (lf 2056419) (lf 2056419)) (lf 1117018059967332363))))) (node (node (node (node (node (lf 90117) (lf 7526974227183351070744) (lf 90117) (lf 90117)) (node (lf 1026919682631049378) (lf 9150503889449974857772) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 52232775720983) (lf 1130522264061280282) (lf 52232775720983) (lf 52232775720983)) (node (lf 1728691) (lf 1071950177185087530) (lf 1728691) (lf 1728691))) (node (node (lf 42334217805837) (lf 8486511163792654336024) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466531) (lf 963886874261880890) (lf 1466531) (lf 1466531)) (node (lf 6510321749) (lf 7674476113383164837896) (lf 6510321749) (lf 6510321749)) (lf 3178761)) (node (node (lf 46731190542357) (lf 8265096193911231774748) (lf 46731190542357) (lf 46731190542357)) (node (lf 117111747289221) (lf 9150566961834990714964) (lf 117111747289221) (lf 117111747289221)) (node (lf 130307497681061) (lf 7453250294686092181516) (lf 130307497681061) (lf 130307497681061)) (lf 3547567)) (node (node (lf 50029859676187) (lf 123158993305676) (lf 50029859676187) (lf 50029859676187)) (node (lf 7449731147) (lf 9150666049822886068324) (lf 7449731147) (lf 7449731147)) (node (lf 16175177933) (lf 738675003700281370) (lf 16175177933) (lf 16175177933)) (lf 3424633))) (node (node (node (lf 1335431) (lf 125354526933016) (lf 1335431) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 1026915280154820652) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1108007568553951382) (lf 1103509463061299236) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986798679) (lf 1071964470836248644) (lf 7986798679) (lf 7986798679))) (node (node (lf 253969) (lf 117658213859356) (lf 253969) (lf 253969)) (node (lf 1368215) (lf 1117015860944044090) (lf 1368215) (lf 1368215)) (node (lf 123710025195727) (lf 999873890375434248) (lf 123710025195727) (lf 123710025195727)) (lf 3326223)) (node (node (lf 99516339626117) (lf 8412724189696705167388) (lf 99516339626117) (lf 99516339626117)) (node (lf 15638077577) (lf 8265123247394833252438) (lf 15638077577) (lf 15638077577)) (node (lf 65428391780423) (lf 8191029990041315360788) (lf 65428391780423) (lf 65428391780423)) (lf 3211601)) (node (node (lf 18143888236557) (lf 126458199326806) (lf 18143888236557) (lf 18143888236557)) (node (lf 101553901350691461298487312) (lf 1130517864806744072) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 131957436235982) (lf 8781532969282489057306) (lf 131957436235982) (lf 131957436235982)) (lf 3441023))) (node (node (node (lf 9463472261) (lf 7896017195049270280216) (lf 9463472261) (lf 9463472261)) (node (lf 97318390292621) (lf 7896125296833490157620) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101272279) (lf 1130534359763107882) (lf 15101272279) (lf 15101272279)) (node (lf 1153058410180968664) (lf 1044949469739221062) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 5435957261) (lf 8855211860285916020764) (lf 5435957261) (lf 5435957261)) (node (lf 4094074925) (lf 8412679180088710447180) (lf 4094074925) (lf 4094074925)) (node (lf 123710025179345) (lf 6051198665889813790732) (lf 123710025179345) (lf 123710025179345)) (lf 3309861)) (node (node (lf 10256777031044682629126) (lf 117659287601196) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 120410416455883) (lf 9150621006130030886998) (lf 120410416455883) (lf 120410416455883)) (node (lf 1908841) (lf 8781343815899115896854) (lf 1908841) (lf 1908841)) (lf 3277151)) (node (node (lf 6375596059) (lf 15301689444) (lf 6375596059) (lf 6375596059)) (node (lf 1728595) (lf 137998105100300) (lf 1728595) (lf 1728595)) (node (lf 132507192107185) (lf 1044931877552914464) (lf 132507192107185) (lf 132507192107185)) (lf 1105978))) (node (node (node (lf 1237127) (lf 7896161310237346398232) (lf 1237127) (lf 1237127)) (node (lf 7449468967) (lf 8043744285419708792884) (lf 7449468967) (lf 7449468967)) (node (lf 52232909840411) (lf 1130525565817438282) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249018097) (lf 8560289168072744091736) (lf 17249018097) (lf 17249018097))) (node (node (lf 1812111379) (lf 1026906483658801180) (lf 1812111379) (lf 1812111379)) (node (lf 1017928978064244931) (lf 9150611993433217990732) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 15369789603) (lf 7674521151578461880332) (lf 15369789603) (lf 15369789603)) (lf 3309873)) (node (node (lf 5972893717) (lf 12080463924) (lf 5972893717) (lf 5972893717)) (node (lf 114912724082885) (lf 1117012562409242714) (lf 114912724082885) (lf 114912724082885)) (node (lf 61030076604459) (lf 909809593067552790) (lf 61030076604459) (lf 61030076604459)) (lf 3441003)) (node (node (lf 12013854883) (lf 8855247897879028072492) (lf 12013854883) (lf 12013854883)) (node (lf 51132995510293) (lf 1130496975025029142) (lf 51132995510293) (lf 51132995510293)) (node (lf 811059) (lf 1044953867785797664) (lf 811059) (lf 811059)) (lf 116557292929082)))) (node (node (node (node (lf 155659) (lf 8412417942723020161048) (lf 155659) (lf 155659)) (node (lf 1026919682631049348) (lf 954857686116761644) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 52232641372183) (lf 137999849668640) (lf 52232641372183) (lf 52232641372183)) (node (lf 958549) (lf 8781695107665167712298) (lf 958549) (lf 958549))) (node (node (lf 95118293082253) (lf 8486529178191163850776) (lf 95118293082253) (lf 95118293082253)) (node (lf 4094074917) (lf 1080980466318344250) (lf 4094074917) (lf 4094074917)) (node (lf 6241820701) (lf 7969660047360073564168) (lf 6241820701) (lf 6241820701)) (lf 3293449)) (node (node (lf 86321931657363) (lf 8855392004271011168284) (lf 86321931657363) (lf 86321931657363)) (node (lf 12027736546106338197510) (lf 8855446078252865290324) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 130307497435301) (lf 1071933684510670860) (lf 130307497435301) (lf 130307497435301)) (lf 3211591)) (node (node (lf 50031738740763) (lf 131955086458956) (lf 50031738740763) (lf 50031738740763)) (node (lf 14027448523) (lf 1117024657037197418) (lf 14027448523) (lf 14027448523)) (node (lf 15906480301) (lf 1044919782924877850) (lf 15906480301) (lf 15906480301)) (lf 3187075))) (node (node (node (lf 1597603) (lf 136349643374616) (lf 1597603) (lf 1597603)) (node (lf 11544125602) (lf 1080958476085968940) (lf 11544125602) (lf 11544125602)) (node (lf 48934106603545) (lf 137999849930790) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577781975) (lf 8781587035567761784900) (lf 16577781975) (lf 16577781975))) (node (node (lf 385055) (lf 126454307012636) (lf 385055) (lf 385055)) (node (lf 135251876954262) (lf 126450951569466) (lf 135251876954262) (lf 135251876954262)) (node (lf 123160269373646) (lf 999873890375745544) (lf 123160269373646) (lf 123160269373646)) (lf 3277079)) (node (node (lf 6641530511650192507012) (lf 9150593952646429409308) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 127557309071496) (lf 8855419057754612645974) (lf 127557309071496) (lf 127557309071496)) (node (lf 128108608643239) (lf 1044916484389994516) (lf 128108608643239) (lf 128108608643239)) (lf 3375445)) (node (node (lf 18143888187405) (lf 123159932829786) (lf 18143888187405) (lf 18143888187405)) (node (lf 15101206735) (lf 1130531058946473992) (lf 15101206735) (lf 15101206735)) (node (lf 1974385) (lf 1044919782925189146) (lf 1974385) (lf 1974385)) (lf 10201653272))) (node (node (node (lf 10000375941) (lf 8855247886883911794712) (lf 10000375941) (lf 10000375941)) (node (lf 130304007577765) (lf 8486421107193269551156) (lf 130304007577765) (lf 130304007577765)) (node (lf 136903762043033) (lf 1130525564072607792) (lf 136903762043033) (lf 136903762043033)) (node (lf 761917) (lf 1071975465952673862) (lf 761917) (lf 761917))) (node (node (lf 3288604689) (lf 7896017197248293535772) (lf 3288604689) (lf 3288604689)) (node (lf 2105521) (lf 8265123241897275113548) (lf 2105521) (lf 2105521)) (node (lf 140752589668560) (lf 7231790286609372577804) (lf 140752589668560) (lf 140752589668560)) (lf 3260711)) (node (node (lf 963853893275631750) (lf 126455380754476) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 981897982156300482) (lf 8412724223781565628506) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 66528037642341) (lf 972859988789952534) (lf 66528037642341) (lf 66528037642341)) (lf 3440993)) (node (node (lf 10625473221738958618640) (lf 131956831289446) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14430150867) (lf 1130522263121756172) (lf 14430150867) (lf 14430150867)) (node (lf 132507057856689) (lf 972885277557686304) (lf 132507057856689) (lf 132507057856689)) (lf 15033491552))) (node (node (node (lf 9739988966106397196292) (lf 8486457120597125791768) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11216124826914795126800) (lf 8265123228703135580212) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122610245066907) (lf 1130531063778312272) (lf 122610245066907) (lf 122610245066907)) (lf 2105585)) (node (node (lf 12013707411) (lf 1116978477548388380) (lf 12013707411) (lf 12013707411)) (node (lf 13758931139) (lf 1080976068272013388) (lf 13758931139) (lf 13758931139)) (node (lf 1876069) (lf 7674539165976971395084) (lf 1876069) (lf 1876069)) (lf 3424565)) (node (node (lf 5972893705) (lf 14227767354) (lf 5972893705) (lf 5972893705)) (node (lf 1062963875027697860) (lf 8855464099248444571744) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1941613) (lf 7674755344256643710998) (lf 1941613) (lf 1941613)) (lf 3375473)) (node (node (lf 8338730055520019054755) (lf 1008900880973905964) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 102762974726246480931749908) (lf 1130522263792844822) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007267) (lf 8191327236412815376420) (lf 2007267) (lf 2007267)) (lf 1117009264881107028)))) (node (node (node (node (lf 548883) (lf 94568200896536) (lf 548883) (lf 548883)) (node (lf 1324114368627269638) (lf 8412679162496524402732) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 122610110881943) (lf 138002265882656) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007253) (lf 1071953475719970864) (lf 2007253) (lf 2007253))) (node (node (lf 112710479093893) (lf 9150620972045170425880) (lf 112710479093893) (lf 112710479093893)) (node (lf 99517816152213) (lf 1026938369496236090) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510338139) (lf 6051207670890045292552) (lf 6510338139) (lf 6510338139)) (lf 3244301)) (node (node (lf 117108525670547) (lf 963856089278496796) (lf 117108525670547) (lf 117108525670547)) (node (lf 14564335813) (lf 8855464092651374805076) (lf 14564335813) (lf 14564335813)) (node (lf 9003074083391570215076) (lf 8560226075896518934540) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3342663)) (node (node (lf 120407060603027) (lf 123159530176596) (lf 120407060603027) (lf 120407060603027)) (node (lf 16040714443) (lf 1130488177992351752) (lf 16040714443) (lf 16040714443)) (node (lf 7584211051) (lf 7969759136447480545306) (lf 7584211051) (lf 7584211051)) (lf 3416479))) (node (node (node (lf 1409359877) (lf 7822194189957278826520) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 963869282075623476) (lf 1417261) (lf 1417261)) (node (lf 66526963769429) (lf 1130525563401519142) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121147497) (lf 8781650085962545086532) (lf 8121147497) (lf 8121147497))) (node (node (lf 1187975) (lf 7527046286976412385308) (lf 1187975) (lf 1187975)) (node (lf 33539064422427) (lf 8043735291414593568844) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332690018385) (lf 8191327221019652587528) (lf 53332690018385) (lf 53332690018385)) (lf 3440925)) (node (node (lf 7822230220957683957892) (lf 8855473069064303984668) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1663051) (lf 1008923971389489238) (lf 1663051) (lf 1663051)) (node (lf 131407143526567) (lf 999880487445512212) (lf 131407143526567) (lf 131407143526567)) (lf 3359063)) (node (node (lf 86321998758028) (lf 131956025983066) (lf 86321998758028) (lf 86321998758028)) (node (lf 16174948557) (lf 1130484879725854732) (lf 16174948557) (lf 16174948557)) (node (lf 62129856716849) (lf 8191291202118238208026) (lf 62129856716849) (lf 62129856716849)) (lf 1080947482513244184))) (node (node (node (lf 13221666949) (lf 963853888912834584) (lf 13221666949) (lf 13221666949)) (node (lf 1062946280693907596) (lf 7896161325630509187124) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14564368537) (lf 138002265882694) (lf 14564368537) (lf 14564368537)) (node (lf 2105589) (lf 8781587038866296668234) (lf 2105589) (lf 2105589))) (node (node (lf 11879456909) (lf 8486313007608072929308) (lf 11879456909) (lf 11879456909)) (node (lf 5033730115) (lf 9150566957436944203852) (lf 5033730115) (lf 5033730115)) (node (lf 7181475939) (lf 7969660049559096819724) (lf 7181475939) (lf 7181475939)) (lf 3195179)) (node (node (lf 18143619768329) (lf 12080070708) (lf 18143619768329) (lf 18143619768329)) (node (lf 119860593516738) (lf 9150593986731289870426) (lf 119860593516738) (lf 119860593516738)) (node (lf 15638257893) (lf 8560054944608236683286) (lf 15638257893) (lf 15638257893)) (lf 3391845)) (node (node (lf 2617548835) (lf 136355548954736) (lf 2617548835) (lf 2617548835)) (node (lf 14698602707) (lf 1130488178797658132) (lf 14698602707) (lf 14698602707)) (node (lf 9445818464107210014896) (lf 127550328717344) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 868359))) (node (node (node (lf 10268778629) (lf 8265105198911463276568) (lf 10268778629) (lf 10268778629)) (node (lf 132503030833297) (lf 8855446060660679245876) (lf 132503030833297) (lf 132503030833297)) (node (lf 1126021967331868826) (lf 1071975466422616152) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3195139)) (node (node (lf 14161207443) (lf 8265060165114212745244) (lf 14161207443) (lf 14161207443)) (node (lf 125908377182403) (lf 8265105231896812109908) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731139018789) (lf 909804095509102604) (lf 57731139018789) (lf 57731139018789)) (lf 3211577)) (node (node (lf 119307280490633) (lf 15301640250) (lf 119307280490633) (lf 119307280490633)) (node (lf 1062963875027648652) (lf 9150621011627589025888) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7315742765) (lf 8191291199919214952470) (lf 7315742765) (lf 7315742765)) (lf 3482023)) (node (node (lf 99517413499043) (lf 1080958476085575724) (lf 99517413499043) (lf 99517413499043)) (node (lf 119311307415701) (lf 137999044313114) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023651) (lf 8191327237512327004198) (lf 2023651) (lf 2023651)) (lf 1117010364392734806)))) (node (node (node (node (lf 1204357) (lf 116558433779736) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 8412724198492798189612) (lf 1400875) (lf 1400875)) (node (lf 999917878962176150) (lf 138004682096672) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 8121147495) (lf 8560262124484747264048) (lf 8121147495) (lf 8121147495))) (node (node (lf 918820095555379332) (lf 98966515908636) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 134152566636692) (lf 1117012562409111610) (lf 134152566636692) (lf 134152566636692)) (node (lf 6510338079) (lf 8191029983444245594120) (lf 6510338079) (lf 6510338079)) (lf 3211535)) (node (node (lf 117108525703317) (lf 8486484144393913319452) (lf 117108525703317) (lf 117108525703317)) (node (lf 14564237449) (lf 9150621005030519259220) (lf 14564237449) (lf 14564237449)) (node (lf 61029942616135) (lf 8781623033578455236620) (lf 61029942616135) (lf 61029942616135)) (lf 3375437)) (node (node (lf 119857237680274) (lf 131955623329876) (lf 119857237680274) (lf 119857237680274)) (node (lf 62128917192781) (lf 1130496974085505032) (lf 62128917192781) (lf 62128917192781)) (node (lf 7449960495) (lf 7674638252865355120666) (lf 7449960495) (lf 7449960495)) (lf 3539325))) (node (node (node (lf 2483134469) (lf 8412490000317058220056) (lf 2483134469) (lf 2483134469)) (node (lf 90673421238059478307651620) (lf 98963160514612) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 123709622509781) (lf 1130514568553513002) (lf 123709622509781) (lf 123709622509781)) (node (lf 9445854497302812360920) (lf 1044946171204288582) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1187857) (lf 8264916049926136627228) (lf 1187857) (lf 1187857)) (node (lf 11584825526706189451290) (lf 8855392030659290234956) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 12986944728738600517712) (lf 8781695088973470040072) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3244321)) (node (node (lf 10256524826167014998022) (lf 9150666010240467468316) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 99739700883462732043010058) (lf 1026938369899003990) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1071984270166999206) (lf 8781623037976501747732) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3391835)) (node (node (lf 2214846491) (lf 15033253984) (lf 2214846491) (lf 2214846491)) (node (lf 132505178579089) (lf 1130493675819008012) (lf 132505178579089) (lf 132505178579089)) (node (lf 13577312605488510992432) (lf 8560262112390119358490) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 963856091224653852))) (node (node (node (lf 188423) (lf 1116976278525132824) (lf 188423) (lf 188423)) (node (lf 3288719399) (lf 8486457135990288580660) (lf 3288719399) (lf 3288719399)) (node (lf 16711884953) (lf 138004279394374) (lf 16711884953) (lf 16711884953)) (node (lf 210014640652382) (lf 8191327260602071187536) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14027202705) (lf 918820090991296540) (lf 14027202705) (lf 14027202705)) (node (lf 14161584323) (lf 8855446073854818779212) (lf 14161584323) (lf 14161584323)) (node (lf 6913024067) (lf 675616912067182604) (lf 6913024067) (lf 6913024067)) (lf 3457325)) (node (node (lf 5972893719) (lf 119858847760436) (lf 5972893719) (lf 5972893719)) (node (lf 42336231399437) (lf 1035947768177016922) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712016101) (lf 882787995034877974) (lf 16712016101) (lf 16712016101)) (lf 3539301)) (node (node (lf 11476967587) (lf 8264952087519248678956) (lf 11476967587) (lf 11476967587)) (node (lf 14698569875) (lf 1130525562193559572) (lf 14698569875) (lf 14698569875)) (node (lf 9445818463007429755056) (lf 999913472794427424) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 16643981319))) (node (node (node (lf 221195) (lf 9150548914451132366872) (lf 221195) (lf 221195)) (node (lf 3959840787) (lf 963882476215304250) (lf 3959840787) (lf 3959840787)) (node (lf 6510321755) (lf 1130534363923857512) (lf 6510321755) (lf 6510321755)) (lf 3318163)) (node (node (lf 1220629) (lf 8855355975473992138780) (lf 1220629) (lf 1220629)) (node (lf 15369674949) (lf 8855401042256591503444) (lf 15369674949) (lf 15369674949)) (node (lf 107598678076771388835266596) (lf 1044912086343483404) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3473723)) (node (node (lf 972861642219094152) (lf 16643981370) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 6376005711) (lf 8855473108646722584676) (lf 6376005711) (lf 6376005711)) (node (lf 7315693645) (lf 8560262110191096102934) (lf 7315693645) (lf 7315693645)) (lf 3506547)) (node (node (lf 125906229502117) (lf 8265060173910305767468) (lf 125906229502117) (lf 125906229502117)) (node (lf 1098995421161226388) (lf 1130500273828397082) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056403) (lf 792726997603581994) (lf 2056403) (lf 2056403)) (lf 85772107743256))))) (node (node (node (node (node (lf 155653) (lf 7895909108658213191704) (lf 155653) (lf 155653)) (node (lf 1026915284114751620) (lf 7896161321232462676012) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48934106488855) (lf 1130525562596212762) (lf 48934106488855) (lf 48934106488855)) (node (lf 9224480056518695862450) (lf 7969930282029413957674) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 80999653353768227677749252) (lf 1008889886529028120) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1466515) (lf 1008922871206674490) (lf 1466515) (lf 1466515)) (node (lf 6510321741) (lf 5534689829625983565832) (lf 6510321741) (lf 6510321741)) (lf 3211529)) (node (node (lf 46732801155093) (lf 8412670146501176623132) (lf 46732801155093) (lf 46732801155093)) (node (lf 125908377182341) (lf 8412724220483030745172) (lf 125908377182341) (lf 125908377182341)) (node (lf 125909316706469) (lf 792710504929165324) (lf 125909316706469) (lf 125909316706469)) (lf 3178821)) (node (node (lf 50029725442067) (lf 125358016593996) (lf 50029725442067) (lf 50029725442067)) (node (lf 6375989319) (lf 1080990361923174502) (lf 6375989319) (lf 6375989319)) (node (lf 16175177901) (lf 792718200034033690) (lf 16175177901) (lf 16175177901)) (lf 3449251))) (node (node (node (lf 1597575) (lf 126454038577176) (lf 1597575) (lf 1597575)) (node (lf 90068884532267570048622602) (lf 8855464070661142249516) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1777753) (lf 1130534359360454692) (lf 1777753) (lf 1777753)) (node (lf 16712130791) (lf 7969903274725300846660) (lf 16712130791) (lf 16712130791))) (node (node (lf 385041) (lf 119857237147676) (lf 385041) (lf 385041)) (node (lf 2023591) (lf 125351439925306) (lf 2023591) (lf 2023591)) (node (lf 123710025162959) (lf 1044909887320227848) (lf 123710025162959) (lf 123710025162959)) (lf 3162391)) (node (node (lf 117108525670533) (lf 8486511165991677591580) (lf 117108525670533) (lf 117108525670533)) (node (lf 15638143113) (lf 8412697199984778100822) (lf 15638143113) (lf 15638143113)) (node (lf 61029808136231) (lf 6051225691885624573972) (lf 61029808136231) (lf 61029808136231)) (lf 3244369)) (node (node (lf 15944730714125) (lf 14362165334) (lf 15944730714125) (lf 15944730714125)) (node (lf 12396716473473078771728) (lf 1103500665089097736) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16108085454) (lf 909811792090808346) (lf 16108085454) (lf 16108085454)) (lf 3473791))) (node (node (node (lf 10000343173) (lf 8264952076524132401176) (lf 10000343173) (lf 10000343173)) (node (lf 95119232770189) (lf 8043699249423435006004) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709622509721) (lf 138000521019440) (lf 123709622509721) (lf 123709622509721)) (node (lf 2056411) (lf 1071971067906097222) (lf 2056411) (lf 2056411))) (node (node (lf 2214731785) (lf 9150359765465805717532) (lf 2214731785) (lf 2214731785)) (node (lf 4094074909) (lf 963882477557563468) (lf 4094074909) (lf 4094074909)) (node (lf 1153045214564909264) (lf 6124985642184786214924) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3162407)) (node (node (lf 10268893331) (lf 119858310889516) (lf 10268893331) (lf 10268893331)) (node (lf 120410282221763) (lf 1080981565830152278) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129454243941) (lf 738672804677025814) (lf 62129454243941) (lf 62129454243941)) (lf 3318163)) (node (node (lf 6375596055) (lf 131956697071716) (lf 6375596055) (lf 6375596055)) (node (lf 5839167571) (lf 1130514566540247052) (lf 5839167571) (lf 5839167571)) (node (lf 132507192074449) (lf 1071953475719790624) (lf 132507192074449) (lf 132507192074449)) (lf 13691314252))) (node (node (node (lf 1368199) (lf 8043735262827291246616) (lf 1368199) (lf 1368199)) (node (lf 1450033) (lf 8265105214304626065460) (lf 1450033) (lf 1450033)) (node (lf 12765570287955625001034) (lf 1130534361910591562) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 17249018081) (lf 8781650096957661364312) (lf 17249018081) (lf 17249018081))) (node (node (lf 1812127763) (lf 1035913683047759900) (lf 1812127763) (lf 1812127763)) (node (lf 1613893) (lf 1035940071595622476) (lf 1613893) (lf 1613893)) (node (lf 15504007363) (lf 6051225687487578062860) (lf 15504007363) (lf 15504007363)) (lf 3326257)) (node (node (lf 2214797321) (lf 131953475846196) (lf 2214797321) (lf 2214797321)) (node (lf 114912724082829) (lf 9150666044325327929434) (lf 114912724082829) (lf 114912724082829)) (node (lf 13355938164705535475786) (lf 936831191234428950) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3457387)) (node (node (lf 15235080355) (lf 9150395803058917769260) (lf 15235080355) (lf 15235080355)) (node (lf 102762974726248130400632900) (lf 137998776188950) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 679987) (lf 1071975465952673824) (lf 679987) (lf 679987)) (lf 117656804573242)))) (node (node (node (node (lf 286731) (lf 8486204919017992585240) (lf 286731) (lf 286731)) (node (lf 1324083581831888902) (lf 8855392013067104190508) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 103367511432038939215151174) (lf 138000118136864) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 958517) (lf 936845484885590064) (lf 958517) (lf 958517))) (node (node (lf 112710479126669) (lf 8855464059666025971736) (lf 112710479126669) (lf 112710479126669)) (node (lf 4094074901) (lf 1117009263874179130) (lf 4094074901) (lf 4094074901)) (node (lf 6241755165) (lf 8191020976244990836744) (lf 6241755165) (lf 6241755165)) (lf 3326217)) (node (node (lf 99516071190675) (lf 9150539909450900865052) (lf 99516071190675) (lf 99516071190675)) (node (lf 12027736550504384708614) (lf 9150593983432754987092) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9003074085041039229124) (lf 8560199054298754662412) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3227975)) (node (node (lf 50031738707987) (lf 136353133035596) (lf 50031738707987) (lf 50031738707987)) (node (lf 14966989007) (lf 1130480481410842632) (lf 14966989007) (lf 14966989007)) (node (lf 1080994217999302828) (lf 1071941381091754010) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3219847))) (node (node (node (lf 873787397950718084) (lf 6641602569237720039448) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1409195) (lf 1116987273641803820) (lf 1409195) (lf 1409195)) (node (lf 66526963769431) (lf 1130514568285077542) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023655) (lf 8191327254005001420868) (lf 2023655) (lf 2023655))) (node (node (lf 647199) (lf 10469851164) (lf 647199) (lf 647199)) (node (lf 8120606745) (lf 1080990361923141690) (lf 8120606745) (lf 8120606745)) (node (lf 123160269340878) (lf 7674755336560062316552) (lf 123160269340878) (lf 123160269340878)) (lf 3293463)) (node (node (lf 7822122132367603810436) (lf 1026906484061798428) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 127557845942408) (lf 9150566962934502342742) (lf 127557845942408) (lf 127557845942408)) (node (lf 135805726957799) (lf 1071938082556870676) (lf 135805726957799) (lf 135805726957799)) (lf 3391829)) (node (node (lf 33537319477269) (lf 125358956118106) (lf 33537319477269) (lf 33537319477269)) (node (lf 16174948559) (lf 1130534357481406472) (lf 16174948559) (lf 16174948559)) (node (lf 62129856946281) (lf 1071941381092065306) (lf 62129856946281) (lf 62129856946281)) (lf 83571943882776))) (node (node (node (lf 11074117765) (lf 9150395792063801491480) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577741) (lf 918833287144243252) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101272277) (lf 1130534360165761072) (lf 15101272277) (lf 15101272277)) (node (lf 1711431637323710524) (lf 1071978764487606342) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 5436088337) (lf 8043591149838238384156) (lf 5436088337) (lf 5436088337)) (node (lf 2097328) (lf 8486484170782192386124) (lf 2097328) (lf 2097328)) (node (lf 140752589619408) (lf 666609715362562060) (lf 140752589619408) (lf 140752589619408)) (lf 3309863)) (node (node (lf 1253401) (lf 11543593004) (lf 1253401) (lf 1253401)) (node (lf 113263389532354) (lf 8486511200076538052698) (lf 113263389532354) (lf 113263389532354)) (node (lf 1621361844068098150) (lf 999881586956828694) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3490145)) (node (node (lf 87046200935750735069642768) (lf 136354877866086) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14698586323) (lf 1130525561656688652) (lf 14698586323) (lf 14698586323)) (node (lf 141303419314353) (lf 1071964470836232224) (lf 141303419314353) (lf 141303419314353)) (lf 15301927012))) (node (node (node (lf 1188959098322862084) (lf 8855392002071987912728) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1369155862660497424) (lf 9150566944242804670516) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 122610245001371) (lf 1130534362313244752) (lf 122610245001371) (lf 122610245001371)) (lf 2105569)) (node (node (lf 14161191059) (lf 7822338307344378200092) (lf 14161191059) (lf 14161191059)) (node (lf 14295802051) (lf 1117004865827848268) (lf 14295802051) (lf 14295802051)) (node (lf 59930430972003) (lf 8781343810401557757964) (lf 59930430972003) (lf 59930430972003)) (lf 3473717)) (node (node (lf 84122774184073) (lf 14362001466) (lf 84122774184073) (lf 84122774184073)) (node (lf 936861435992506508) (lf 9150612004428334268512) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584194667) (lf 7969903249436533407766) (lf 7584194667) (lf 7584194667)) (lf 3408241)) (node (node (lf 1351717) (lf 1026915279751823404) (lf 1351717) (lf 1351717)) (node (lf 102762974726248130400518164) (lf 1130525562327777302) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2007251) (lf 909818389160575014) (lf 2007251) (lf 2007251)) (lf 981902375571374166)))) (node (node (node (node (lf 548899) (lf 98966247473176) (lf 548899) (lf 548899)) (node (lf 10847144907794593103878) (lf 9150548925446248644652) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 135804250415255) (lf 138002668584992) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007221) (lf 7969930285327948841008) (lf 2007221) (lf 2007221))) (node (node (lf 112711552835717) (lf 1116976278525526040) (lf 112711552835717) (lf 112711552835717)) (node (lf 134152566751396) (lf 117654858416186) (lf 134152566751396) (lf 134152566751396)) (node (lf 6510338135) (lf 675614715594063880) (lf 6510338135) (lf 6510338135)) (lf 3260685)) (node (node (lf 117110136283283) (lf 9150548916650155622428) (lf 117110136283283) (lf 117110136283283)) (node (lf 15638077637) (lf 9150611997831264501844) (lf 15638077637) (lf 15638077637)) (node (lf 9003074085041038983332) (lf 8781587004781436207116) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3195211)) (node (node (lf 10470252690) (lf 125358553464916) (lf 10470252690) (lf 10470252690)) (node (lf 16040845519) (lf 137997836353544) (lf 16040845519) (lf 16040845519)) (node (lf 7584211047) (lf 8191120065332397817882) (lf 7584211047) (lf 7584211047)) (lf 3441021))) (node (node (node (lf 2483101701) (lf 7895981166252251250712) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131685) (lf 1008905279020417076) (lf 26941055131685) (lf 26941055131685)) (node (lf 53332287332377) (lf 1130534359494672422) (lf 53332287332377) (lf 53332287332377)) (node (lf 8121147481) (lf 8781695121958818873412) (lf 8121147481) (lf 8121147481))) (node (node (lf 1695889) (lf 7822194192156302082076) (lf 1695889) (lf 1695889)) (node (lf 32439015923739) (lf 8265096220299510841420) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690018337) (lf 8560262102494514708488) (lf 53332690018337) (lf 53332690018337)) (lf 3490077)) (node (node (lf 7822230220957885309060) (lf 9150620974244193681436) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 50032947060803) (lf 8855446079352376918102) (lf 50032947060803) (lf 50032947060803)) (node (lf 135805726941351) (lf 8560199058696801173524) (lf 135805726941351) (lf 135805726941351)) (lf 3424599)) (node (node (lf 10537353364) (lf 136354072559706) (lf 10537353364) (lf 10537353364)) (node (lf 14027432081) (lf 1130485979237498892) (lf 14027432081) (lf 14027432081)) (node (lf 62129722695761) (lf 8560226083593100328986) (lf 62129722695761) (lf 62129722695761)) (lf 1116976279532273688))) (node (node (node (lf 13221798021) (lf 981868287690752024) (lf 13221798021) (lf 13221798021)) (node (lf 1062944631225090188) (lf 8043735278220454035508) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16711950553) (lf 138002668585030) (lf 16711950553) (lf 16711950553)) (node (lf 2105581) (lf 8560262138778398425162) (lf 2105581) (lf 2105581))) (node (node (lf 14026940557) (lf 810733701947621404) (lf 14026940557) (lf 14026940557)) (node (lf 5033746499) (lf 8412724216084984234060) (lf 5033746499) (lf 5033746499)) (node (lf 6778806339) (lf 8191020978444014092300) (lf 6778806339) (lf 6778806339)) (lf 3244331)) (node (node (lf 2214797335) (lf 112162266251316) (lf 2214797335) (lf 2214797335)) (node (lf 1679437) (lf 8486529214475047567450) (lf 1679437) (lf 1679437)) (node (lf 16175145191) (lf 7674638250666331865110) (lf 16175145191) (lf 16175145191)) (lf 3424613)) (node (node (lf 2885984291) (lf 7527082324569524437036) (lf 2885984291) (lf 2885984291)) (node (lf 14430134467) (lf 137998641659924) (lf 14430134467) (lf 14430134467)) (node (lf 8892402629997261095088) (lf 936859778536783904) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 1106026))) (node (node (node (lf 10268844169) (lf 8412679151501408124952) (lf 10268844169) (lf 10268844169)) (node (lf 16174686353) (lf 9150593965840568942644) (lf 16174686353) (lf 16174686353)) (node (lf 1126021967331803290) (lf 1130534362850115672) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3219847)) (node (node (lf 12013756563) (lf 8412634117704157593628) (lf 12013756563) (lf 12013756563)) (node (lf 14295867589) (lf 8412679184486756958292) (lf 14295867589) (lf 14295867589)) (node (lf 107598678076773038304280644) (lf 936825693675978764) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277113)) (node (node (lf 84122707067016) (lf 15435874362) (lf 84122707067016) (lf 84122707067016)) (node (lf 1695823) (lf 1080987063388291168) (lf 1695823) (lf 1695823)) (node (lf 7584194661) (lf 8560226081394077073430) (lf 7584194661) (lf 7584194661)) (lf 3506545)) (node (node (lf 125905692565667) (lf 1116987273641410604) (lf 125905692565667) (lf 125905692565667)) (node (lf 1098997070630109380) (lf 1130493676758532122) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2023635) (lf 8560262118987189125158) (lf 2023635) (lf 2023635)) (lf 1117015861950873696)))) (node (node (node (node (lf 1335429) (lf 117657945423896) (lf 1335429) (lf 1335429)) (node (lf 58827026571307) (lf 1008900881645305900) (lf 58827026571307) (lf 58827026571307)) (node (lf 9076798002144061571222) (lf 137999715713060) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147479) (lf 8781623053369664536624) (lf 8121147479) (lf 8121147479))) (node (node (lf 918828891648401540) (lf 10469457948) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1466535) (lf 1026943867054456890) (lf 1466535) (lf 1466535)) (node (lf 6376087639) (lf 8559964864919107715080) (lf 6376087639) (lf 6376087639)) (lf 3244303)) (node (node (lf 99516071190661) (lf 981870487788011548) (lf 99516071190661) (lf 99516071190661)) (node (lf 15637979273) (lf 1080980466318524500) (lf 15637979273) (lf 15637979273)) (node (lf 61029942616103) (lf 8781650055176219508748) (lf 61029942616103) (lf 61029942616103)) (lf 3457357)) (node (node (lf 14631002258) (lf 136353669906516) (lf 14631002258) (lf 14631002258)) (node (lf 62127843418129) (lf 1130500272620437512) (lf 62127843418129) (lf 62127843418129)) (node (lf 110620845065368920025317422) (lf 7969786158045244817434) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3359103))) (node (node (node (lf 4630618117) (lf 774702705905336344) (lf 4630618117) (lf 4630618117)) (node (lf 90673421238057828838834188) (lf 1080962874132086836) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14564384981) (lf 1130517867088445482) (lf 14564384981) (lf 14564384981)) (node (lf 1153058410315284712) (lf 1071967769371164742) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1140957193) (lf 8412490002516081475612) (lf 1140957193) (lf 1140957193)) (node (lf 4094124085) (lf 9150539935839179931724) (lf 4094124085) (lf 4094124085)) (node (lf 12986944728738600517664) (lf 5534689831825006821388) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3277089)) (node (node (lf 84023517438318590189256710) (lf 98967589650476) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 99740291179273090748661770) (lf 8855464093750886432854) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1108013067185963174) (lf 8781650059574266019860) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3440987)) (node (node (lf 2214846487) (lf 131956428636256) (lf 2214846487) (lf 2214846487)) (node (lf 16175079633) (lf 1130494775330652172) (lf 16175079633) (lf 16175079633)) (node (lf 13577312605488510795824) (lf 8781623041275036631066) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 1116978478555529244))) (node (node (node (lf 319495) (lf 8412634115505134338072) (lf 319495) (lf 319495)) (node (lf 7449485359) (lf 954862084163272756) (lf 7449485359) (lf 7449485359)) (node (lf 9150593986187843240088) (lf 138004682096710) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 25636552814) (lf 8560262142076933308496) (lf 25636552814) (lf 25636552814))) (node (node (lf 936845489248239752) (lf 954848888547131420) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 15235326147) (lf 9150593979034708475980) (lf 15235326147) (lf 15235326147)) (node (lf 6913024035) (lf 7231799293808627335180) (lf 6913024035) (lf 6913024035)) (lf 3522861)) (node (node (lf 18143619751945) (lf 123157382692916) (lf 18143619751945) (lf 18143619751945)) (node (lf 59928820162629) (lf 8855473103149164445786) (lf 59928820162629) (lf 59928820162629)) (node (lf 16712081641) (lf 7453367393773962166294) (lf 16712081641) (lf 16712081641)) (lf 3178857)) (node (node (lf 12013838499) (lf 8412526040109193527340) (lf 12013838499) (lf 12013838499)) (node (lf 8043744303020015894674) (lf 1130534358286712852) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 974947) (lf 1044949469739221024) (lf 974947) (lf 974947)) (lf 16644104312))) (node (node (node (lf 352267) (lf 8265123213309972791320) (lf 352267) (lf 352267)) (node (lf 1482931) (lf 1035940071326974010) (lf 1482931) (lf 1482931)) (node (lf 6241869909) (lf 5460866824533992112136) (lf 6241869909) (lf 6241869909)) (lf 3350935)) (node (node (lf 29139004465171) (lf 9150503880653881835548) (lf 29139004465171) (lf 29139004465171)) (node (lf 14295801989) (lf 9150548947436481200212) (lf 14295801989) (lf 14295801989)) (node (lf 107598678076773038304034852) (lf 1071933684510359564) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3522875)) (node (node (lf 118757524684936) (lf 116561923440716) (lf 118757524684936) (lf 118757524684936)) (node (lf 7449747535) (lf 9150621013826612281444) (lf 7449747535) (lf 7449747535)) (node (lf 7315693613) (lf 8560289131788860375062) (lf 7315693613) (lf 7315693613)) (lf 3252619)) (node (node (lf 125905692565637) (lf 8412634126500250615852) (lf 125905692565637) (lf 125905692565637)) (node (lf 1098997070629994644) (lf 137999044624410) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 2056371) (lf 882798990151155754) (lf 2056371) (lf 2056371)) (lf 6346382606463792283672))))) (node (node (node (node (node (lf 286725) (lf 8043483061248158040088) (lf 286725) (lf 286725)) (node (lf 1026919682161262724) (lf 8265096202707324796972) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 52232641470535) (lf 1130534358689366042) (lf 52232641470535) (lf 52232641470535)) (node (lf 991349) (lf 8560262121186212380714) (lf 991349) (lf 991349))) (node (node (lf 81000833945388945089052676) (lf 8855446045267516456984) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1482805) (lf 1026937269984591930) (lf 1482805) (lf 1482805)) (node (lf 6510321693) (lf 666607513789169672) (lf 6510321693) (lf 6510321693)) (lf 3227913)) (node (node (lf 46732801187861) (lf 8486457122796149047324) (lf 46732801187861) (lf 46732801187861)) (node (lf 8412670172895966150788) (lf 8486511196778003169364) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130307766132901) (lf 936825693676290060) (lf 130307766132901) (lf 130307766132901)) (lf 3195205)) (node (node (lf 50031738724379) (lf 126457528238156) (lf 50031738724379) (lf 50031738724379)) (node (lf 7449731143) (lf 1117019159479009382) (lf 7449731143) (lf 7449731143)) (node (lf 15906676941) (lf 84667093221402) (lf 15906676941) (lf 15906676941)) (lf 3473785))) (node (node (node (lf 1335443) (lf 10201415704) (lf 1335443) (lf 1335443)) (node (lf 90068884532267569981440010) (lf 9150611975841031946284) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 53332287348821) (lf 1130496976098770982) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130775) (lf 7969930296323065118788) (lf 16712130775) (lf 16712130775))) (node (node (lf 647185) (lf 123155772080156) (lf 647185) (lf 647185)) (node (lf 2023575) (lf 1080989262411497530) (lf 2023575) (lf 2023575)) (node (lf 122610245099727) (lf 7453367386077380771848) (lf 122610245099727) (lf 122610245099727)) (lf 3211543)) (node (node (lf 117110136348821) (lf 1008892085552283676) (lf 117110136348821) (lf 117110136348821)) (node (lf 127557846040772) (lf 8486484176279750525014) (lf 127557846040772) (lf 127557846040772)) (node (lf 65427854647335) (lf 738671705165398036) (lf 65427854647335) (lf 65427854647335)) (lf 3260753)) (node (node (lf 33537051025429) (lf 131955757547606) (lf 33537051025429) (lf 33537051025429)) (node (lf 14027448525) (lf 1130522262853320712) (lf 14027448525) (lf 14027448525)) (node (lf 131957436235982) (lf 936833390257684506) (lf 131957436235982) (lf 131957436235982)) (lf 3506559))) (node (node (node (lf 11074084997) (lf 8412526029114077249560) (lf 11074084997) (lf 11074084997)) (node (lf 130303739125925) (lf 8265060178308352278580) (lf 130303739125925) (lf 130303739125925)) (node (lf 16711885015) (lf 1130514568956166192) (lf 16711885015) (lf 16711885015)) (node (lf 893021) (lf 999917870841004102) (lf 893021) (lf 893021))) (node (node (lf 3288473609) (lf 7527082315773431414812) (lf 3288473609) (lf 3288473609)) (node (lf 4094009373) (lf 8855401037858544992332) (lf 4094009373) (lf 4094009373)) (node (lf 123709958062288) (lf 6272559594774731063308) (lf 123709958062288) (lf 123709958062288)) (lf 3211559)) (node (node (lf 14429659287) (lf 123156845821996) (lf 14429659287) (lf 14429659287)) (node (lf 120410416439491) (lf 1117010363385987158) (lf 120410416439491) (lf 120410416439491)) (node (lf 66527500755045) (lf 82468069965846) (lf 66527500755045) (lf 66527500755045)) (lf 3375457)) (node (node (lf 53328528777241) (lf 136354743648356) (lf 53328528777241) (lf 53328528777241)) (node (lf 6107603027) (lf 1130517865075179532) (lf 6107603027) (lf 6107603027)) (node (lf 132507192074417) (lf 909834881834975264) (lf 132507192074417) (lf 132507192074417)) (lf 14228185172))) (node (node (node (lf 1122313) (lf 8265096191712208519192) (lf 1122313) (lf 1122313)) (node (lf 1369121227842879504) (lf 8412679166894570913844) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12765570287955625000986) (lf 1130522267685158992) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 2105593) (lf 8781695132953935151192) (lf 2105593) (lf 2105593))) (node (node (lf 10134659219) (lf 85769020981276) (lf 10134659219) (lf 10134659219)) (node (lf 55531042086981) (lf 8855473095452583051340) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007331) (lf 693631313126834188) (lf 15504007331) (lf 15504007331)) (lf 3375413)) (node (node (lf 48930482233353) (lf 136351522422836) (lf 48930482233353) (lf 48930482233353)) (node (lf 114912724033677) (lf 8486529217773582450784) (lf 114912724033677) (lf 114912724033677)) (node (lf 13355938164705535475754) (lf 972859988790263830) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3285391)) (node (node (lf 12013887651) (lf 918828887084318764) (lf 12013887651) (lf 12013887651)) (node (lf 102762974726248130400632852) (lf 1130514567211335702) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13651122103079349665842) (lf 1071978764487606304) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 963886877550231636)))) (node (node (node (node (lf 548875) (lf 8855139800492854706200) (lf 548875) (lf 548875)) (node (lf 10847144907794593103878) (lf 9150539918246993887276) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 103367511432038939215151126) (lf 138000520839200) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2040053) (lf 972874282441424944) (lf 2040053) (lf 2040053))) (node (node (lf 112711552868493) (lf 9150611964845915668504) (lf 112711552868493) (lf 112711552868493)) (node (lf 3557072917) (lf 981902372551442490) (lf 3557072917) (lf 3557072917)) (node (lf 1826911) (lf 8781316786604770230280) (lf 1826911) (lf 1826911)) (lf 3178765)) (node (node (lf 117108257235091) (lf 8043744272225569259548) (lf 117108257235091) (lf 117108257235091)) (node (lf 12027736550504854511622) (lf 8486529211176512684116) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 9003074085041039229092) (lf 7969930265536739541004) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3260743)) (node (node (lf 85232590831888008332066826) (lf 117661971955796) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16040730831) (lf 1130484879457419272) (lf 16040730831) (lf 16040730831)) (node (lf 1957999) (lf 765696603746287642) (lf 1957999) (lf 1957999)) (lf 3375485))) (node (node (node (lf 1089541) (lf 774702702684110872) (lf 1089541) (lf 1089541)) (node (lf 11544125602) (lf 9150666019036560490540) (lf 11544125602) (lf 11544125602)) (node (lf 53332287348761) (lf 1130517866820010022) (lf 53332287348761) (lf 53332287348761)) (node (lf 2023639) (lf 8560262135479863541828) (lf 2023639) (lf 2023639))) (node (node (lf 647215) (lf 131951865233436) (lf 647215) (lf 647215)) (node (lf 20938391576) (lf 131948912394298) (lf 20938391576) (lf 20938391576)) (node (lf 122610177982670) (lf 8191291192222633558024) (lf 122610177982670) (lf 122610177982670)) (lf 3326231)) (node (node (lf 7822230220957885309074) (lf 9150611967044938924060) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 127557846040712) (lf 8412724221582542372950) (lf 127557846040712) (lf 127557846040712)) (node (lf 131407277777063) (lf 7453367392674450538516) (lf 131407277777063) (lf 131407277777063)) (lf 3424597)) (node (node (lf 85837127663781805736280084) (lf 126458467762266) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 132506252353743) (lf 666609718516678668) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856913489) (lf 7674755346455666966554) (lf 62129856913489) (lf 62129856913489)) (lf 963853892201398296))) (node (node (node (lf 13221601413) (lf 918817891968040984) (lf 13221601413) (lf 13221601413)) (node (lf 792728653582860428) (lf 8855355988668131672116) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123709622493337) (lf 1130525565414785092) (lf 123709622493337) (lf 123709622493337)) (node (lf 2105595) (lf 7969930299621600002122) (lf 2105595) (lf 2105595))) (node (node (lf 5436219409) (lf 8264952078723155656732) (lf 5436219409) (lf 5436219409)) (node (lf 1597507) (lf 981896876067078220) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 7453151215494289850380) (lf 1859683) (lf 1859683)) (lf 3326247)) (node (node (lf 13745439023113) (lf 131952938975276) (lf 13745439023113) (lf 13745439023113)) (node (lf 119860593524939) (lf 1008926170412744794) (lf 119860593524939) (lf 119860593524939)) (node (lf 132506789404901) (lf 1044917583901622294) (lf 132506789404901) (lf 132506789404901)) (lf 3514795)) (node (node (lf 10625756950164884619280) (lf 16107044970) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14295916739) (lf 1130534357749841932) (lf 14295916739) (lf 14295916739)) (node (lf 132506789224625) (lf 114354578571296) (lf 132506789224625) (lf 132506789224625)) (lf 15436144742))) (node (node (node (lf 1188963496369373188) (lf 9150539907251877609496) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11879686289) (lf 8412724202890844700724) (lf 11879686289) (lf 11879686289)) (node (lf 120410684874907) (lf 1130525566756962392) (lf 120410684874907) (lf 120410684874907)) (lf 3162371)) (node (node (lf 10403111059) (lf 7896125283639350624284) (lf 10403111059) (lf 10403111059)) (node (lf 15369543875) (lf 9150666036628746534988) (lf 15369543875) (lf 15369543875)) (node (lf 57731139264581) (lf 738667307118886924) (lf 57731139264581) (lf 57731139264581)) (lf 3522869)) (node (node (lf 119307280507029) (lf 14630469690) (lf 119307280507029) (lf 119307280507029)) (node (lf 1062963875027697804) (lf 1035951066711900256) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7315742821) (lf 8560199059796312801302) (lf 7315742821) (lf 7315742821)) (lf 3441009)) (node (node (lf 55528894341157) (lf 1035922479140782124) (lf 55528894341157) (lf 55528894341157)) (node (lf 119311307530437) (lf 1130531059885998102) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007219) (lf 8560199068592405823526) (lf 2007219) (lf 2007219)) (lf 1008923973335646294)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10201022488) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503515811) (lf 981879283881033772) (lf 15503515811) (lf 15503515811)) (node (lf 122609976631447) (lf 138003608223776) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023543) (lf 8781587024572645507120) (lf 2023543) (lf 2023543))) (node (node (lf 112711552966797) (lf 9150666008041444212760) (lf 112711552966797) (lf 112711552966797)) (node (lf 134152566751380) (lf 1117010363385823290) (lf 134152566751380) (lf 134152566751380)) (node (lf 53332690001951) (lf 7674521149379438624776) (lf 53332690001951) (lf 53332690001951)) (lf 3326221)) (node (node (lf 86321931657349) (lf 8265123215508996046876) (lf 86321931657349) (lf 86321931657349)) (node (lf 14027366537) (lf 1035944469642133588) (lf 14027366537) (lf 14027366537)) (node (lf 1892455) (lf 8191327223218675843084) (lf 1892455) (lf 1892455)) (lf 3244363)) (node (node (lf 119857237680274) (lf 126458065109076) (lf 119857237680274) (lf 119857237680274)) (node (lf 1071978771065200842) (lf 1130493675550572552) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 7584210991) (lf 8781415875692177211418) (lf 7584210991) (lf 7584210991)) (lf 3473789))) (node (node (node (lf 4630585349) (lf 8043555118842196099096) (lf 4630585349) (lf 4630585349)) (node (lf 33538393350187) (lf 1026919677798334516) (lf 33538393350187) (lf 33538393350187)) (node (lf 66526426865689) (lf 1130500274902138922) (lf 66526426865689) (lf 66526426865689)) (node (lf 8121032793) (lf 936859778536783942) (lf 8121032793) (lf 8121032793))) (node (node (lf 1695879) (lf 7895981168451274506268) (lf 1695879) (lf 1695879)) (node (lf 1414163272303001642) (lf 8412670172889455689804) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 53332689952801) (lf 8781623031379431981064) (lf 53332689952801) (lf 53332689952801)) (lf 3178785)) (node (node (lf 1237015) (lf 1080949679992946716) (lf 1237015) (lf 1237015)) (node (lf 58829979623499) (lf 9150593984532266614870) (lf 58829979623499) (lf 58829979623499)) (node (lf 1108016365787996386) (lf 8191291198819703324692) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3490135)) (node (node (lf 10537353356) (lf 125359358771296) (lf 10537353356) (lf 10537353356)) (node (lf 132506252353741) (lf 1130488178260787212) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129454063665) (lf 8781587012478017601562) (lf 62129454063665) (lf 62129454063665)) (lf 10470088732))) (node (node (node (lf 7231862348606289805445) (lf 1008889885857628184) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1062946280693858444) (lf 8265096207105371308084) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15101272217) (lf 138003205521478) (lf 15101272217) (lf 15101272217)) (node (lf 2007277) (lf 8781623067663315697738) (lf 2007277) (lf 2007277))) (node (node (lf 11879456905) (lf 8855247889082935050268) (lf 11879456905) (lf 11879456905)) (node (lf 6644359235) (lf 8486511192379956658252) (lf 6644359235) (lf 6644359235)) (node (lf 6778806307) (lf 8559955859918876213260) (lf 6778806307) (lf 6778806307)) (lf 3309867)) (node (node (lf 48930482233367) (lf 116560312827956) (lf 48930482233367) (lf 48930482233367)) (node (lf 44535388921925) (lf 1026940568922259546) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712016103) (lf 8191147084731138834454) (lf 16712016103) (lf 16712016103)) (lf 3457381)) (node (node (lf 2886000675) (lf 7822230229749414133804) (lf 2886000675) (lf 2886000675)) (node (lf 14430134419) (lf 1130494775867523092) (lf 14430134419) (lf 14430134419)) (node (lf 9445818464107209818288) (lf 1044946171204288544) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 16107233392))) (node (node (node (lf 684626317392527492) (lf 8486466127796380549144) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 131953275011216) (lf 9150611980239078457396) (lf 131953275011216) (lf 131953275011216)) (node (lf 1126020317460381850) (lf 1071978764957499486) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3252619)) (node (node (lf 14161240211) (lf 8486421093999130017820) (lf 14161240211) (lf 14161240211)) (node (lf 15369609413) (lf 8486466160781729382484) (lf 15369609413) (lf 15369609413)) (node (lf 107598678076773038304280612) (lf 972854491231813644) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3359035)) (node (node (lf 972861642219094152) (lf 868410) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 5436465227) (lf 1117015860944126048) (lf 5436465227) (lf 5436465227)) (node (lf 7584194637) (lf 8781587010278994346006) (lf 7584194637) (lf 7584194637)) (lf 3359091)) (node (node (lf 125906229436579) (lf 7822338316140471222316) (lf 125906229436579) (lf 125906229436579)) (node (lf 1098997070630109332) (lf 1130494776270176282) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2023603) (lf 8781650069469870669862) (lf 2023603) (lf 2023603)) (lf 1117018059967332359)))) (node (node (node (node (lf 1597573) (lf 119856968712216) (lf 1597573) (lf 1597573)) (node (lf 58827831877675) (lf 8855446056262632734764) (lf 58827831877675) (lf 58827831877675)) (node (lf 1108004270019068054) (lf 1130514568150859812) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 974951) (lf 8781650074967428808752) (lf 974951) (lf 974951))) (node (node (lf 918828892453732493) (lf 112160655638556) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1466519) (lf 1035951066443415610) (lf 1466519) (lf 1466519)) (node (lf 105784551419033653416149022) (lf 738665108095631368) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3260687)) (node (node (lf 117108257235077) (lf 8855419025868775440412) (lf 117108257235077) (lf 117108257235077)) (node (lf 15638143185) (lf 1117009263874359380) (lf 15638143185) (lf 15638143185)) (node (lf 57731273252903) (lf 675621310113693716) (lf 57731273252903) (lf 57731273252903)) (lf 3490125)) (node (node (lf 1286173) (lf 123159664394326) (lf 1286173) (lf 1286173)) (node (lf 12396644407632502292496) (lf 137997836664840) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 132507192058063) (lf 882790194058133530) (lf 132507192058063) (lf 132507192058063)) (lf 3383707))) (node (node (node (lf 4630683653) (lf 9150359763266782461976) (lf 4630683653) (lf 4630683653)) (node (lf 90673421238059478307602444) (lf 1116991671687921716) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 136903762043093) (lf 1130525563669954602) (lf 136903762043093) (lf 136903762043093)) (node (lf 1153058410315284696) (lf 972891874627551302) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 2214731789) (lf 8486276978811053899804) (lf 2214731789) (lf 2214731789)) (node (lf 4094124077) (lf 8043744298613848326220) (lf 4094124077) (lf 4094124077)) (node (lf 12986944728738600452128) (lf 5682263784414951669772) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3293473)) (node (node (lf 10256777027746147745798) (lf 11543199788) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 99740291233317385788735498) (lf 9150611998930776129622) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1108016365787996326) (lf 7674539171474529533974) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3473755)) (node (node (lf 6375612447) (lf 136354475212896) (lf 6375612447) (lf 6375612447)) (node (lf 15101206673) (lf 1130496974353940492) (lf 15101206673) (lf 15101206673)) (node (lf 13577312604388730732592) (lf 8781650062872800903194) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 11543830572))) (node (node (node (lf 581639) (lf 918817893981454360) (lf 581639) (lf 581639)) (node (lf 3154468903) (lf 8855392017465150701620) (lf 3154468903) (lf 3154468903)) (node (lf 1794139) (lf 1130517869235929162) (lf 1794139) (lf 1794139)) (node (lf 25636552798) (lf 8781623070961850581072) (lf 25636552798) (lf 25636552798))) (node (node (lf 1204243) (lf 981870486714007580) (lf 1204243) (lf 1204243)) (node (lf 14161633475) (lf 1026932872340865100) (lf 14161633475) (lf 14161633475)) (node (lf 15504023779) (lf 675616914617319436) (lf 15504023779) (lf 15504023779)) (lf 3178801)) (node (node (lf 2214797333) (lf 125356405981236) (lf 2214797333) (lf 2214797333)) (node (lf 44535388872717) (lf 9150621008329054142554) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117024664621465828) (lf 7674728322658879438870) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3359083)) (node (node (lf 15235063971) (lf 8486313016404165951532) (lf 15235063971) (lf 15235063971)) (node (lf 1744981) (lf 1130488178931875862) (lf 1744981) (lf 1744981)) (node (lf 974931) (lf 1071971067906097184) (lf 974931) (lf 974931)) (lf 16643981323))) (node (node (node (lf 614411) (lf 9150566928849641881624) (lf 614411) (lf 614411)) (node (lf 12148170915) (lf 112157300195386) (lf 12148170915) (lf 12148170915)) (node (lf 6241869901) (lf 7231754255613330292744) (lf 6241869901) (lf 6241869901)) (lf 3482023)) (node (node (lf 46732801122323) (lf 7896161312436369653788) (lf 46732801122323) (lf 46732801122323)) (node (lf 15369543813) (lf 8265123246295321624660) (lf 15369543813) (lf 15369543813)) (node (lf 128108474425541) (lf 8560027917512914272268) (lf 128108474425541) (lf 128108474425541)) (lf 3309885)) (node (node (lf 118757524668552) (lf 117661435084876) (lf 118757524668552) (lf 118757524668552)) (node (lf 5302214727) (lf 1080989262411546724) (lf 5302214727) (lf 5302214727)) (node (lf 7315497005) (lf 8781650060673777647638) (lf 7315497005) (lf 7315497005)) (lf 3375481)) (node (node (lf 125906229436549) (lf 918828889097732140) (lf 125906229436549) (lf 125906229436549)) (node (lf 1761367) (lf 1130514567479771162) (lf 1761367) (lf 1761367)) (node (lf 1859795) (lf 936842186350706730) (lf 1859795) (lf 1859795)) (lf 6641530511643681980440))))))
set_option maxRecDepth 524288 in
private def p32371 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8c279dc1d7041d3ce616a830a9e1319147844f3785aa102c1884f338d5204ea798c0e51de93cae02d80c702b202c4780c6990d3a19c433b86830d523bfe0348005027509ae13580b09def0e2c05c4ef5984a02c2772c77d0d5131d63548c518efa1a72612c69f1d4e04ea5f8c0b10b6609ae350826b17bb19ec37146f18de230140e28bde8de307040e18bec8d73002418546b180f601f45fc4679855e04ec33ac6f10f161a921b3c05b006a03140a9806901623bdc34143658ece1ac219cc1ef138500063288ef50d7230d400082510083078411840019dea000435c8c250486310c0ea8c3505462fc402d8c1b1dfe0554772813b0d4e19d4339807d067231b41b28367008200d4628831717590d9e3228017059e0d4463282d518b90d960ea807d06ce0d946288c6500820b4c00b4339986a306c77f82a317e2055402d8ee502761a9433886b7019a3c0460380011e561ae40328ef50486310c19c8c51009e1aac33c870f0bfa17a414a8645039e072c25884b9096e067c0d08c7518f22f741f984ab09520e44099837507fe3174632802705aa086428b83109e033c740cf81ca8673306c0668bf102aa17f42f482951dfe309432885f905ca01042898f0100b601f43228815104e205c40f8823051e0884269856f17ba012c03b8bad00d21a0c3388699067202c2780cbf11836191462e8f0118ea112422b84a918f212dc205899e9e030e642fd85f1084a12e42028e8b083e267a626cf270d6d30d678086b9184a30d40e9805d00023cac77a8f31189a090c621807d04be3ccc10686c90efa3c6c34e80b906ea02c279ac0b10d3a19dc3648efc9e673bd40008f31189a090c35c85f90bfa07ac60d8f2b018a03345d68c6d008601842fe85fb0bf217c405c838b062e01dc15582e3028a3a92798c6b9186a3bd4119865104ca094411880271dbe301c03d8f311e5e032c60d4f318462008c795837501713cbe12d805d1df13c4678886c49e1f070409d4bcf8f161b1235cc0011dea0924794403b80c201da000cef50ca200ec12a8ef51e5e306c5e782331e6200040cf81a31e3a301a000c0bf1dfe01e40e586b70d7219c433a86a50d2202140008005005e00e4018813b17ba2eb47878bf09e6305340af816517ba2eb40288eb280773bd47978241046200740138edf184a3bd411985fd0bd20a545e7803b183602fc77f8079180e06dc0d1808511361a44147867517ba1ae4095814d03953cbe3288f2d84a6095c0ed82309e573bd41378f298c9e0b32793c78b0e113c2e1bc805f038602c434c869d0ce219dc390870d073e12441844ef59836193c7938f0b1dea0b32793cc1b1e3605340af816517ba2eb478fc04500ee3bb63278eec9e1708b46218f1f054630d412f81d700ba306c77f8f0b01763c9a785c22d18863c7c1518c3504be075c60d8eff1e160174793c20d03961b143c586b69e4b02e41ba81cb1e4702c4790cef70d6d3c2e60d8f1b017e03140668bcf175a31b40218f0a9e3f306c77f864f17e2016c0aa82cd1dca04ec35286710d6e3bd40e580bb017e03140668bcf175a31b402182770766027277ac19f1e3a301c77a81a301a62f3a78ec64503313c6e2fe85f100c601941554f1980ba054c09d820d1e2f1aac3b386ca9e2b04ec0348f138d4a3c463c586829e1f05b47594f0d81963be2785c0b9074e0272784c365069d3b9606f80e51dc93c1e33d86cc86733bcc19c86610aca3c163d087618f261d82781c6cd016219ec350420b8c8a3bea101c203003a082a780cc1b1dff19140dd81bd180e3bec5f84efd83ae083277dc0ef03393be613380b10dbe3bde3c586989deb067c0d081a317ba2f3c02580989de70e1462e4ef180ca076410c47718b7619fe33f87709ddf10947754eed81ae0b32775c6190cba3ba673a8e689dcf007c01582009dcb3b7c6034ee18bf617a47704ee387320daa770c2fb07e93b7e322819c9dbb184c17a83f4887f184c21f863e83c7078c0f286048d031a043c44edb890e071c25e4ed9828e0aaa0d7c187035d3b5e30c865e8dd31e4c3744ed582323b2e30a827d052d12fe32684bf1d961e42769c6291d893b460ee802c9d9f12f430583c50e961cbc1f34ecd809a0812765c7930e913b2608d81b49d3f184c1e5844102360fda375c64d1d3e1baa763c627088e3b163338ec38c1e18fa359c6b30e5f1e1439747398f3e1ce2399c79f0e653b063c286ea9d7f09d405c4ebd804e00a4274408d811a06da75dc65b0b721e743cf876a9d7312ec75bc7830f0a1d2a75ac61107e93ace03080d700ed3ac630a82949d5f039c0954ead8256009c1034eab8d8a1e2c36f4ea98e1e3a9e3b386aa9d4b02dc0164ea38c1213f4750c64d0eaa3a7e3c2879483bb07740ef86049d3b2ea474dc39106a53a662e88e97872a02e274ac0ed07b9348e69c8d23080a34ca321c6670c853a4e31286409d23039c0964e8f8e123a363c58720884304340f9802c883710842fa841a9d17193c2664e899742118c5d44e87871a12aa742c1ff03ee00b2741c5fb0bda1962740c79f0f1d39fe0f082289cfb1e043a9c7930ea539ee32686db0ee61e5a73cc5fb0bda162c32c4e7788f6119a1dfc3ab077e02e273ac77f1ce71e7c3ce4e7181ee065a737ce6f161610a459a4e6f885a10cc57d4e6d879e0f440164e6b8ae6273a734c6070c71) (ReplayFast.packedGroup 6 0x8b411880b903b63fe2755c187031a3aac7978bed1fba305a797cfff071e19142d28f2f069e0d4c1dd9001804a02e27ffc6511e5e19141c9834f06a60b641b9802520013cbe2318eab031a061c7f38fdd18253aae0c3818b00b2018c79782a318663ff41c785a50b5216ac2e485171d56312a7fec05918d203247cc8fff18c53e66634807b06ee3e647fe8c3e9f3331a41bb833300f606043288f7d1896090c5e6836f036e0d6444f4f2f9f323cba755c0c704b63aaa797c06308c6062c03d8f2f1fe63ffe1c980b90b4a09d47944ff398be0dec7ff4f2f9fe6118c0c3818b1e5e30e41bd8ff718bd3fce7f98f99871e17e42f88f990b520a8c29e4ff38316061c23183851fe6194403d818b08c60e147ff864507260d3c1a982d906e6018c800c64f0b4a02e42d48f7f81a63dfa7ffc05918be03241518c2d1ffb097c79a4ff380c61914797838f1fe630ec1a785a51ff70eec05c4f2f80c619143288f2f07260d3c1a982d906e602e40698f289e5f01ec0c0864f0ca230ec62f8041045a032461682331e5e311c1218271036e0dbc45784cb114e0e6c44f4ff981aa095a7fbc23100563fd6322839306a53fce1c785f90be201042d285a90b8a14f2785c07b01923c2a7e7cc1f016200d47e74ff18b4a31142e48c549fdf2f347848c689fdb30fc5df8c3d08c63c2461d4feb80b200240354fe98d4602c27f3cbed08c62f9a7f2c4b1039d2f6660681a117b13f8e02c815302793f8600e82189f2b09ec7ca8c069fbf158c19f4e8d896e3a327a4c0591e913cce0a980e50efa3cca7eec1531f353f6e0a98faa9e9f3d3c62e837f18c93f6634c80b09faf01640384c5198a202c27eac1a3096e229a7e9c1651f8d3f460588fcf8d321e2c341806c9e0712dc4d5420f9e06083a7e6c5a90b4a171c29e4ef382b23bca755c2131d5609b23bcc7930ef2179a7e5c1591f553f1e02c8fc69f930ffc25884a89f8f00d40344fc582a6031412d8ef29f8701640354f15896e102c5484eff896e0e92779c0591de61d14366820d0022001c78a4ef380b21a2c3568efe87130e247794c5198a2084a7e0cc190b8e306a604cc0d045e30227dfc5cf04ed3c860588f21039d1b5e3a286d6845f076c1174fbd8e1a0c227ddc0630826052a389c7010e25090e121822c9eb33d640584e8d81620e9474686989f733c7479d422f848208ba7dbcf7503953ec602c8c0b177a03140e580311f621af27dac0511f6707641004faf80b202f47d74fb180d61d9c3444faf810a01ac7d6cf730d253eae072813a892311ec1e4849108cd3ea62cf85f91f4f17c429b4fa59dbe03a40dc4fa384163e140ba46f98f261be27cdc059018a06f40e5813b17a33b9435d415d9dbe03a41058f9b17a205745f047d38c8a193c3e984a89ec31c341854f1f87fe12a46024bd58e521c0434b4bd381a609247b049b18c9a1e043c987908fab17242d246818d021cc23c1c7a10e771e4c39d46798f0a1e0a222c6a1016109ee4bb85e90c8a17f413d8bf304163e1476f819917c22f5400d81b90cf2111414b87a112c61cb63c982bd04f21be415c46798faa209c33b814f172909ee396882704f625dc2f485fd088a1e843c986f90e7619e407d82971f42258a33cc6451362193c33c820b028e2f4c4d2816f0792127473b8c0513761f4e257838d09991cb613d87d5029a057c0b2867904162f4c78f8b928cf32f7c7c28bd088b31cdc3a787a688971e4c396427b837a25dc2f485fd02aa209c22287a10f261be413d82c1057a22b44b18119052d09ee4bb87d3057209ec13c8678888b19144d8864f0896274476b848f092612744dd89a5088a1322225c5e90be2193c31f844b08b226947ce89ba9f430af413c82b89e7b017477e820d1e7a2fe27cfc43d02613e7631084950cbd3e6e0a9814f17a93e661c785c50b493e5e3cf879d1dad3e565fc856317fd3a267448b929f270e6c19b8c5e9f2309941664f8f84ca3ca27c6c38f01713e2e12c825b184d3e261ca84aa9f0f03447aa4f8581d23b7a7c1cf831f0a2ecc0d08bb69f0b06ac0d18bd29f072f545f981a517713e06030864f0ca201dc05a80d90b5216947bfc5550bb53dbe60981bd17cd3cee7b78bdf03762f8236fcc0d037606f45fc820b17c519de06880768ce3017412e80b10d3a19dc36486990ce21b7c79d859504d93df611682331e5d3dee0eb852504293de602e8efd0426149461c4f778efa1b227bac6bb1ee71df43434f7180b602c463a81428def1e7c37b4f6f837a07045f94f6d985a14946294f6b8f1a1a42740c5e70c9a3a043bb46d18d321b44058818b044d3da67b2865e9ecf181c76b8f658c9a3a043ce4f639ce61d427b0c04d01311b1e03e805d03ae3cec11186c71ebf1e343694c5198a21b227aec05d1e753d6e0dd81a30162021c7acc6990f161a3a7abc04f01393d5602180989ea7164c55549338c8a2d74556818712653d4601886b900da083c34180150ce21c241854f0987163c227a7c383070e314a33dcf4f1e761b3435c867b17421c4479c4f4f8c8a2fdc616856305aa2aac5ad830b031619f638980b10cfa1a8a35cc6c50d9a19c433d86830e221ae27a6c6771e971a740584f4981621a6434e86710cee1a0c38686b98d7201b27a3c2d11e8b02c4185869d1e871df43864f418d9a1d143884f3f80ba017c6154f3d83a2)) (q (ReplayFast.packedGroup 6 0x3c927bac189072a00041c88375177e3dd45de4f7983120e54000839106ea30ec6168f7584c60612348c03105aa0d6404386930d221df43c6870d0e463c2a622c0650171306e2fc85f104e615046098c1b1816158c6224f73981a090c5dc4f61978e090c61e4f4d8c9e19441cc837d18ba3cd679a85a4926719141a982d9004a0d3c32886e3126602e279cc0711eea073a79ac5a90a5e176a797c4b107493c2e02c864506123f241cf4c1f9f5a02221d1c0590c8a0e8a60eceab06120ffc25484b10b2a0e921d1c4af07fe0c220c2c07b00b202c41178243045a08c411981d1030a314c34d878d0ce61a643c5868f00f6016460e8bc3006a0e8a0c2c07b00b202c434d878d0ce61a643c5868f183e00d47858c2d177a0b540c24f0b80b23c2a60fc69b0f1a19cc34c878b0d1e01ec02c8c1f17760b540188185830a0212632c0590c8a0b5429283111d560ffc61e8c47871a12ba614c39504e717e42f88fcc831306241398c2918b2311c6328c6f18f331e4130838700f60164058869d0efa1aa47978c330546305c7ed8bec9e5f09841c3807b00b23c660eb8f0b8a4a083a632c0bd01923fba623c18904e631e462c8387187e1a846238c2984e630a40628c16988b14945554c29831209cc63c8c63070601ec0c080590d4230fc1308c2918660a8c60b81650de23cc47f34c29831209cc63c86a1187e0984366c07b00b2305c0dd8f348d4301ec02c8041186608c413181d1041a1b343a286a118de02c21dcc0b10d3a1df4364852504250e8e6108085066a06160c2801684e709cc3388f2903120e2403d81c3074609cc1dc800104c20164058869d0efa1aa438686990f161c8435b86e31e16175c1518bc182ca3eac5f44a95876a02e21dcc273077219c606280c701922f042ebc6e318290ee61d18189000209841398389038601ec02c80b10d321a743c5877d0e42319433886c90e1a191424985d718520e2c54a834f06a6009416780b91e320ee42cc859516e919c60008c2b0ce23112632c189071201ec0e183a30002098402c80b10d3a1df4364870d0d321e2c39086b704e61b8c6328f0b8926175c6088f0982ca073a632cc2918a9310e605816503951b8e32286e29853098402c8f7b185d2a561c58f0a9267034c1b946e38716036c80083528baf0164322849d09260c241cf82cf06aa0d421d1c27303120e240e1807b0be217ec00083a3008230e462382a317c6108c60680e508163f747b881870b362a521d1cc430312000413981810c8a193c623823100560d4c1c583a304ba098c6148c2f04862ef426581b71faa302a1d1c645046200ac1a8835506a60e2c11682330be217e42a08389038601ec02c864f0ca202c434c878b0d1e1c8461086e30486025c2eb8493126224cc1d18c2f0a4a3152498c5930b2a3d4c0c38930988709cc0c48389038601ec02c8c43184e098c6238c499e9a1b241318f7897832f047848c48988f02ec06380bd01923fb4118802301720e2c6248243178d308601880888dc72ef45e185251e9109ce0c4846318ca1b8c61d82610712070c03d805904e602c45e2c0c5182509ce0c4846318ca1b8c61d82610386016434e877d0d521b241398c2118591b8e0c4846318ca0e240e1807b0dc6031c05e8c4704862f12610c2a31fce3f6c60946e380b201041188c2d03b6098c7e7427380b23bf20c4c6450dc606241c9834f06a631641aa82cf04e630846344c4b9ee61b52610c3930c8a0d4c0128ff90b4909ce1bc80c90b4a16a42d5851707423a3c627418983120e3c3718c6300f616942e48c4b1e5e30fc63782590b52145c62c80c706fe3d220c4c6e318c631a41bb818904e630fc63785a90a2e1b8c6318c2118b23aae1bb80591e71313e02c830a84e716942d586e318d20324755807b00b21944020822d046230cc119802303b602e41398c4b04ae096c135808b030622720c4c6e318c631a405b80b518b20b540c48c3f189e31be0dd8c16989f1b8c63182d506ee0324755807b00b2019c2f485fd18420c2c18485170b4216ac627825f18660a8c60b82191fce054c00e802703b203942028f9b102e0a54637819f02ea114c0994c4f86ee02c434c869b0f161e3439086d3189d30866318377019201ec02c870d0e1e1df43b3869d0d5602c412f8c330546305c7ed8fe6831331a4064807b00b201041188c3303a2076c610803500da1a0c3c5866f002e06240c28f98989f0e841aa833706ae0d641128c4f179a08cc7ab4bc1818e02f45e04f1980b23d8261bc0b10d321e2c39083a08dc7118c0e1807b00b230dc1c785a50b5617247978f0b1876311c063825904da1b8c3a286a101620e146294f0b8c8a3fea61bc6450c9e194478585a50b5230dc1a78353004a0b6405c8f7f06e530de78585a90b4a3aac61b8463038601ec7f98fe701ca3df432786510bb6311c2978259185a075c78c8c129efb3c6c75f4f0b9d5630dc23181c300f617c432785fb0726314c7f984231fce102c24984cb152130de23181c300f6191432786511ffe16942d48f7d069e3fdc1a98355187a30e401282cf1d7e3c2c2ed8c370a5e3e2a7becc5f187603241bd8041045a30b41388f7d188d3ffe03d818106ea0e4c62f8c3b019201046168f7d188e090c5e28c13036e068c44e4ffb86a600947fc4f2f8462008c7974ff98c8a3fec1a74f2f8ca2) (ReplayFast.packedGroup 6 0x164c00046a18d0e1a84291c00107733df42d2406b8a4601ac0dd8687071a3052035c06b000201ec1dc8aab18551a4602c86cc8773148c03580010306060432283b9185e302c3718c2d05aa2a941308c2704861a445de4bbb834622921dcc06b07720002291c523177606ec6084bbb8a4601ac0008c2b155f01ec555c05904c602c434c869d0f161df434186c9155a1b360b28069000e0832350c26300f60164058869d0efa1b2455683990c9e132c55586cd0d4230fa556c059041a3bf40e98c08955701ec02c826301621a643c587210306191425b8b4f0b263bfa291c06b0002016429180ab0376302c29286b90425148e2f8806b0bf2150400081830772302c0b28523072230b416a8aa504c2309c1218bbd03463ec2552cc0b02ca01ac00080b51e36060c03d805901623c9434d81a30f1a2ef438a82431fbe309a291cc0b0732191432784cb186612dc5a7859916990ee603d805904c60ee2035c18300f6060402c8645072a0e3c343806b185e305462a852318a2097c7b080810d23068c0db88a480d70e54343838f0c9e132c0c1864500d631647818c108d0f070c637406b871e193c1ca84cb0be217f4155818300b219143488c33181612dc0b2887d039e051c35d8b230efa10043438c3100d605bc0198bd68d230e3c1ca8f1b00b21a4460b8ffd02ca068c0388bcd0d06090c3c58c3f0d8a1c2612f8efc8d230e3c327839509960e4c0c1807b0c8a1a4412f8aa50e123c0c609470985aa1c247554aa58a2e147c2d085c704e208b46204709830601ec384870b0f161e3434186b70e2a0cec1ac8a7f045e090c5dd8fd3177129fe6068a7d896e3c22348c05901621a6434e878b0efa1c8438686c90d22313c00a82148d23163c28b851f0b423f042d58efe8c73123474045c98c8a0dd42558f4f0d223152291c5170a3e16842e38c6a87471e3438a418986f631620c2c0590b91060e0c48183017603140648c15071a148a0c1cf290c720e8c0c1818518aa036c62246399e5206240c286390da51e762f885fb05461b56221841e8da7191425584af0bfa17c432784cd08260aaa368c0b118ea04f2348c3b1069d19ee05886990d3a1e2c3be86830e1a0c242e4c00900d9060e79486450312061425584af00f601642f885fb030624cc1d185c900023d3c34782610d5602c4348867b18bd1aae0c082a31e751a4616a83ff00b21a743be8fbc8d1f010432284ab095e17c42fd8c3d0cf7130c151841e8b93193c2d285c906910e8e0c281890c8a12bc25583990c9e0d2622184cc830706140c4807b00b209cc0008387069219ec1d1870d0efa1a7405881bb0306175c6094183830a09cc000838700f60d2433d805903120e8c386877d0d3a02c40c1818b03761c243c5868f03020ccc60d8f73010200c40438337036e239a1d1c3870c8a12bc1ff805907460b3c16a86911eda0c3a348c64506a519ee1318c2f0c73036c291cf1b01710e8e1c383a2869306141398001070e19140c484ab096212bc1ff807b00b2148c1a486390a4a1a4413080b10376302a31cc059030a062432284af07fe12ac25882730002148c1a483870be217e42a0807b061e19ec384818b030e1e2c05886b70c711a463228f6d0a4a0d4c613802b046119ee1c38f53061e3a3c1d24349870e191434c869d0f161df4390870d073e0c241878355059e0d247b64523830a09cc00083870be217e42a08645031212ac25884af07fe01ec02c82d506121c24386878b0efa1adc390869d074a148c0c58187016218e61318c428a4716ac2ca86aa830b0614794418d939616644e74185831206341ca800106ea01ec02c8c11037605940c28041054630e431c8be4830b06240c68c1103760e54000839106ea01ec02c8c2b04c60614624418d9e5206241c6818d072a00041ba807b00b230540dd81650a4601041518c3d17d218e61308f308a4706340c4838d182a06ec1ca800107220dd403d8059185e098c2928185041e075c61e418d831a3ca2113c6ab0b2a2aba0c6c189072a0004348826107220dd403d818100b219ec0c682a31e762f9c0ac8f30831b063433d8189072a00043488261071a0dd405a80b7091e01ec02c864f0ca20b542b186d31556146c2918595155e17442ac855d154a0864558860903a23b5c11386d10f3a1b543c5879f0efa1c843bf870d074a18e421683088da717e42f885170a6e3aac2aa870b04ee1e3411986d30449063633d81890722061c0c68a7d0546304c7ee8be694fb0dd403d8189072a0004348826100b2062c058869d0efa1c3434c878b0e42191416a8c1c8cf706241ca80010d2209841c8837500f6060402c80670bf217c42a08a7d14fe3db433d4a7f83120e54000856312ed29f60c4839500021a44130837500f601640c5818701621a6434e878b0efa1adc3648f7b18851a463488f288d573d4c556469183120e441ba80b500b21a440208c3b05aa0a8c60686df17c605640728fdd0276067c0d18bd90d4a1aac5df804b0f161d9c04d87210e1e0d54785469183120e540008391071a0dd403d80590bf217c42a0869114fe29f47ba8243184e098c63286df0cf93dd67ba81bb177129f6328808106b20dbc53e4a7f98763db41168f5304e22ab253eca7f0b3229f2348c189072a00041ba80b5016e01ec02c818b030e3de43488f750486309c1318c0d02ca))) (q (q (ReplayFast.packedGroup 6 0x2e645cd825f0ac608545d6459b8ca2166c1b7469d80520c1a10ac07f00ba019c2eb8ba300e20ddc058869d0efa1b24354821503a2075c1188b9a8d53019c28b85a10b8e2eac28f8b9e8d4b051407c469f83b2081234cc699182a030c5dc4699819a02fc5e3467180ba08522cdc31706e10ee634f80b084e7115c266421d81b605761c680b881533d64044407180ce2e540668ba280d705b403b406780ce01c4151806b1e523cec05483910d4901ae32782cd02ba01c415180410d4a01ac05483950001057603882a31e76019a035c06700d609ec36f85631edd01c60388f28815319140ce80df1e3a067c105806701523f740e28c1681532f840df8bec80e3019c05680a3015601ac2fe85f100e20aac1058bf717e606fc6028bfd1852000436a85250d99019e79480670ce202a415180410c8a057478e819d0d521a940cf80df07261b4c130800082bb019c33880a90dc60a8c020806500d609ec02c8bfd0d622fe45ef859b02b2057405882610442301c35b8ebf0b49057602c8f008153019c038c06b00b217f42f882ab04162fdc5f9816500e21a0c3c586c51e7a097c1318bf91fee301a033c06b04f6191405480410546019c3558bc504e63c740ce870d033e037c2eb86d30ac60002033c0a90546010434c8f290c8a0ee40ce80df1e3a067c7c2806b04f6019c32786a502ba3e8c36981b904c2088410e800110aa20bc2eb8395012e09c4265884f10b23e4c42b43b980d609ec36a8bf904b208845fd85d707721ade6008bf317be17c432785fb072a301421184cb1e2a2ff234cc0a90c9e1a6416686a98c8a067406f8f1d033e0a8c020806500b21a940ae86d3016a0dd403e8f2501621f545f0469981520a8c020806b17fe1b543588bdf02b21a645fd8f2b06fe2ff234cc06b00b219142eb8bf318020ddc05886990d3a1e2c3be86b70d52073c0a084b1096e3c7a054c5fd0be202a43488273818a01ac5f940a98bfa17c413980a90d23082c15540a9815201ac5ff8bf704b6097c1318bfb17f2301c1178243045a175c5f98bf5176e08cc6008165006a3f1c1ac8c1e84e73ca403580590bfa17c4155820b17fe2fdc5f9807f0d2209cc05846918d321a743c5877d0d061b2434847d580b230923cec5b307411c561de84cc8e1b03140638c0e8d4b191435246d580d63e52369cbe31fba3032366c06b00b2090c7a88bb68d4b3c740ce802101d21a9405c46ab818a032460a46a581a606e2350cf270d05175e1c787d48307016403f867d1d5501ae794806b019202f406280a70146029405d818300f601642eb8c1518262ee41218f1b017230341c78c1100022aac38b877d0d521b245568c0b05463f2c5f0469b8a4a2d6a347c5b304d9172632786511e6901ae0358f28871319145b0859916b901ae132806b06ea148c2cd8ff10712172462c459b8a460dd41bf859b0dc61f547a7459b9266317a291c37506f20ddc4998c5280d701ac355852300d60104032826500f601642cd82a30d1e3fc400086a104c202c434e877d0d522a9434d46a1954a30f2347c07b00b230e438a868e8d3701645e08c148d1f31741c78c548b37148c0358041030601ec32282a30d360ee400086a501ca166c36684af0d1e0ffc1308f708d3701ac15185230082060c03d80590d420004352859b0d9a0e341c88c3d18be098434d459b8be217ec24784230b351a9603582a30a4601040c1807b00b22fa45f186e304c22f9c34dc0b115560e8c34d459b80f61914072840b1652166c7b846a180f619142f8864f0bf60e541c786a10996108c61e8be9151e03942058b2904423dc2350c395071e31a2291c06b0d561a8403586a50a46191462c84af0f3a12aa352c06b05461a8432285f10bf61a9429183b918f212bc36a84aa8a4701ac15186a100821c3429146a180d6010403d80590d560a8c35086d3000230e438ac26101621a743be86a917ca3f6c608470d80f60164386826101621a6434e878b0efa1adc3548fcb14f91c3602c8a7f181a2f8c79986ba8da701641ca8c5917ca30440ac84b71f562f440e746a180d60a8c3558041030601ec02c86450da6000435086cd07221a9413080b10d321a6c34e878b0f1a1df435b87150e1a1aa454c83ff095212c45558c1317ce054c0e74aab85aa3f7a54cc30900260b540a18be68d4b01ac15186ab0082016460686a517c51b3663c8c3e8d43060c03d80590be217ec24786cd0846098405886990d3a1e2c3be86b70e1a1a842058a7d94fa2f82350c6450d411b4e03582a30d5601641ca86d3182e2fb4352c1531f561a943c5868300e11b4e2fd806b054617c41ca84230732193c26586ab0082060c03d80590c8a1b3436980b1151e08845a7849516512a3e3228a99092a2a3a369c39300d60a8c35580590d3a1df435486d318262f9c0a980e5081604f2369c69d0efa1c3434d878d0e2a01ac15180b500ca060c03d805905aa3aac184833b0a2e102c1aa83590b423f845da827101391b362fd85f108460e6432784cb0c8a30345f184b708162c8a350cb290b320c3a035c06b04e70dd4350827300020e1c62a86e31e9d1a861ba839906f21b4c0c4406b9e3601ac35086cd154a30ba366c6a100d63c6c36681bb182a2a9606d80b88d9b01ac1dc8aaf00011a8603581830c8a193c1cc86d309961a846058c33096e2d3c7be85a516a2) (ReplayFast.packedGroup 6 0x2a6060835b007a02a2605c037061630263508fc297f733cc1af8dc697eb010c04d4bf3894e2f8e1e9847097b303bc0ca4bd78b160dc25e8c46b1ce12f1602a8205040600ac0938306978302d42d24bbf88ae131a07ac0f503292ef6284830706320fda5ddc203040a09fc14b4bb7818600f41af8088975b06540cc80f708e12eae01a806c97532ea41bd83851c6d2ea672883791c712e9e0e98fc71e2208325d1c27d1d611bae37582909743018c05c4b9f80620d7c043cfc31f5a021a5cec5c704ed2e6e192817880d302f4018806897331a0c7e14b97852e081a5cac1cb01092e4e1658658972310f41e58edc971f12e41cf4b8d85a20c225aec671002a0c2a5adc3950b4d2abe153829f0c092ab636d8f1704251b2e36586de955709e415b4aa59a6a0c746974a9989720732547c1dd040929fe25a8403039a2f4409e4a7d8816050a49bc655059924ce168830a8d971b2c37a82ae92630ef42ed48f78766176a46fc5750e3122e67bb87248e6f3a8427d46958e6e179a0e5c6950d7a072a42cc1611f852156625806c8fab0b7416d86048f3f3f0c3cdcf130db51e663bb874d09751e5e7a0830a8487016412140a980f202a2107c05d041d1e5602e8c508f2702fc7ad418386fe060a35cc05f0d710d9e0de836688430474210479186f63bfa3c7c07f15551e3602f8f7a8f170e0479b478580f23eba3bec0511d591dee0de8fe28ee706f47e2476986f2313a3b3c07918411b1e12f86c68ecb019c74447558c8a3a72036c05900d901be02c806e89f3182427c44fb8c1213ea106c05d0419022603c8088844701f4111418f80f6063a0c8c07b03210c3602f830c8617017c185408580f2021219ec07f06790c2602f83088623017c188430f80be0c3a108c05d0421084e02e82128287016c0a1413d80b604f209fc05b027d050602d81408277016c09d433b80fe0cea043c079010d0a46306829087d3182c1f443ed8c160fb21f5c60b07d50f9e30583e6867f01fc19f43e58c160f92112c07d044913f630484fc89eb182427a44f78c1213da39ac7850e691d3e3c287548e331e4c38c46d98f261b62381c78b1fb119be3c5866e8dfb1c0c37e46ef8e061bba36ec7030db91d363a7874c8e831d3c3a047378e9e1cda398c74f0e611c7e3a7871e8d6b1d3c35a475f8ee61d9238ec7730e391d5e3b987568ce71e7c33947458f3e1d7a380c7010ed11ca6380872885931d1416446c38e8a1b0a3a1c7670e851bd63b386f48d7b1d9c35e40178f1a005a383c78d0e0d1b063c686c08c9b1e6c32647778f32193238cc7910c991c363c7864c8e131e5c32646ff8f2a19322f3c77b0bcd19ce3bb85e685931bfc16440178ce6005a337c66f002d1b8e062806980b201a236fc05d0e111b6e072805b1e1d10fe313843e8dab183c74946438c1e190a287c6110a1d0a6630a82988433019410c463b8c1e18ea1fbc61307ed11ce322847288eb191423a44778c8a11da238c64508e1052e031814a8a1b184428645158c221452288c6110a21144e308851287fb184c1fe43f98c260fe21fac61307e90fee30983fa852f185414b429b8c2a0a6a31ec60f0c791906307864088f3191423c406b866601aa0c4c37903111b4e0338bac8d9b019c5d446c980ce2e9a362c06717451ade0338ba08d47019c5cf469b80ce2e72348c06717351a1e0338b988cef019c5cb463f80ce2e522f4c0671721166e0338b8e88c3019c5c6438980ce2e4a14ac067175501a67db8068848712e479c422f8ee61b6a113c66d0cb108565e881ca818f010c03086768163031c779406b8bfa17c4348806a80ef089c13d406b8bd219142fe85f10c9e3c6c155821501ae02c41178243045a08c414a81b704e2007403580770b363e0c0b8863f071209ec47c88e7123a235449b893908c611842bb82bd1ecd0e261c4864511490e2619b889e816308542f885fd05561a1c058869a844f19141c48227030e24c449b4389871216545ad469b836e035c78d806b1f0622b2343c0d70be217f41558f1b0d0e3d5403581b48d0f035c02185fd0bf217ec124806b0cee07ac0da8145005a026c17582e2816317c478d86450bf219440db80b1185215040008f950ac6309c6068bbf1872068c292891b043a0cdc1b788f6816306dc10a80d70be217f41558f1b0c9e19440588bf3180a3e545db85d706de300426584b706b223cc0358f8281631a1c10a80d71e3601fc05c83750d36302c60b8c0d1772017412f84630ac630d42eb8699182a3044058835905aa1a8c19d86a98e021c6234dc687042a3c6c34d85f10bfa0aac78d821501ae06dc03f86450ca21aa42b18c350bae1a6479f806b1f06237c10f822111723c9412a814d0d57011c759406b808a01aa354c64517762efa34dc0d701720dd4343807f08c60cdc6198c3f179a017412f81a3017e3d6c792802f029a01da10acf1b00ce19145c98b95042a090c11681b7171a1aac138826f034602e445288af1d12164c1ca8bac842b019c5cc805d17262e540dd8f1b00fe2e6c12f86a90d56034c10a80b900020dd434d821d00e23c645cf469b8002019c5cc86450bf217c47448b9f0a821a6a355c067172a2e4c32881b7171a1aac0d18e89043a2e8c1b7835911f11aa60338b93172a06ec35446b187660daa355c067172a09ec32281b7171a068c48e46a980ce)) (q (ReplayFast.packedGroup 6 0xa840f1860505c200b22f5c5f30bd617e42ff906383c60862830c04f01311fbe215842f08622c3233ec07b00be10040e1867d17191fa62bd84f48fcf1fbc3f4842d0fcd1fbe21984290fdd40c629290308b8302dc2e085a4a0bf11f41e383e4a06b074c81a4f7b9ef6130282ec46d032d2e5605f8b94a0b70714205813ca0b3143482bc5ff07f5021e0a980c5010d41560eb820e9ebb097c7ae4fbd8c5e3ef2829c157037a073a828c021003218543098130995b01ac35b4c83995a0d6c6414fd388fa3f4a043c1a3010d413e3878f431d4e3d2c005813ca09b134c2b784f6a097137c28747b38bfe17cc20f479384ba01ec3c9453f8c561eca29dc53f0be614ea824c1bd1979021e01880869ca30f2c72850478c32196a820c58b012e0dca657c1ef0afa13f260fc015000e307a655c5810a191c1e01b8fc305d21c1c34244098812116c3d58409088e32ac82080b7095a00840a68019026232ba822c747208739cc7ce4caf80c6347c657504188a210227dbc47b1ed118f680582068c4f189c31e4f99820a0fb2204c40920823e62204d041081118961e283e488133edc31280631af2391c1cc80610f961f24204832f065215742ad85570a860b943eb87cd0f9e0e6c2ba84d10f8a13d417a87590f8e1cc424183e49f6f18941cc806300c21f2c820841b0f92109c3e3832f0652157417a87d707361f12655c6292075302e1688c0a992302dc03184ad192212aa3d9c0631f6d190e03180611966326c2028caa8c4b1ecc76287b30c86189430b85430aba156c3eb87cf0f9a16542ba8ebaa08302dc03184ad0956189c648c3d3083d056e0ad8c90990b05546424c87992205446434d1f82ca05840ac8d1ea07f19c478b8142995f018c0308c9b02aa328a3d9c7b3016e111c256903d00c6018418f8d7302b232ba3d9c0b7207a40fc28b855d088e0c7c22d85a70f6612b42ca8e60a07f40f422d85570f6140f6314863c9e0316240fd8f011d6140ee032806304fa0aaa81cc4df0a7940de0828f389fd71a243878feb061140d612d820ea0671ae4338503184c619c2817c2d9069540b6235819c8323118c0c8502b838203940a145d985c218122eac5d50caa1762814c34317e5409e18280510a2540960db81b901d2067239fc75f0e7d21a6199856490174094434880b020a2412434c101020e21a2812c84711a2040c52c50238c3639a2810c3cb203f18bc302501d89a613d27adc56d09263d6c2f085df20371594782865aa03316840004f5b892615b47ad90129e67120c7995017836e06d4025809ca007137c80150158c5e1062809c47b09261192808c59109b21592807c58b012e094a806c2ef05fe00b234ec01b0d39028602780a0a017162432c50098c4a18f6333863ca00f1cac802c733081d400e2a9850c9f9b15c47e64cdda006338c1ab8cdca0070d641ad8d5ea0030e6c3cc4fff84ee0b327fecf7b09793bf62238efc9d87115476145e78bce3fee39883e49ff3160432c4f2b9e5604843018ff388a60fda7f8c58f0cb93fbe30c8e689fdb18047584fe38eae1bb27f0c62b083d3f7e69381a319853f6e26984f69fb30cdc2324fd5886a3f4e1e383e69f9f0f1421583e69f9b134c10f83370ad13f2e384867f0b711bee2b9821f0576159c3af86fa8ee31dc43844c2186fe308261fcc3f0acd3f267b2865c856f0afc15b4fad8aee1dda3b3c0311f863eb43b34c4f989e1bfa7e2ceff07c930ce3038c329f83078410c4fbd828e3ede1e5841e9f6315cc2cc87190f423eaa15bc573043e1c3437b82b69f5f194c32781e783ce07a43024fab8c3e19727d1c0291eea39b40964f9b8aea3cea7ccc063083513ee26984fa9f2b0d641ab8cca9f2716ec7c5c67f0f0d302660483088f071e0c2334c1d86f230741874f7f80a204c27bec56306793dee3a687768da3016c3684f7980aa00b27bac4e51ee718b43024f6f84de162c04782529edb09640ea823504453d861c3851b06153d6e3a087a70e7e1d7c2c985650bba196a7acc24d1eab034c04e4e759cea197a7a9c96512ce152c4af4f3d9e7a0b327a8ce730cb53d3e22d86429e7f192c7994f3d843a1332767c64b084e3b3a79dc4d109ed3ce61e2842707cd3cce1e28f329e6f12f479ac74d0f4d3cce2138f9d07ce1cbc3d14f2b82420a5a331c6630c793c961e98472826b03a40ca412f826a006c0974f1f8b26197278cc2f507f93c562ff850c9e270f3476e4f0f879a0fd2785c6670cb13c262c085da9e071c2433f85be9e0318042894eff8e621dda77ec6271d853ad61e683f69d6719b42664ead85ea0fea74ec44b0ea613d42f083e49d270f341fd4e898ab21432738c0970371394618083fa9c7318bc2114dc785f634d61e583f89a5f0bec1fe4cf38cda131238ac6690e2931e6384875f0ad131d61e583f698df11341fa4c698602144a632c66d18bb185432c4c598cd2196235ac6b50eed314617d8eb4989f1cbc1f34c4b85ee0dca624c66b0cb1310e09283fa9883138c270802c987f1d143864c3b879a11c261cc11b07ed30d613882cc986726c47344c3184f20aea617c127053530b67348c2b8cf21d8a614c05d0e223d0c7838f4b001a19c2613c01b040130967b5870a98430b5460fc30b183b1a840364c1b80b6102c3c58ea90285303e0d58084981b18543088206818303041ad803d0111) (q (ReplayFast.packedGroup 6 0x2bac2bf8a2aa2f7071c7fe517985b20d428bbc70d1ea3187c2ca84951ea127fe2bb857913fd2dfe24990c88e7b1cd439e4a2396fe15e42ba8a2296ff2dfc2be8a2a959f121423d8ace923b121c23d891ca1db124c876517583de251a8b9d17308fe11ec56e517396a6121456951719d8245be2f18290a2db0b0c462516b8c5a139c30251698096034c04c5167893a124c59b5165a2c62d4c240892aa2c711ec2438920a2c3291c23f8a6aa2bf06c41fd515d858a0b0c45e515b83de25128acc49d165d153e2c084df0a9e14328abc62b0c09455617280fb07f540d681a88fd090a24aa81ac48d090e2b7256ac0cb206923d656a8485090e23d256acad5091a248a463c8c7148e123446748c7890a121c4635153879a015402883faa2a316648968f051f55198e2ae86629203240423d84811205240657f848712013ae675c8fee9ff715f438c47599ff61d628a7c3c722970f145964e818916452a38fc65b0e3e12ea277c4ef1d0145362bd82e71f89452e23e8483122d45261e38fc4a28f0b9c74e51438586450a8a2c47d0912120c565514383de43f28a0c3bd177d44468888758a27f125432d513d8c5a0aaa7e2c60b1f8944ee305913b0eed43468688290a2771cc484751399d7e0b3289bc3b70ba131e61d985550ba11c7e1cc858f0ba113ee2a1832684730b9c2b8860b0eee1bfc63c871f0e9e0d8411c84fa8bb30b7c2ec51358e121d7c89651338a9e41ea898c62d0a6d44be2148433165d27f62b789fca25b13642cc8564a25715cc2b889d4a253150c7f885d0a24f0ef42e851258e9e13ea56fcadf0afa15ec4ff4adf944615fc56f49fd8ae615c44fe51238bea11ca890c0830eee1c7c1b0511f8ab2143a88ed11d223e23b42428902a23f121c2468ab4a23b1224241848b11e5446e026809aa23324342468abc898b0e2c26251178ae215bc571511581aa026a889c7e91cfa3fba888c73107d9443e17084e8a21b137c2a7850ea2174034286510987160d3277fceff07d9441e3158536a20b0c9c024832ea2070f1c1e28b24a20310a448850ff8c32187c5be4b3388522cca87ec4d30ade43ee75084f6a1f30d8c1c583f5079e0f341a950f78c56150287ac113005943ce53c8eea985b30b460350f18c4212747b450ef9e6a12ea75bc4bd1d6e39a2876c495164943ae1818c42a1d3181c3048a76a1cf00a400f813096ab16645aa50e5803e081a871c3d5005943860a3908aa13f184462448d5a13e235286fc62b08314376398875883d307a40ed850ea18f29548638a5ca1b70f5c01650d98a92408a86bc5ff0be6106286ac2f72005434e2ca85491dd543462f283e6a19f152c2dd50cd87261692865c76d0b7115462a89008a193187c2ca865aa18f297c7ad8a56a18b2c742ca8b1696e3164c2cc8b709633164c2cc8b18a187124c24a8af094f3164c53c5013878e404a860c3d70c092cc624e8b30a17f039c1554e3987ae052471c50bd8b323baa85dcb7709262d8a85cc0cf186d42de33484ca98630af46184a9f95422fe454f50b5855a209a859c26f04ad3c2e3078f0aa1631cc43c48feea15f191432c50ad8b263baa855c1fd0a2542a61d9855905ee0caa853c6070c162982852c4df0aa6143a851c5951f55238615e82c511c1428628f8ee8985b18642a48c2ca13f0af416288e6a13b235c1608a3ca13715b45c150998f0239a284ac179063605d2835c0e90265218e2168862a06f1d7c6034c798ade31e253cc59914f131e62698c78a0432e2c2ba8b8094d328dc16088d0947710cc2138a6891ab28ec16088d4a02310cc21a884c977b01545de4a7f837e29fa121c0c9048519f61c2867c9fd703247f546fb857e1bea347c0cf0d1d30760648c1c9f7b11047de4c1b838a306a058c25b0161060e064818289f715bc27d41af858206ba7fbc483206d3f5623e8fd49eb7164c7ad4191838606427dfc61320413e6e06d8fbe981f00e460749318cd224c247bc58311ed2e7e0618b9e8f2303343c8478f86fe1e3a7a6c3751e991e36130878c8f17017c3c54f3986ee41aa61ac66b1869301e2b6901097ff035c13b4bf98a8a3e6a3aac4831e71019e033875497ef01ec03f8bff17fa01f45fc804117ee3fdc60385f90be242522f5c52b0bd5425e2929032a12b14942a087d0a1270e6c25d50918c1a0af4384423d83de08f2847c1051f9d423621e83f4a117112420d5089804e006c10350818aea13d27e1cc1f04213c4631682ab10b3180429e40e185a200dc84086831e4e2f3c18580af042500ce0ac80e10066216409d80ab0146084c7888fc290b300cc3568ea71e0e1a2410980a510b1421e30182aa9f67011c7d9508585a20c3204fc0d5013d420e1c985a2a067307c819508182b201ba478c47d11e113ee17384fa95c32b8484085770aea2b7a840cae116fe15ec5754ae18ada15c42b78ae0a0ff282c2bc8b1c91e3122c24488f0a0fb0b1416389e49917347c64c8151191541ee31684df0a6d41e60838f3295d32c6c1738ae88f0b00c43c2502d81ee40b283bc4b9074908560aa80e5034602fc10a4bf581a22fd283ac1db040941ce1e68472835f12040d750718c0a1f54837c4e700593ba630c8ee90cb541b62418433186541ae1698357067541a60b280c51f8508560de82150275419e1c8846d0955419644c88a903de226a0f1c0630552) (ReplayFast.packedGroup 6 0x43a27d1c02b1f45072e0af81ca9deb016c77a4feb80b6413a604c62f24260aac863921a8f2f14943cb90308ef7054c7f58ea70ef6004c0028c08a4c3011c7684ffb8c123fea92fc4bb1e6a197a92ec6090e31496e13780b8a4b318742188e68a3ff15248ff46b389020f1c08183e70d6606ba92bc44f099149562d485d095db49545c5857715d949562b6857115dd494e1188254a167206c15689568117022c8595251872e43dc254524f82921eca926c14905554836904920ca4970514155519381a202728b0d19322c1492627082f30a19452623e9148a3e718648f952478a6a1812922cbf30171490e1e6924187a2067291fc4e303ea143a0f4c1e90461459e0dc81b701d23dfa861c05302612d4e8b390c316a548f60c9802ca47712a41cb523989c6447a863c62f218d483e0ff920ea46f080491ac1d91db13dd613e8f748477087c11d5191a3222882919c33722a1430631590c095bb2b74586848515792b76241848915b9447e2c0911ea4631914904901e9f1f3e3c34d522f871a12b2916c48f1e49407e1e9901e984f3e9432c4b2d804e309a564cb2d15922d1a7d2cfa5036d48ae16c802ca4530d4427082d90a2527ae16182bd13d52ea6219885087030e045d44aab857a2aaa913c619186548962b18222a447009c76f522185be0d2a90fc603052d48760a582aaa35f184490b8611241a46ba90dc0630059429e30690a6a3e718848f9521984323b628ccd19908ed37d66f18cb51c3635ec3b98df49c3f387c6f38df719721dcc6bf521784fa407a597c34506d5064e1ed8193165e452e7448476965f11c4239834d03263a92581cb2f22962c0a907ce8504fe483a90ac62d24121812909c2ab242303cc302520f82220a5a906c62f21813fb67f6850e85030444016427f84fe0a040164e758c3239d47f752098506482220ac41508221812905c14502ed4826142802ca40f06c40bf50c3892a2cb257fd0c315fd481608581b2a40718bc1eb82850c093eae736802d02260fda5afc6611f562d7c2498b72a377025c1b74aff95e6127457f4873a37621f424e8872a40303ac0768604a1e311fc87851ff8aee30ca8fec08b04de094a8fdc019004a0184183832895d70b0c57551f9886221b2502ca05085210dc41a4a05940a10c441951f7878e11f439c51f5941e2854215883ea3e7187c5a151f183de25428f7c4d30ac947b61de832e95930cdc56451eb9ec61982595c3c7078a2caa894c6190f021e848948e68a3d318b429c4f938b263e4c7f751e788ae1c528f2c4430e29432e3a990ca86930ec433683488e731ce438651e38c42116432d4f919f2216ea3c1c621093a0f243c1865a9d8702d425746658cca3b0a8f0c3b104e52cbe1e383c915f922064408431165d21d621688749d9b076c7664875887221d28efc42d15e93fce08d8ff2a27319ac89c51dd8866255a8edc5b704d5476623f8ad8a3af18ac302906f89ca41ba358c58305ea1ac28ead16b0059474e7c4853688b311642074af1885a10cc57851d1885a10cc50251cf85ca0ff27edc56f1fb54736216843910e1472e21e8c7498f3160c63c4ed98c5e3b628e4c3d51ee9471e2be856f145947161e38a54a387151c4dc51258c124492505c57d0ade282a7edce691cfa3f6a39ec437085221ca39ac735081d119e39e8466a383260c23f89aa8127024c0dc443f8cce10fa79bc74f0e95289679b865e9447288c2b685730ade28928dfc493092a2caa8dec081036d46ee249849510e1159e2698566a03b3a8480e4b01890611ec58051b985ea463239ec73d081d2a561c985d906a50e9e1d38a948e7f1cfc2b243dd80560f728a1c3eb21ba4072892d1250dfd2b7e304914293fb27f456f50fd8c1243f28dbc2e50cdd46d60da81b72367012c09851b1816a12b28d7c3d51d093b8e1998ee2a35b10dc41051ab87aa0b8a38fc7490f421c7a8d4c45d0659469e1c8834e9f173e2c7f750c787aa181252ec38b069d295639791a707cd29065208a5514ba0cdc86347398e72119a8d3c0fb052d1c7e31084950e3d469624a90c88eeb1d343ba51a385fe14428d0c48915b5467e38c87a10cb53a261c8834c8e0b137c883466f8b023a22174c66f0e0a0ba28a2c4df0a2144ae26f8553221b18b429e507f8b0244327b9c5810a292ad68a28ab4949b29342bf85711415293655c857313ed27868958a4d13c139de1e38e76956b2ad4242847b15652ad655a847f15fd287630884df1ee527ee50e85710ae627ea50ecad90afe2872506d07f0ada15cc506519d890611f45a9519b86860daa8ccc3910959465e23d8b02a32b018c030817a9e2b13642c8856694c70fd432a8f14908b12542498a629087210c422843114c9210e21c842d108529362bf8a4ca327121423d8a44a32320fc2178a14a0031214800508d8b26411a798c3371eb528061e5908c93ff27fc2b885730ada28025b0c05b1e6128668c88b610ae628628c8c56d0af2285a8bed17d0ae615b4517518fa31e15c42b98a02a31f28b42bf8aeca1df125421690ef208d463608d845307f9462e08d81b89d77165475d5189893a411a8c3c5950a9216e28c2c2fb0a9d43562c390d49dd312542168ee8a307077410051818b2615942ee865ca013155c80446d588b61b528bfc495097545f65c5857914592bae0f78ea29457125476d49ff93fe))))) (q (q (q (ReplayFast.packedGroup 6 0x249c2408b4ea5930b1c2438718a19f15d486752c7896e06fc0e74e7d8d560b325fcc889073621825e4ce7d17f11e163c28bc8a2eb45d44db52c5808605fa80ec56f20394b0e1ca8536a5832c1c21c886a910710cc21b8882a57f243408288d8a57b10cc21b8886810302040dc4f638782176a15dc279043e0aea723cf1f1ec64132603c5911c8e301a2b3c2650acd4aee309865886a70b7c2348352a57348040164fbf8c260aac9098fbf029521f6787887ca56f04d423b423b857e08ea74ece9d21314ad6302829d0a814ace2c481fb20954ac62c4850ea55f0c041fa520da41a00b2956c44d060d35f60e081c31af94aae0e081bb0386353264ac05900b6017c64a52a98c5e051c20f51938c2642ba32fc493208d116631084590cbd010e02191929fb30f247ec5097872a169272cc5c7210538ee2c385149be303a407684729bdf0d141714ded870e425a28ec51d1bde38ec2928e588a3b14746f6851b1be1147628f851d1c794a9e6658cc5199a0e1c0e982d10f2d4a8e95092a2a54b06ac0d28d8aa547271c4e9854513994a8695089c50a922702950c5470a96272a94fc047230532660aa816502d2326294ed20102554a6e0f38228a5330e448174467879211fc23352978a5e086294acf1d07114a4e16a837f06154a4622683f6990b057c68f8c84a51f0df41c38d069df301f412c82351df14a360238207040216242864a99819a2a62945c0ef02953abe0228eaea5130114098528784061a7c942c27d00a20a5a941cc29061649fe0078015041d49f62f58ef10a253ce62dc8f391e99131625184c508e149ee0a3817ca4ef0ab44ea527586ee0e8291fc27f005a043414b523589ca14f28fac3c5085242c685883e6a24709f4865d235243142863048c330bba43ea82ec12108a60fe27e8c1271d953e462ff847308ee0b847444a219f2220e42198832907f283c5108435107d3e4621c8437140d281650291f49eeb18547ba4ec58b26432c8264e4786ae16e2691ce6d07e9322e8518f6317f12ab616087188acf134c3ab875f0ace13da53ec5930c323c7c3d2867f1f211fce74d84188fdb015491547e78e921e8425d85af0cb51f963f089cf0fc715dc4c447e18ada15c44c5479d819e1e723dec0591fa11eee1bc840517191ed606c806102b91ebe1bf82d506111cb6077905c8d5b071453e4643873612fa204c2fb0b12400a019d27700661f0415692870f5500ce3e4927700661f043e582ad01f63ccc3e384530f5501a691f87ca806702dc25680310f96018c030806902f600cc32186ad0f6a49f420446ad885e322a321cec50fe500ce031806102f600cc3d78439191500ce031806102f601942168c8b24fa190c7238df31af2348c850803284231c3c753813c80d3008400c806924de04c2034c06924fe102410887e10fe6018c03082ad02fa1eba108c06924fe102405b84ad0fba190c3e5806500c6008400c842d1c8e37cc6bc90a10e5a067c0958197029a36e436d86ad1e0e2ab410880a5000e1e7a396c7cb085a018c6bc86430e5a054c0de8fdd000a1b8a396c7cb085a3782034c0b7095a1f9c396864308120f3423987cb00c601a43f187bd0fca30e46bc87b502a63782034c64300c601840108019085a01a40cf817d025501a61e68473004201a461c819480d3018c6bc8021003204ac0d88de11a2e054c0de80688e5b10241e687e10fe61fb43dd8c390e591fb61e684730fc7008400c87e28fcf0f3405b84ad08e61f2c0188021003212543f087e70fc7067c3f1812a8fcf0f3424a87bb187249f41568ec524e91f9621287cb0fd610bc61c87b48f5b121438c47a7870e074c3cb403180621f040a7927a8e5b0ab43d7414f855a1eaa018c72d029e18bc941927b00621f2c73a85430f8e1e9c3d683c70fd91eb61e287a68063053405b84ad0bea02cc0318061004200642298edd1af232cc61c809b032e345c6dc8031017a1e7a396c7cb24f618bc21687c8829f1f2c93d862f2246053c21684390fce1f8c3d7414f829e448c0c092830f8249ec30b87e30cbe0ab43d0872d0f591f8e031806100424a120a7d123030202dc31784ad25061f043e5927b0c2e018c030862d029e197c3d086f902ea3e8407d87e51e661f8a0a7c63100ca018c0308021003204c422e8df31af232cc7238d39029e42843d851238c5e02dc2569122a50f018c03081748f73120c24387b8a12712148494491830e1242942c195023605de2298176a50718bc3e484950f954a063aa80fb02e9428629290a0a47f125420447a78906018494087a10f4e112c3a683e5247e12ea940c6170cbd49fe3e5849509261fb293ec4950f5d49ee31792778f9649dc20487dca4f30bec3375277892a1f2293ac4950fe549ce78d8658a4e33a843f4526f80c601840be503b8c5e40ea936c48f1ce930263178f1b00ca018c00c80230f66107c2f686031811498e2299262a4d7019403192698c0217cc155467384f219ca2b3c56703da086c12845d38b0a19ac13885d2a4cf116c76952658c5a40ea82bc58920ae144a931c2fb1e1d48fe172839906551fd617d90028fd70ffc3f387eb084e1fd290dcecb040d1a3e12e868e8703123c1c051ef812e2f5a7a6c56f23dd159e2b785669d0319b426549019d022402634c58718d1303e05f8c0e8a47148c1bc8f4ca1d3162491f504f8c1a) (ReplayFast.packedGroup 6 0x33641358e9719aa102c666426b84c2336412c8cc904d61dea350d053198e02bc052854301b631141c7838b199a3364667851b05aa0aa463e8321854632f40ac86a0855307841548320a0a709641308cc919b2036c1c78c44a07f147c7e1464187223352190ccbd19820d8c06b80650432145c3168641007605340bc90950642332c6688ccd05a20de4185870f1d4e050409d840b01be335401684e525864bd27f2c0cd25be41dc39486ae8c83335c0238049228a012402392d5197a33040aa807310450aa618b80db19ae0a84154864104323f9402392d5053245144af903d138e18dc1568cd302e2208a7f2c2190552036c032803b028a4bd4016838f09ca14da320ccd7003a07940ec803b25aa14440b88cd30c8218dc4e34c1d86f200d424b868d0e521a0c79380c91fca33642d7851b074a30747558ccf0722125466a4fe5872a33547e3c035092e1a2435e8cc1189b03240b292c68f7733040668325063a334c66592a709720a8c65e87bb189a414a372c2d1019a0de402f87250e523d0c18585171f82331c03e826106c63fa2360ccd7096e0d82342c2d50615003618e8cca8017002c006903e86cf16cc85c4363837a3cba135c07d199a017c2978cd7017602d41b18c7d01b24bd46688cc119920de42db8259046a09ac13481bf0dca3354394905520ee334a1b1c1d503da33342978cd70a2e02ec05a803500da3084342868b199e0d9c3608bdd1992096411a81f104d24b542db82d919a20d8c1a6436781b633449778cc101b6334405d80b5006a145c03e8ccd183a125c1ff86890d7a0d9c05582a3197a054c2058cd51fca12b2078c0f124210d9e1b38f2f854632f23bdc0db19a24bbc6668cc101ae31f40a981bd00fa016406d8cd1017602d43bd840b1f8e0ffc66a86830d1a1c0c394826119b22d6c2d58f2f09593a361bd8e8c9e2f004c00a813d1e2e19c2008c70f0e223a9c783813d002219c297ccb8f19994bde28b851f0b4e171c66b52f580c2035c05c46a186161a847eb44c3a5ea05fc26192ef19a1130e1ba8147199a0e1466a84c309594bd638d8ccca5df0de46664f798faa3de282ac1bd037632f465f81711733104c9454b8f819a017c1bb807f00c22e3c664929720aa1c947a581bf037a06ec66a8cbd197e03bc5cc9077177b334c0b88fba973316ac2d98cd917823a5a5c7c0cd05aa0ddc03080d7063a3e545de8cd525de2e640de8cbd02e2334c74b8b8f19b21c947a1830b0a4a4bce1518cc497334bbc0a6831d1f2a2e64066837709722e3c978c7270d7a073a977c31d1f2a332c06b80cd06ee0c9401d8cd300362e3c3928f430f5e1eec1ff814b19792ef618e8f95019a0ddc25b839f0e4a3d0c5de87aea0ab0ddc066805f00fe4a5c82a8cd5037e12dc381872125dd415694b837705aa3d0c18585171eee41540de8cbd05463314292820d0dbe33640e88cc716b630d41145055a52e017c03f8377019a1c0c3908325019a0ddc6699055171d4a5e12c825b04ba331c6628cd903c24a5a977c379073e415618e8f949edb3324067825d0b663f041348235198d08de11b83a4849f07840ec824f01ae007401d8cd721d23d3c138821725453a6e6638cc31992093c11a89488e370e1438d8cd4977b10045ccc32519a5125e064806c86c3033c2db83a4846f0e1c3b48eab061e08dc667849706c233523cac39106a51d7603e90548e3b084c3ca8bcf00062e622a6c32319ae16c429283870642334c31b854d0eba3c9c5e7871c8dc30c8c668468f8e5a1b84347472d8a4a0e1c7a18f770e3b0c2c00a90308e370de43da8cd08e0339bc4e946d7837e3302058c0b1197916760de81bb197a15a665f81b90e590d862d980cf06f215a41858f430e4a0e94258906706c115a61678e9b08da0d8665f82d78376330211bc2d5199e0b446658009001e0b3c9768cd704ba16cc067837900be3fa42228c370e521c0436b8355074a08dc2ce85170a4a331416b8cd5253211a45de8cc31eda3f0466342d7819e16cc1d2825d0966334c18d87bd18f908de24282d505a20b5c00780cf06f2017c5d7857106c21c6c38e87450e1215a411b826aa5db1a3c28d85b3019e0de437086e51e861ca47b0830f0f3a0e9416782d5092a0d546678e8919a90616388868b030a3d8261cc3f7187204d2975c583202d4ba67588ecb25cf01440964b5f8cba18645af52e590764b8e2bf885c994315ec4184bd5886e10e45824a219a9212cc6a6415b82b632840ac8d4a82b705ac0ad483f944220fa042c0c306b20ddc5ea8084a5c3184430a81d9040d4b7e0de8405028141de1bc90768ecf015418340bd817a1d9a19ec3571a3e158c39183a3067949d602981329a3f0d5c93a4bd597aa0e82469c6d11fd6004c184480d901a241c08288d2990f120c24388a0990b347c6428c86842b36d46ba8ddd042a344a96ec3cb22ad38ee17b8e3aa5b70e6c26052d9878a10a41f34715889a1c527efc2fb14011cfe2268d2e88cb0cdc2b8873f08c9360e55687a09a4f17dc30085369a4b3f7c6924cef99de360c0d28d26a5af19ac78448598bee216296accc309e6332a0e6c1a303994b4e7a1830aa5a3161c28652cf80520f640ca8476a59b2434241892a920b121c2418904a3b30d0c2518470969f0d0c1b74acf959e47645a750ab8b120c1485552cb84aa034c04d491d923a)) (q (ReplayFast.packedGroup 6 0x1c0c7a5851f1e0e1a0c7a18cd70612100409c8cd281c333641c98ccf072a335416a807f00be4c1c1ba81e1198e096436b8f4b1e860c242058f2e814f029c62240b19de2330a053cef119863f04663877b1e5d01be66b85c5071e01bc2d18cc480df335c18f832302fe33040378cc918fa4bfc669816b1fae1a0c5e78f27062a332c66682d10b8a0e3c1cc800b0ee632f4031814b07fe1b7c1848cc7015a096c0b292ff0b1e2ebc0538ccb006e41a437186890d161af437a8bdd039e0abc133826d090e0b142bc8fca814f096c0b292ff174e330c0ed800b00aa48ac6678ccd06fe4c1438e40a3816231f2037ccd700de33342978cc5064631f428b83151996038465e8063032101be1c78cd70b8a169a008d2ff19924c1c6688ccd014e029465e92c30022102c66a821d00ca331428f878f042500469618cbd25fe33249838cd1199a029c05180a500de335410e8065198a147c78b8011061501be9618cbd199a029c03781b32172019428f8cc480df1c3c3898ea70d1a416c002806e836702ec9838cd11f1a336405c8ccd07163d8416a8cce8323036c7c6400b805233340e48cbf00160dd41c2837f06f233546678cd108da0d2c1d89066827306441928c7c81df3d0c7bb8b5c8017002c66a80ef197a0c8406f820f02720c440c78f70827303bc65e833b0272002c66a820f00b60c8406f831103650cee0058cd5041e03bc65e832101be33040de83111de9083e01080bb260e02e41c68cd08017002c66280ef197a0714666840b0642037c1078f7100fa1ab2107c027041e145c10c400b999a0cec66c852501de32f40e2840b0642037c107800b1ee10cee1888cc1189a03bc65e81c5199a102c19080df02aa1b42188c02700fa08c466342d78a4a0ad6614927f0621072616b8cc9056a33140778ccd197a0cec16b8cc925fe072216bc2d719b20ad466280ef197a07041908c4d067e4bd47798c7c867f0b5c66c80ef197a070403d8ccd00b60c841ba8393072a3fa46678cd50e260b54205830886771c6c63e877319810b5e66682b5198a14941078ccd070e03bc65e81c1064201ec02d8fe90e26111478382b51756331215ac67d030233340778021056a0a1407c83db07ae07241ba838501723b0c66a41c981de072215ac517041f33340778cbd01be008405d9307017233441c6838b19aa306c66741c9997a070403d805b0642037c0d9c3b91d4e1e7a0c8c06d000f001c106418f837a3302077cccd03663364010818f017202ec1518cc501de32fc1908525070e06420d9c021031e02e405d82a3198a0c8401485a90b4a145c2d58ccd0366333c1a68355077633441bc83a11172084a0d9c021031e02e405d82a3198a03bc65f832106fe064616b9282831f33341518cc50366131c66381d706ea01740778cbf00f60c8406f8baf039233641ca839319aa333c0e1846305aa0ee47a58fe9041e0d947a186a90a42149c0c8818f0f5e0cfc19d82b3056a101c2b086388393075c1ba80ef197e0c8481885250d9e1d7438981c31d52335416a8391199d06ce15180ef01e64c1c6268cd1071a0e2c23c81b3018b031463e41b3997e4c1c668838b199e0e3466a846319b206cc0e483230a7507266608cc5260e33446668525123607241d58b4c9d530dd4185416782ce3f5a626c02101764c1c605c0b9071e33425d5c52516b91fc65ee90528f3f4bf409d467d804e0862190c67d0642336413086ad8082331a0a1c7f102850c8606f8321072a0e4c6668cd5199e1e7c65e840b0d5a1fc675487ae8f3f0a8c33e4743983632f2190c67d015e0294014801b0042009c5d98bb10462331c12c8cc925ea31f466082190a2e14cc666921505460c840b280f7197a00243cf8cbe8dcb14cc923467d998a097c66384c7804e08c224fc1c51e5d0d4e2af92a319ad089666682250a4a331437285950f21089625b81bf091e33341688379260e0e64185870f1e861d0c39287910b5e335c1928cd3098e100424f859708be089433e87f1197e3bec20d405787224bd41c88bab19b233046668ccb17662ec463e8c0b0a2e14946628ef1188a330c02b8fc10432331c013877b06a6078c65e4c0b86f24c1c0b28c0a97570e446668ccb07324bd419583291982171c1c892f518fa0de49838bb317622d6c28b8c0b029a054c65e80631f76006c01480f30a5248523c7c6cf179e1c4c341830b001201ba2f5c38700be098403e818a844b4c1c02f831d1982332c0df8f4683174c1c66081bf1e4631320c1c2770466163c2f58bb317620e441118ccf1d561c2c7af83a3244a14c45d58cc704c2158c3c78183044a062c65f902d25692eae1c88ccf1d561c4c346930704822eac66152259f82086466381d110ab09849124223a60e145c9868c7d261e33147788fc1188a086413b8cc3198e0e541c881d1046600d466c8ccf04c2158c42a8222a61f145c2928b5b19b14c366608b8f199e0e4497a4feb9fd60c22985c40511a54c2612e92f519911e6e3cd8fd6a60f033466053058a2e169a96fc15725bd4c0e28f8ccc9f3709047cd40c5818a3302980c1e704614bfe0658cc0a0a7097482952fd82aa330297dc6af0e260c3a977c27719914b1e754814082cf334c0b38cc0a587056465e521182ca330285cc40b061d168e29785a2a0ab090413b50538b6209b2135c1e1198e0764661802304c2) (ReplayFast.packedGroup 6 0xe4466a85eb198e39fc1208fc71985029e1ba8ccd00ae003463e806d19a24c1c60f86b919b240c4662801119ae2ecc5d88333072e060c2e685cb0cb101b60088057016e335c0068c7d00de173c10e838b19b209dc66a8ccf00da00dc18a8cca80db08cc0538cc500da330c7cd8cc70ac61b1a053c0a70d063c9c3c58f2e814f003463e9069198101b616a87a680af015c662801119ae01b42e380a680db015c662801119ae01b45ce80a680db33340088057198a031466893070a2e335c0068c7d001614941bc822319b233540b583530316331c72c8241199e330c01a806d0d063c9c3d783ff0816100465e8cd308b6052a0c5ccd5001a31f402c818a82d733441bc8233001a31f402c84eb02d6330c1208cc7031701f412f818a82d7074c01a849703e21b0c34540c580de029e66c85251999015e28b801119ae3bc47e0805719a2173c13b82550b120d4c18f8ed280af145c0088cd71f82331c02b8cd9188a33340068c7d0bd633541118391199e158c7788cc3174609c44b1894d0ab20ce202bc5c70b4100460068c7d0022145c02b8cc500ca029c7788cc3199a146c66c819102d5015e98180118022003463e805700c632f40ac81750f61015e008806500c6150c788401180ae150c062853b018a015c2a18c4506ea333469381bf19a20e2c1c686a1199e33540068c7d00fe127c7a482a3002106fe0068c7d00162ecc5d89307037e330c0ec862d1ef2332c0d9803701df1c4c3468496818b03bc66280a71de2330c0628ccd037f003463e80351842333c1c5816b983a3342077c05719b202e4131800d18fa0dd406290331999031600680c480af003463e819119a202e49838375072633346678eab0e223c1c0778c21006a330c7788057198903be0c88cd1001a31f41c98ccf199a3aac389868d0e223c1c1ca8cd506ea4c1c02b8cc50a6a01b40068c7d00162ecc5d88005006e00d46658cc303b23de4150874280af003481f8c7c801b073c28b800d00ae06fc6644057801a015c66c8061181600340e78517199a015c66c806106f202e41c9816b199e1c9416a92d2801b03bc6628f2f01de33140068cd701ae332406c8cd1199a0de405d81cf0a2e017c6608061001606f40e483610e4a1c847a1830b03660c3c00782d519961c0c667804904d648aa0e4c1cf00ae33640778cc50a66036466880b519822ecc5d884b1096e33547c4829d203e12b2077cccd001a335c06c8cd106f2035c66480bb039e145c660825b039203ba0e7cccd001a335c66081d5198a147c0e780bb01ae03646648cd101de096c1bc81c98392412494141cf999a003466b81d5198a147c02b8cd9198201840e7820f199206441098cd10172333c1bc839505aa33541858e8f0f21083e02b8cd900c202e41c7813919a1073e666800d19ae0754662851f00ae336403081bf199216dc60541bf999a015c66c8cc100c206441098cd10172333c9838379072a0b5466a830b037e12dc3878f430d7a1c940e7839f029a3e54024803a83ab015c66c800d19ae33040308fc104323bc41b18cc7003a330c0ea80b900760e3c0a68cd1049e083c2d585b725dd083e660805719b20e3c668839519aa12dc983837525e20e920eac07d199a017c0068cd70176035c06c8cc919a2096411a837923b5015e0068cd700ae146c666405780ae334418b81d5041e4a9c661420f80ae33446668387062e332c168830b0e223c1c0ea8cc501b201842a68cc9041e3d74663420f817209041d6827683ab083c3e88ccd070e003402b8cd1062e332c168830b0e26036402f8cc11f82331c13083631fd24bfc6648c451de20eb410c81d521d209da107c00d0b1e0184005853b041e011c0ec802d09ca44c2107c58f001a14ec666838719ae015c668831719960b441858f4301b2017c6608061228a075415480b919920eb497f85b10fb20d8c12e8f4a83ab003466b805719a20c5c96a8cc3199a0e1c66582d106161c2c7af80d9198e3a6c0ea8c4507160eb466782770466215202bc20f19a633340068cd725da33242d7930719820c6c66581b3044a3d0c66a872500ae099a107c26d0fa233340068cd70b5e4c1c1c3805f198241dc39287291e860c2c18782d5080210146678cd5197a083c1c893091fd109b6666800d19ae4bb466480d70b5e4c1c1c3858f198214ec622826d19960c6c66990770e4a3d0c185830f05aa10043208cce84db33342c7800d0a76335c9768cc901ae31142d79307198206cc1128f4319aa1c941c882679a3e333a077c25b06f2147c1b080ef0e49078e1bc81bd02ae10140f1800f11a5078e0ab81e2801b1b84660800d037e33546668b8f0b3a333a006c00d19920c74136826700ae3352136ccc125f2333a133c00d1992084c66c831d19960894660421387264bd2107ccc1037e06ec2b48cd4801b003466641c99982002c25b84b9177a3352006c00d064a33045c78ccf06f24a5c9838cd3097205a40e481cf198a1aec35f872d17ba4a0c1368cd90a2e16ac84141c9a52e33046698b8f199e0b441bc805f260e05a40f18cbd0392330c3dd8cd90a5e3f041b18ef9198d078e0de84051fd507260058061008e076401682df17662ec40f141b386f224ca0b5ccc106f20e4c1ca8ccf19aa2e3c3604139999a331412d805f260e0dd43478cd907260e546678cd500fe0b5436b9283088a))) (q (q (ReplayFast.packedGroup 6 0x121496d466184ca0e642df4641892a497a31cc5870602492465585ff09c60fec87590f489bb134426e82e88c4f086477884e30a1d17ae33582750b0215647b145e58c223fe22a6c54d0c49173e33591928b9b0f347f945c7823e0bf41fc42378aee08da2e2c4df212e14da2e0c55b0c4d07ae10b81ea8b6f182c62745b1899e13d22d7c66d1e79169e17683f48b4712040c387388b3b459c12b45698912451a0e4c60b0391158e31583cb08311586308900a8a9b437427a4535a3c61e840a8844b25b114b62ab86d48a5315b47c9452783de3cea292c4f71fc60a42290c521171216645c545218b2616545c3451f8b2a2242274d23f023a3b2a263c2c70106123473d823e8987139c11844b385ee19ba148c279057a0a4224fc48722f5125e83182aa88f316541b141ad8e821cec3bb8749035a12f2235c27d235d118e2198940888b051c77381d3241248da203c4b321910eee8918ba2877315f40f787530dd245bc27b438b8c1a120c21a81050716183424181050dd50e2e2f28c4e86cb087c618436386c616ea1b0c3611d2e0e5489c8bc086c71dac739866086c306dc0dc80e91f0a0e5400c836106c63e24256846b0c5e32441b285290716485c7cf806304b50e2e03285ef1db241421b2cb5b0cd60d921b1c3610cda0d8c5ad83658b8e0b321b1c36100ca018c29683630bde0aaa1b1c66d06c21704939436180ca0e54935910d0b510d4e1ca85a8867f18041428283201a32aa19dc1bf09d23af400e812a86730b1c16089f48643182c77f400b8706002a188cca906b2329a16bccdd1ab90b5600e802702590aee091811120dd0ad640682b50206041c42442b590d6040452d42af843e0382154cd191cba38bc5cf8cb484db03b4871426b84fa3dd48ea41af85821ad40d7426981d2065a025c04b2229099e6ea835b19e9026e025809a84c70f6c1ec8e8484b7112420f42558b0a4baa127c02700360812121cc410a2108de1cd85b8846b0b841a842298b063162112cb5516ad088e335858504e2176a109c5110c020a62107c2e70fd1083626f8553234507c69428ba283ab07440e9c051008e05ea0e8c02d021a486a0e7c27d1db107262458103189d06fe014801f025506960d28103020a235a0d2c90b0202297a0c8c103020a23320c2c7ef030a10dc21c8af2831f220c96041858fde061459b418b87620dca0c2c7ef086a2bf20b0c1851a42058464b418582a205646444183964e12545a6416ba37e2d420b3c167111221bc213887a82cf059c39e886682cf10cc431415d82ba35340ac8ca282bb05940aa8c9a82b7425c00041539932056a0a1c2790ade0b140f782bb043e08f40d282908273110463a40ef858e15fc89040e18ada3c52062c2fb07f217fc33740b18b12144a056c66b18b9029e2fa8c50814710a40374099857e28d2037c3c505ce12241f2406d83f204a414c4059a59a122c2438b0c80af46748cb8b0c806f0dac1b880d5013100d630591f6805f162c8dd401596a6196a008cc4904ed00360ec8ef104ee4a1c2a780551d960802005c2d31ef900162c583728007002c0018cbf03720652001c003197a00140068c7d1982054c05d879a800f07647bc4003801a31f46608165054633140088bcf0dbe331c003862f000a000c66080db19a2003463e8bb3176209bc114929b03a210441068cd30156090a008c683000a330405d800d18fa05947eb4003999a33241518cc504b6001c1ff80030d063c9c5e78011006e19c400a830c8023003406e80048007003463e8cc90546331400383ff000a02ec0018cd50826059a001c25b070a1b5c00280bb001a31f402c82b5006e334433d8003092d001e9798007199a00140068011006e0372008c0071992096c0068c7d199a002c0a584c3000a02ec8194007999a002c0a584c3029a001405d800d18fa0a8c6628fd70d062f3c7e18005016a149497b8cd8800b33340058005015a00bc01a83ff0986052a002c005198a001c66880370022096c0068c7d25fe40ca01bc525006d00d6017806300ae0dfc01a8cce80af001c6688011000a331412d92ff056a0b5c01bc51f00de336201ac0071dee3342017c011000a331400680a2800f00440028cc504b6003463e92ff02720de405c8063197a063c3d480591e961ef47bb8006800b01940028cd11dee333c666800519a20194017815d19a900be1bf807f000a3344032801125fe003463e802f00de336412e849f1e921ef428b8035016100be00892ff001a31f405c838f19b21fc40c2400580ca00440068c7d005e335c05c8ccd25da33641ca839319aa333c24f8f2f0816050c3d7800501dd00be0088ccd00ae145c2978cd904ba16cc03692ff001a31f424b802f001200dc01a87691996330c388850903b22f74102823304d101b62d98379001a31f497f86830d1a3c9c394823680af33340088265001a31f47788cc3006a125c3458bdd1eda08640708c44802333240088cd7199a01b40378cd900ae331418a8ccb05a20e1c3cb87a703ae330c7cd8cc680af015c622406d99a2029c02b8c45198a333403685a519b1029e02b8c45198a3344666801119ae171c66c806d84c6003463e93071bd9015e02b8ccd001a31f40368cd1260e029c1c98ccf1d561c4c34692111fad029e1ba8ccd001a31f402b806d19a24c1c35c8c1f19b240c466280a7199e) (ReplayFast.packedGroup 6 0x2ff40d18a98874b1b6c0a08c03080630121bcc64518aa319c5f48c5f080a18dc564434b8c5a076483d8537040e139427440d786f20df41bb8e3c8177078c709400f83b2011c030816d001d00e60ec8b96801f486c0a2900c801b0c5c05d800d054635d2006c00f171a010428580d703b2003401c80bb171e011c97080610f4e0a8c80682ef043214cc28b837900be2fbc6b78d591aa6480c51a821500fe1a1406782591a823d0c7a58d7d072a12ba0abc5b30e0100e6007803901af07640ab821880730b64023806103b248ac18b92e1072617249048a3305ee2e32006c00f03b2011c03080d71de2003490d815704960bbc17b8039010b3fd41a54039808e0e9400781d92436035c00682331de2055c299824925c200e42d58b9c8073018460c8d2b19f6375c10a8039254a02121d2c00f008e0764355921b05ee0bbc06b800d04663bc40ab851704920c6c05d8b8f06f20b940668b9d0b56167c1a687230ed60e943c88d7b1cc612c40a384ac8e471c943918f431ed61a145528c0f1a192e7602381d90d56486c1779095028a3a942d24b8f854635a23f6c38725f50d2e1c9834b0f4e28d210ac2ef201a03dc90a40bb808202ea068c40525f502ee18d8137001e02ec0bc86aa8177003c05d8ecb1f6502ee18d8137001e011c5c6850b017603441294157801e2e3a05dc1790075003e18d831703b2011c05d8bab026e055c0748155001e397472184050fda0434085820705ee2fd410a47ed81d236d463580ed050a076402380c71a263bc40d18fe1143a20140888206801f055c07480df005202ec5d581bd06360764023806102763b9435d800f1c9236ac25c8a99039a067c6848f8701a2031c04d842105ee081a007c0df037a04ec3578713019a03b40748285008e4b840ec83790432145c187830b080a003c6388ba70dca2ebc73386ab04ba386a0abcbab01760c6c18b81d900c21fb45ce864518e231ac62d819d02ae0de410c851717621c3c75392df0db636ea5d8c30f0d0a101472a4ba7837a0de40f18ef501ca36ea5cec04725c207640308ba717392eae5d5804725c2076403082a317de356410c82a5053a1aac7bc8baf81da043450e8206975702ec18b804725c2076403080cb05462fbc6ba8d6906f2017c10c82a5053a2eac07480ed1a822874372807b03761a7c6c0823304ba2fc25d5cbef1ef12e9e3168ef0973f05b409fc0e7029502ee18d8de31ba602ec0b68d4f080a053418b8ddd06f2011c97081d900c2086460c85170c5a0c3c3878ea7027e037c5ce40bb9ba60c5c6ee83790636378c60c804725c2076403086ab0076031c6e180bb19f63bc403c862d173a037c14280e701d203b46a78d8b0dca10140e08de904ba3dc25cecf79201a0a4c1034b8fa0f62e360ec804724352e1e1258b9296eb0b3432a8b5d8082094a1f8c3f11d292d6e3d090c891b30b0415e88d896af121424688a696ab2dac24a8b3c966f078c6ce4af395e635440dd8d4295e707040de8d8c95b72dc45ba4a7f885247e23d8c7b111f6121c56d4a3580ca00b410c83db143928ce1c98219205e0f6c3724a298aa641ea38dc71b13d330945db4933893a29922b2c35d06ae159248dd0d91856038247ec8b10a8e22aa470c061008a4ae2024c049060d10761e9841c91af4464245848911f9212e5138a2f191628a2407c1a5101e041c42548d3858e27a2467c3cd07b604b21b3c37d06cd2336302829701da3de21dbc669076e176c1b780d31171083e24482e72222083a45cc36f20c20daa448c89115c615fc51348918afa15ec5014889a38e289c2b98b8091070f44095487ba55e17fc63446a5850a1a92431c4531e311fc62298f128d67071c21a86b28fdf18242ba8aac8f77182480e4035878e061c01a8c4f096a06ba2e3c7bb0f0103ae224814702f21fc401383d701d61dcc90c41e588663f4a09cc3cb027228042e382ed0fde1dec90481e51db1215658e857115752126014801f026520360a480f88fe3051c0bc927b008a04ca3f7d2031f7a04aa3ecd0e922151f466ce85b31b791ef61e583f48f77112c7e941038f764afc081810114c11eee4378811020e21323d8c485091a24a21b1c59306c51ebe2ba8a4e8f532ae42b68aba8f4f1804142910a8f3f26142ba898a8f3b0edc2ed479b88262f6479245ef8bee17bc2fe860326011e5e84e82bd058a23a23c7c2c5058228ca3c5c8e1119e23841608a34881b0f2424e840c8ef7043c08f802c839b06ec0e645698af615a23b9c62b04b50e161c290b883c703340f1476b819a41da3b4c621227d1d7630992dc8e870d14967423b8ae608ea39ec47f1fb11ce61be879c8327009c0c9472d8b0e312a11ec2c30479171e22985c68e4319b492b471d8cda132238dc37917191c0e1228ecc8deb05b475746eb8c5648d2371c43d1b8d1b862fc85551f4d1b7e30d91fe8daf018493045e78c16179a36ac28524251b462b791428d9f15ec89246c78ada46020c9c01b032508f62be823c8d87185490b46c18c8a407a35fc28322d51ae60288ed0839b02fc0e646b5825604bc0298f0e8d5b133432a836a841301440168f7f04120bcc69146a982ae29fa350c5f5210d1a3e2cf91328d1b0494089906e8d170c8c18e90408a9b13442a384290a991a2624282e708663a72341c11b0cfb114c697467b878617fc8db83e48ce3)) (q (ReplayFast.packedGroup 6 0x4ee01c81d9008e056c7788553040e0a4c0048119021a14ac2988323029a14cc006800725c20184020813a832f0e0c71040a99b42366c67580a91b5d04ee28b81d902760c5c0cb413b84221a5c0e0813a8d2f36c46c88da71b42300420283870c0a0c3c3ca870b0d2e36ba09dc0e50d5237fc7108c550c0a1e5471b800b0e2e3b9409d46a9870e04f42028c671c4e381430282d10f2a0c2c727870b0d2f0e8c005413da5f604f2108ce411cb638a46d98089080a421407282108d0b01f403d8d948a9f366459b8d8482b7076410c80470a9e1a7c61a8047001200e40ec800702b6043429980610c5a1a1201ec03d17291a4e5b68b3f1e662c52342d06f064e0cd429b454f83b2001c0ad90030a9e07ec32a8bff059914ce0238007007205cc01d8ef10d5614cc34f80c70d0a2d721c1c05b1c1a341c71b8dcf04ba0e0c0de80a88d0b00e40b986ab126d14ce192907b0a9e2f02261c62f083e1ecc2fd860302cd00e60ec8039043112e6304860b162912d603e807900fe340a061c0c3019a33da201c44d07f90e7e73683fa830b0b4402f4167a18e48320abc18502cd02ee05d8dc48073076402381570aa6081c13e803886f30de420287010806384472085b31c990de602d839f0816396c6dc8e6506f238621cfce3f1b52392c707837980f60d9a1a5cb6d17062e047ad8b58842b101438d4157800e0764765815a801b0764006821880bf017c1c38f44801b055c0068009008e01841a54157842a001c0068157064e0cd61c785a4842b0764003800d02b600240b98eca82af002400381d9008e055c0b98ef10a9e486a0abc00900ea055c1d680610171055e0068007064d00360ec8219001201d41928323000e011c97081d900c2145c29885570aa614ac2978207042a486c0868121001a123c8458bbf02ae0cd46b88beb1ace35841bd83db036635b47a183570e4a0e7c0668d4a866b09f419a831716a50cd6247827d1daa13a418b833512222c8c0ce8a910172061c1cb8bdf01090cd62148afe82af123c0ab84b51441055e19a8d70801b08540ec80470aa6081c004853104fa486c090869f0a5e14ac2ab8555064a0c8c00392e100c200341bc824905ae0c5c2548156806b0b0401a4379808e154c34f83790caa100612582cc86f30c8c003837306f10f6e04284e886f3076402392e1000e002419183250a62154c295852f0d3e081c10a800d04fa01841bc84e9062e02148d38bec86f3085400480c18a5e07640238553040e14c413e852b00ea0c8c970806105ae0c5c91d80b8801b09f476a8075177e3a2c3028bd1170e08cc74584b11daa145c0a6806109d202e4167808506ea1ab45fa800f001a35246bb8d551aca357c69f8ce300be00f43c9400d801a030c0668cda801b00341cf87250e4e3d0c35e830b039a356c66f80c11ac50c5e3228316866b12dc6a543178c0a09ee1ed827a85af1dcc1ea90da82af35e46b98d5702ae35fa13dc3d9005908560ec80470aa600240b6921a831310cc4cd40099de24024004415b808e081c26f928c810b0b7c7ba400f99ba0b5c0078ce08013011c778862d25c207640308009010a154c295852f040e09f414b80e91f0a4ad401683d90339021600381d9010a180413e928c810b011c7788061010a137c83780e900710216023803b1dda3bc431680d9016a001c97081d900c24a3430282971cda238413683d9064e14dc761845d216e1692004c0471de218b406386ab000e4b840ec8061001214bc7c08533251a09f43728e6d052e48040db812c801f0d7c6b5400d8d261a5c7a1872906160e7c6b384b91a8d00260238ef114521a7c06386ab16e9001e02392e103b2018418e80090d56031c778862d001a0214003800f0012011c778831d00c20764006803920f6011c01d85eb1781022609b81bd255607146c440858bf23e0429b400fa402137c34f8207022a1a742c584c304a50036142827d201a081a004c1d90432003c18d81d900c2100417b900d00122fd40858178801300240ec8061063a003420080470696142c17782f7010a14cc7a7862d001e01d418d831725c23a5c845837911c205e2004c04703b2018418b831b063a0034007862d06961004177900d241213a410082330a160bdc04282fb0a66163c7a7814d25c2085490283350012238484a40098b6a16ac85380df0a2e17ec3228e8b1f721a640ad8fe101f203ec13d800907361e2c4d590f1133d00260c486450f221a141d286a70d5e1c8c7b58713001202245e1838517991a167f38bde842b08547d28f1c866b018402381d9063a0d2c200850b05de0bdc0429209201a145c0078075029a0c6c18b81791d2e2ebc37881890d320cd4354835907421c947a18ee50d0a0e945f24791948a2afc565907915651aa66098be718c23f946294335976a2ee45e58fe5178509ee0c486f10d520cd41ac827b179624845788916866b23b44778f3311e509ee19b8359066a09ec5da87230db51aa66098be718c61aa463040d181a204ea0e6ce0f1b82366468284b903991dae2148433133d10060308047063a00341a585331e9e18b428b800f00ea053418d831725c20764103921b05263b540ea88cd059e0bac16c82db0c8a3c747dc8e9701363f841bc81890e460e945ef8beb17da2f845f28bb51fce10040d1890e8e471abc77287130d760c2c6088c571786) (q (ReplayFast.packedGroup 6 0x3c6c059801900463174166824b05a609da191c2c10b450c2e00c802306160802056c58301590c2e78d80190046303431e42d38bca0812149c4551da5099e22b926e8343018c03081a084b31fac312424780c20ef41958247004a006447b8f092559091e03091ec83ab1c5433491e103a9085604b858b04ad00c6018806300661124648908a83ab115c1de81d4842315ec34441d580c20cbc2ac91fa81a3122c06841cd89de3f120e2c453024246520d9c57b09a249c20d5c06300c211240be41a1823205d20cbc43d089a00ca0c2c127243e0fea0a0c7c90f6e1f1c24592d8827b161462e413b8ada16442dc40e589b61372068c4290c49033e1e68eac819745744ee82c711a103163a8875b0dee1b74377814281870afc16088c48183161c1809058817703dc0da40af8ab60bec2288a630c7502ae2b285b8815317d42288c50814b114c062407d89c60764287407ba3a228442148a0680f32da410f8a9c807345d44ae400d801a3492009c6570ca61742006ccef03560684672400b908a24cc53540098dba08ea003c04725c207640308007001a00e42998009029a01d40ad8323001602ac0578ef10a2e14c42a985550a5614bc34f820702320a4c03c86a9002609241228bf508423ca41aa82cf010a01ec03e8405258e0c2a03ec07d1c2609846fd407d84b20974701407b815e029403d807d1c1e0964700407b8e1e3d0c75387250db61f441d0401380c2011c0ec92e1007200240ad800b1de214c4295852f0aa6081c08c8293001a1aa4299814d00ea0c8c2aa80790d3e08cc28b80af0156001c009807b0152392c7188d1b13d201f2054c0a901ca1b6c06886a71c46342c7b58bb6815336b46d1821519d901ee05780ab04c2097405480bb0182101403d40c19b3241546c740bb81ca1b6c06886a71dca3dac35d81cd20aa34045db8dfc815302a436d86af1dca1c4c35d807d039a415470040a99b3a41546c9407d83664a4c712407b8fda050203cc517015e02ac97081d90d5201f4130825d00f641547068e1500f2366a03ecdb71cbe01e4722407b9c0a36446ff807981ca0342009c00900163bc40ec804702b6154c103852f015e02ac191800700c20f6c328804100020dcc130835b1879002e0ad8323001201d40a68533007200340ec804700c2004c24781c50432145c2a9852f0d3e081c0868119001609240ca805b00f20f6c21080b918aa148c19e4079801a002400981d90432056c191848f177e04dc060405b838a102c9638384801701ec004803903b2011c0ad82190aa6081c08c81210d3e14bc29585550a5a145c14e82a50646004c2478bbf001a04dc84581c5029a14cc00392e100c23ca416986a908420b3c02d8bf506aa0de40a086a70d5e0e8c389838500f238dc0658e21001637fa02dc1d90aa6081c090852f0a5615542968517091e2efc09b908b038a053497084b500b602ec03c821100be0e7438080c280b70e042a9869f0466145c0e2814d00b6032c054819701ca102c09e407b83b2011c0ad82190aa61a7c2aa800900ea1c0c82a824716b901e603c80cf070501e61bd81c500b601ec6d6854f1b0e363c2d9807d1d19004e0ec821902b600e4004804725c2076403085310aa614ac103811905261aa409d835503aa163c02392e1000e003401c8533001205340ad83230a2e14c429581d90aa6081c08c829317ea06141be813704ce06f41ad80cd00b601ec03c8fe91dea1c4c009830b1b4a0d64673407980f201fc674407b80f62d821adc00900720764023815b0aa6081c08c8bf505261a7c295853106460534299800d25c201841698421062e3c748d3833d069d099e030826717f60b5c16983171d1612a460b42d38c0a0b7c470426786b20d5c678418586aa061460a8dc91bb618141698266830b06f40c28d07251e34446878bc7080a04f430280e517a233aa0c2c1bd00f202fc0c28e271c420e1c985418580f20d541ad81851c82315471b860505a711a41c8922083ab04ec1aa815b064600240a6853300720034003804725c2076477885310aa614ac297820702320a4c5fa81d518da398472f8e451bbe38ac68a8605080a06f416880bf06b63fac729837508d248820eac1d505a6078c718835f1a350b4e711835f1a1507566e6835f19f904ee0ad8323001214cc006800703b2011c030813b03aa0b4c10c80cb829a07642a9852f040e31b472f8e451bbe385c71583db080a06f406582d11ca60dfc7f542d3827607540ad8039001214cc006804703b2018405d821881af01f403d8d968177053409b92e103b2145c29885530a5614bc103811905263ca41ed86a901ae2bcc05d80cf05a6395c71e81e31bb102ee05d8e1c85a701fc02d8fe91dea1c4c07292931b5907560ad800900ea011c9708ef10aaa14bc13b824b00022e4a09dc15b064600e40048533001a001c02392e103b2018477885310aa614ac34f8207021a046409d804105a60654125824906fa081c2c7814d026e0b5c0ea925b074a022419e43a58fa62e4a19ec2cf0a2e0e5c042872307490b4e14992e103b208461be81190a2e053479483db0d520844169830f252606cc2028e2485a71a5c6d28d9f05a60cf2354c31704d10cf61be854f1b1e36946cf85b3019e0cf234bc37d00b601ec0e080e506ce3bd41c1c0cd1b8108463878f431d4e1c9436d87390a9d) (ReplayFast.packedGroup 6 0x106e3098645079a1afc1fd82fd05ea0bb41ee440f84f2186c30383c5081e04dc0ba80fb0eaa1cac73986730a32411a207d1e3081e146434a41e58b0a106c30a827d1daa4a8441184391d963f4407d82bb0c322654241865f13421b044d684930c72079232fc483092a3f3c31cc44b0fcd106e318841b1ea60ab4411441b8b0a18c42a192a112e63d4c31c862d057a197c30c85b51342051c224927b0f66106c03a83790a6d197e2428483130a46e44ca45b5892a181c2da463d890a120c55b4639886610b44ca8fbd134116d63f385b50e3116164e292a1115216144db89c30c0e25cc16084870e1a39cc55686330c6e18e430a827d03e2177c2c987e70cbe268424789ad0d8238e4234463992e618c431c85df134118ee0f680fb052118e603188231f7a03aa2efc4870c6618dc30385de8bcf1b5490e45e58e321f9a2efc4950fce2ab42dac5b50b5a43ba2dcc9050916248a2d7c27d1d960b4c75845858ada270a2b3c26d22ad15961ea84548a9f03a4096453f84b203c2299c593046d14c62c1879c8a5b0afc7fd452389263eda278c5931e9905862c9816088eb11d438e435f8e8a3f321abc3cb08a9013e1e4832280670ff40dc804f1eb1003e00781590066320c1ab835f190113be3309040873f01545dd401980320e7a261c01909850c5e00c831684f7006413d41678032059a16bc01905ad04e600c813889db006435c44e980321dea26ec0190fb1136e00c87a6888b006422244c780321a3225ac01909d111d600c85ae88d7006431c420980320822121c01904850cfe00c833e84c7006413141d180320742136c01904d911a600c906e88ab00648eb42bb80320aea135c01904d5108600c8f788817006490a4405803231021f9c0191a450fa600c925a87bb006491e43db803249121dfc01924550e9e00c9230874b006490743a1803211aa1cec0191f5509fe00c827e870b0064904438380320e9a1c0c01922710dfe00c907086fb0064806437b80323e8a1bcc0191d2d087600c821c8623006475f430b80323a62169c01908410a0600c8e848173006405c426780320efa016c0190059096600c8e6c8497162c62e4247878a10a452a421185ce15320e6cbad08e907160e684ed09e2179a0d6c54b0c960b9c0d085dd0bbe1d6484041ab8b163c2a0d3c48905ce08442ee85df0eb21fa20d0c5692131065e0d381ad1ced0026004904c82ef3b0414841618cfe15d42b385ba801300243ad414f804e0f720a0c48f1d0104c63ba823681e30bc41fa40b788161c6a059c01902460a02034c669224d019610b91e880c7271c156895e80c303c40a54033862231fa00cc0330032199c77e87c880670064034801908aa3b4c00c4031993a05946a74023855a258a010c15902aa329200cc0330f9600c401187ab016e018c030830b003240ec25687c9092a057200cc0210032065c098403380661f1c226802306161eaa019c023004200c400c83df026219b41258ba28063008c0a787dc8047018c03080230a861f740d582670f961f2430e842d1cd21e04225803102ea03ec08d87550f8d00c63ee80230a86099c3e581ab0f9210b430e8e690f02112c01880fb0282048401940318fba008c13387cb03561f24216838100c601840bb4025878a16da011c7dd24de009405984250062068413381c508921f2c3dc87c70f921edc1e2861d0046019413b81fb0b123fb2032c607004a09940308271215216043df87c51fda15fc0f684c6804706843db8607004a006401187cd00ca1f5c13887bf040a0b1c2be829b01f6313a032c54b1cd21e043f787c2804b0de401287dd067a05843e5806300c201943d58153067a1f2c3ee802502c201943d584390626091c21e87c9208a0dfa123c025067a1f2c3ee816106f601961cc81a1038a1edc64387c7086649bc18984490f9218741e2917f0c0e01943a4874b0cf22954734860110b21f0c3e78aad0a8e15ac28687cc82c3018c030831f061605f43d540259e3601843ee8379004a19b40b0832f0656091c212844d08860b943eb87c70f920f1412c878108960f9406883e909121edc07d8c5d0f8a0da40dc4259a1b249943e74161804a0de40b087cd0cda3c6c62e8507174507562c38c6482c31f741bc802524ca13ac2a186151e361f3c2af84d1045207543e287ab0af6058427a87570f0e496481d87c882c3018417282e7065211343e3402580c20094031817d0f961f741bc802500c20ca4197854302c21f1c24182e50f5630243e482590d0249620b0c2e50f960bec17a8f2b0f9a1f143d5857b0872058429f87cf09a2444a0b0c7c924b21e043a984fd03da2e8a012c37920760de41be87cb00c601843e480250f56117417d82f507e61f1414d816105a60e6c3eb40258fba18741bc837d06320b9421287cb0342114c64387c704b21cc422587890e9239a401282f70f8a4b5c3eb835b892a424a012c02500321f341ad830686fb10943ee806106560df422984490703150c3e5806300c21f1c3e4861d1cd21e04225928086fb01841958543084a0de43ee837d087a1eac3e492590f121d341bfc7ab0f96061451587b686fb0de41bdd03b08b90de63e087dd055a1eac018c26700610d6e2a587d70cd623da0a7cecb029e1f021acc58325750cf633682cc8617018c030815285a719ac78d801900460c2c09e82048497)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x93c943846922190036027800d0766150c027800d0b06012633585db04ea17442cf80b8801b0034372804e801b01242a1804f001a088c4fe80ef1d9642cc20190b7091e3d9c23e8489130101260068049009d00360278ecb01de003427d854304461b8455a89fd0c0e18cc20187190f420a842478f68854318cc2a1862d046a3fc431685430a7614dc2ff82a08dc3150c11182030c62055c22e84a90e2e172471684f31bd5172643982ad001513ee2e4800d09f517262a1804f01de18c422e83d30b92104c37045c98c6203bc22e83d30c5a108c00685430656031c0dc879a8837120c244898288070c6c15682c310250c6e4a982bf12790036027800d063619ac266431b809e03bc00691e50d3a0b942a1822313fa3b2c212831b0092100c7618fbb1eae06e48598c850ff6207c40a82c52291100e02790b70019065e8ad895a809319ac85b84a3083500362a18049080600343568035816a12aa006c403009212ac077869d08063eec18d8425009e01242478543156a088c4fe8ecb0406181c05a8f57033a06e40068633216632143fd881f102e3da40cb80348807150c027862d00921c72150c62d0542150c18885c8809303bc2a184030e361c8c1e9832f1fc2012415186ea8e47150c8d886ac8e37100c0778543065e01241ec82d908e1100e31880ef08ba0f4c34e8543009e100c7dd86e1894e0c447888653853a1722201c543009e18c4077845d07a618b42118be305b20d34151841881df03bc329840307f63a4c1e584a88ca703bc0278653077a0c4c75a8e868ca70bb417e838501de013c38d8eb50e2a12a47c486e10eba194c3d9471b81de10f422684a906360bb417e838505ea03bc2478ecb0c5a1c4c7c881811732321476b87a10df220547d0881687df10e4216881c81df013c3728ecb009e150c111820301de0fbc11683f7008a180c0f5825887df03bc02786130cd618b41f78e930e36013c2a180ef07de3a4c316871d846a0e021f7c6130a860bb417e83ef0636102c7d483111f1d1c6e35883fb18f217ec3018a948e2f18c403140ef8bfe0fec02780ef0a8619ac31682f5046a106e18882cc80c7018c41140ef809e17fc85b85430446181c8398c3b1d6a106c5ec833307f60c6c17282f5190a20643fd881316ae03ba389c6130c8a0f34302470b995a3e3a006c039001a229a381c61304b2102a022c2fd066201141fe46f189ca06e40c9811708d1056e0ad832a8dcb0eb41e080b88dab120c24a86071ed117262e485d4846b167c36a82350a6d1b562cf83968d771dac35d46bda3be2c1235dc98f085a264a32bcaff208d194e2a181490826441423442a18c060a8421145c98b921b9432b86530bb50dee00f837a8d5b0cbc882803a8d5309f40a580e7052d1a5609486ac85e30c0c1fb83f505e213a2181c3cf04b213a418183fc8b5b139c2d646738bfe131c1fb45ad8bfe139427483f68acf19a42c1913688cf13b41fd44198b3e14ea1efc59f1741079601382832439013e31892a303ca146c02741e5809e18bc0f2854b0c0e150c4de81c5105210e41ef899b07962e4421e85190f62262c20c88af0af6123c76d8749155a25e21efc1e50a9626f42a1804f0c620714414843907be120c23388af038e0ab47a9827d25d2186471c848f1449119e0f2854b0a86013c31881c5105218bc1568f5317463b2c2b382bb0222191488685371366056c0e4d097219a3b7c3b241c58c5e051c224877321c21ecc1e991d2809f18c495181e50a9625e40f2854b009e18c40e2899b089a269c3308829086219b43168607055a3d4c13e867317463b2c45786a904d20b044d983c9093a1a540c385a3250e300c2bd824b0f3d07160f2854b12f207942a589a7078a013c3188661105210c41568f530ce622bc16081c90ade273a027c631254607942a58467009e16b44de89a71052121c30e81c7092a2892027c46703ca152c4d381e50a9626f40e2899b0c0e125435d804f12f11aee2a1811f021e11a42c2811f021e114c12c85a70059013e22988631d6a262c4d9857b009d0716216861d03ca152c3188607038a3d4c76586b981f63cca0e2c3c5090e0712233c1e50a9618c44de88af134e119c41486b913360ab47e88f528d7310b430e863109060f141568f5304fa3b2c52a80fb0e9612541f384bd0e5605548024467885a18740f2854b0c62181c76a8f53092a1ae44cd811b0b9a46e422981b502f226cc4c58181026e119a35cc483078a07164bc82bd04f20712357c603070a0bf462145ad8b5a2cd421888868b5b10e4216887883cb16b40f2851b888611d2206c49d0c3a39cc39990470a3610322d6c5ad13891ab608a802c8b5b16b49504681878a07222d6c9a10d02079430388a90cc21ab44d68481079212742d689728d5b208c31881e50cda018c354c6450c5a185413e8ba303e23b2c467826b0c0a093c074824b1f211a9e22b869784ce13322d6c1870582168c2d687828d2b12741e482ab026e1162346c2ed09d11a26142924a8d034a8431881e50cc2208c03186738cda18b430a827d174607c476582cd02220aec0a582ab042e4a1c18b82492049198622b84748c73128c23891d91d020d1c88441e583ca26da2b3c27d0c2a150c09182bb0ace161610b910c83cb07944e245198c5a150c30983cb087a28048e590df05fa0bb426383a723a5) (ReplayFast.packedGroup 6 0x17e42f9929f0acf1b941954547801a14de34785318bd602e2291ca83085a2a1228cc64f195a3c2225ac10b241511ae003903882f7051415580070d9248040bd4459a202240a02dc5e90d46016c3664005896613842f985431c76435419f8581000a0a0420fcecb01ce0d62002c459096617cc2fc85ff0a860bdc1d98e3b21aa0cfc3088497083e11ac19880c7000a4a7a235c4b508b9107e2c08543018211ac20f44b5896613842f985f90bfe18440a486d72151116625984e10be617e42ff854305ee0ecc71d861108b20cc400386890dad1166259854321aa16041db81712151107e073812b00a20c1220cd11b04a5103e5d18ecb022a0a021dbc601076d0c162a185150a1e0c1420243db8b02189a1dbc5f306b10e7614084e107410d960a4835886c307dc25a43598c4e0aaa1a9c4e309d108ee90c807d1db102862b3858304760eda021c0a100860cc219dc33b15ee10c4435433b886e10a443b431b8ae20cdc89a42a1800e0cb211dc58f10d108e616281070b6d07962298eb50d1a3c3a09bc3c5092a116479980fb026e05d20c9c495081d04e6176839c823310cc4cb404f8c7a26da008c02b003e0812006c011009e00342a183bd04461c5408c8ba31d96479c3298e81067a0d4c3558567178a0caa04ec01b01390466006804f0022479c08c401396722d9c3aa8b0e80230044009858f009e19ac00686310a861b94111813903e22e8c7659287040a00ac0ef81930c3207942f8823b1fa20d641b082391342208c4db8431092a28940e388a8847318c43038547047223f41508d8312e908ee111866b08ba194c19386ad178a09d447b419384fa185400686310c0e0e9c11d89b716be1e840c98fd1172222a44fe92c91291064e3188b5f0f4626dc0c98b01132a47144d6423b8c0e151c8e1823912ea252c4d78619057e148a09cc00d0022046638b8547008b25841568824802300447958013001a013c2a184530dca088c1c08255072a0e4c7de832f0d6230ec30c804313fa1464298918b11e90046009800d009e00445d18ecb04fa04641dd86e5070202d41c985430446186407d81ed0b1e19ac022865d0f421e8c36c89a10676150c2ed813904ca091c4cc8a8704762822008c013001a013c3728381016a0e541c990e10a86088c33582550d760b342e180110c8e27f411c836b05ca44a422589a10c4a2652008c6bb0c32181c18d91290e320d7c32284710bda00421afcb01136d0cee2e182cc8473151c2be894a827322e447a4033a2b22d2a009c04f0a86174c33586e50ba2004c2ea858304ea0c4401981f117463b2c102802b027200ec11a8fd1047204d415a84a906a20e5a15ad073072213ea11ac307065504e602785430ba61b9433585d10026175413a8311006607c45d1820500563b2c2c18f2b060e0c9c0b9832a808b151c8e182351e66265a019c04f04ca160c328856b001a150c0198045202e060409c82390832186412a86070e321e841508364847310f4356413984aa181c19d835f04721c6419987a107b60ad2022c00d04aa181c2a183610e321e8409c8045056b1c5c150d1c31f3a08d209cc60704aa1bfc397835f04720ccc38b90b317e6151c11a82b525b100ce132804f0b0619442b5800d0272405c0c082a1083e114c08d8032883f186412a8607063626141b2863d09122c121b2c70d0e121bdc1178f6906ca125401c8a9d143608ec5b443659676284c549836514cd0c6e2a391c3046a1b544cb42a1889218bc0a390e1205a107a09cc00d04aa0d84150845302720c6c298c6190c0e1c643d085191ed219742989159044914c68768f688a33181c2a391c30a4626ba150c00d0c0e03ac30c82a10e321e847ce865d23862d9c2cc8b6888331c5c2a391c3090a261a1afc33b04aa181c38b85470e1a261c4a589c912ea0d7c4d7433b883642ca11cc7172166151c4c3894b04722722022c43d0c5e472c022833b25390d8647a854716ae261a18dc3cd1d6a30e495b839120e50a864d082358a8e268a0c9c18f0a8e01265ea8822801b013c372804f001a479c0278543001a0e042cf866b0ba2160c2b580b50092088c31681c5083214dc9438ba3046a3e440c081930de23d5c021832a846b12a411a419384aa44740c9425586360b0c15e893e8327181c3868f670dee123c1cb83330326125401c82551f4225c212ac96314ae29bc3678a468327064c7d0896c8327258c5338a53148608e44ec40ef889e1332024c04f001a18b41c0859f0a86114c2d68536801b012402783bd009e012400682a10a86088c07790e70a62194c740866b23ca095418884af0baa064c8d9836084ab150c05a830b0a3203a412a45318cd6150c2b385310b3e0c42150c04f0e2a0126150804f0766013c15085830a860122329c12f05aa2e8c0f8820489f70f3495b42a1809e1b942a1804f0446003407782a109f604bc873851900361a740c98e39065612ac05a803a8a33430c944832a89f7150c21e851907960cbc37a8fe08543150c027822301de003431882a1025e117427d80e90d3a0cc406381b689f7430c944833085430034027862d0a860a8425684a90b3e0e441e6853708ee131c09a42a1809e150c316800d054208d4188804f0cd60b32150c6130a8618b432283cd187641cc35f8135098e173c09287030a6e44342e183470ca503be2a18ba303e2)) (q (ReplayFast.packedGroup 6 0x16e03e823b008e001402d800d075a064c7ef829d087210c44cf43ad800e0bec30884530d9e029c770929f0cfa0a960b686a08477001402d839d001a150c02382fb0312114c08c4047808e3b2c006800500b6011c152807d000e0eb407d85c30a9226e44cb8f331345011e002805b073a011c08cc2ad0325011e02d8543001a01f41528047000a144417783850a1608ec17b84030fc218641ce81190ace14144bc82bd0cf51446002805b00fa0a940038047001a1b3c2da8ee70b0e0e1476c868c873b25842a4896480fb001402d800d0a8601f4212811905f60cb20c4c5110bfe0fd208cc1890a9204644dc4189831226f203ec627001a01f402d82fb042607ec2a181f703fe096482e839d01823f44002805b0806181c32f85491372268c4ba85df1155197e4e58979129e1ec415f8fb0873b10f43718ee1022a0e72109c5430a22084c27084e30d2918ce2c484dc8c4f003403e8627053b150c006805b000a0bec7ef80c103260a7474982ad22c214144b2429d800a016c0c9800d0a86090c2868589053a14c4156848512b9030696882430181189e17d854308a60cb2121c5f30c0217e42ff8611027e125a0c9c8250a9220a203ec243000a016c152800d032601f41d6862701f63b2a313c6190b86152441289b9132e197c4d145c38b86266a1d6c1ff03ee09f431782ab02920e7432883928487064c00682a504860bbc1b0424380b60a940c991230c3200340ff81fb04fa00142da856b04860a5c1d680fb0b8615244dc8f3f1345170e4de8f33134d16d62a185c28a0b18642a489b913461b542da4193800a016c2018193054a01f42b3800d0a86189c17282ff05de0bdc282850b070a1f84319862f053a493426e4633a16618cc36a85490ca7259415688288c67159c30387771f8a1cc41e286530a92268a313c193054a001402d85670c6200342a1829d0b1243a40fe850d0726189c1db429d88060a742b6841a832701f4002805b001a18cc35882ff05de0bdc1c28ed908061f8412186d50a9226f44b2899b12f2064c4d346d592c20af44ba44038806273a121c5670c0e1c6433d87a10a92090c4dc813713451ac602d82a5001a1ac4367c5430b1207f42e1c5c30a191ac6002805b054a1ac4346844908891ac62a1868f87060caa346c61913fe095433d85491372265c36a89a28cf726f44cd86d5134d0a965d182a48ca726f44b2882913363fdc4d344038a922722152c00500b600342b385431c7618441528589256217fc2fc85f326022e4c12842a593fe0a7630382550e321e84319865d031a152478f89c88487264c7ce898e80fb016c7788ba30ca6150c006805b0c220864152829d003a009c27190e900fa090c328860507860b942a1800d000a016c71d89ff0ace42cc2018fc48ca72e8c0068543000a016c71d861104320a9414e82a3003a009c874807d048627fc32882e50ca6125c22483c30c32159c12a8fc51326263c2da899a8cd3036c13b4653854605f2313c1492351159e23385491372120c4cb4467937a120c4cd441b9cd6253a02dc005001a150c31684df0836016c17d851108ce14e4006841b00b6150c17d832a8a630ab44aa446785f6150c2a384530661016e002800d0a8614c417f805b0ace119c01d4567801a001420d85190c62016c22e8543065d016e002800d0836146435d853105fe0bbc1c282e521aa137c31686110a86016c235907b2072143c9588ba30b1e085c2b58651062e102c55a83c30acd016e00685430c5a40e4006862d09be184429882ff05de0e1410b8317000a106c28c84a9005a05140a6851700b618b400684df0c2214c42eac2ff05de00b4900859f828a42522b3c60704aa1c647e287a10cad14e6023803b000e2f0429c4531801a14c42a3c54309be1444316846a8a63150c20d832a8a33137c31685432072085c0ad837d0b8a38e20adc15b0a21119e5e0907a88370034002841a883f0e3c83d441b8a860cd483d43db877a088a1d6c96b057e2502002c00d0b02001433483bd0a8601a429b83ad072a132a1d6c5430b0219a492a4305860a150c92486110a1a17fc2fc85f308cd05c62198429158100162a1800d0b0205c4924840f0009068e68b8db9034637821c9c543075905c6318800d0a8e00142f581710726117431343ad86fa10142864393974607c42c0854306c2170c1778caa82e32e8c0fb81f10bd6150c19f85810c5e0eec20f803b06fa159a035c06b090612144be406b8836264a002c06b001a17ac3358631000a16043088c350b3e3d5c613406b80d6003417d859e80d701ac2a38631001a150c1ed80b5075a14c40b8845d0d5905c62a183ad016a1ab431785810cd6088c96b85d1165a3b9c77886ab072605c428c84110ba914c61d680b50a86003419f85810c2218c428a850f0a620bfc2ff85f90be600ec31e845d065d18f60a484968c4f150c37286ac8bab18442a181dd0dae0df419545318b02150c28a923906f90f6e298800c86b310cc8d641718a860cfc2c0835880d700342cf82fb0c6e00342c0866b0c2201ac2f8865880d7151c2a1800d0b3e0bfc2c085c3223e0f6c61a8201067e17ac3358631000a18441ac86e517424b5c2e883930baa0774656806b02e231822ead11d0b0244a4303844b0cf6293412a87188b87150c1db81450809167e61a85430b0218442868f730bfe) (ReplayFast.packedGroup 6 0xe923c9cab707362c123bdc5930ef51e46092811308090efe82083bf005d0e7e6178127073e0612277c4ef04291e0e30d906c8e0b2ae42428b0889f713ec49641a5901e069443645918b2208da367c48b0d9d069e21981a687730b0c1dc45df8aa61c121f8c5590bbd03be33680ee80cb139c03242db85b60fc225cc60709711dee2ba8f3883a30744103426b8c2a09aa1b3c27d25d1097612e836688ff490c61c446588fe11923bac5751d890cfe2ac833e874b0e9414d445988b210cc21688fe8ed71dac16088d28ed7237415f88b48ecb1d9416382bf11cd1d964f882c111811d7648492d912251d663ac8429086e214a3acc85108622a0a27dc00511f2068448442b589f60d3409a82b4860f1f54029c053060d1c963928c6e8eaf19141e984548e732c2424389088e6711ec24389188e53109426681568e4f1e8478f472585fa0bb434a825925211c8e52f82bd1515159e4b282bd12f10366196832701b200ea1cec39d0acd1c760dc80e9036d02ee3288605240202ea38dc2bd055a20ba006c00d147a0afc4f147038e0623a415f88c28e070b0416389f28deb21d444046f189ca0bac1ec8dee8dd709247aa46e1891e158a262c44d1e1e3c4c1e684c5092e0bb41a645a3879212742d14563887a158a36cc48f177d1b5e22b8eb28d9f122440146bd8cda4782358ca7f15f610dc43c468da3ba257233ec67d0906122c492467d960e121c48345e78bce242424488f88bcf122c2468ab887bb0f742f3467b866a1c1232fc10725b11976219842914c918de2b687e287cb2cac1f24571958e15c45a2462782fe039c0be45e79576123448545df85f63dca2eac2f506e5169e17e805107f90fde22983f708a6169c2744033a1da00ca1e0c433085a2be206ec3c104ea01d406e45cfa25e1af20c1c18309262cc22e2c37d0cdd170e25985f90a9116e62dc88bf058227ba2dcc2c7057e2392282c2c505862262281c5030a0903d607a8135052d16d61ce89728acf2274163893e8a93160484f429b9d620a6c091827e86cb0d9451b82bf13b9151e13f80b3052d14e65ab8983090e227a29aceb1052e093c9734519952210c442b451188a63c3a11dca0b141215cc58842138476122c109450b920a16e458243ab8756321c4c9450591320b1449e4043813e010a281c2c3058e226a26ec47f090a2d32264c5830b9d106620c8250892f13ec75a43578c260d5a20fc695052d103630c865c880706048de4239891608e21eec48b091223ea1d5c48b0906229a1cec2c1057e22621b2c2bd058627b21b0c2190bcd0a761509038848f480409642018f5215dc42a4193809a01440dc418d8c02125a053c0a7170a15c4573417782ee1bfa0c4c6110d82138c1ee4119890a3d943b440f793be0afc51c40a78ada15dc572405b85860af44f7405580aa2c2c2428aba80ab120c8d04047a57a2c2c21c886c801b0b0c15e89f2800b00342a18047000a015439f82fb089a31bc0c480a70c060cb40038b9f055501567ef800c800b016c0c6800d023216242c3856b01ee015413e80050c0e0a7426e82470a92252c4d18987078a122452a86ff057e25d20c6c00d0232015413e8eb10ca2140c1d0411980b6046407b800500aa011c14e819309ba063410083610a9226bc4d183c708fa127429a918886c3269c4d989cb1656127420691e30e5605447e942018c8a319208cc05b0c5e015413e800d0a8604640fb81ff06ca0e4a08ccba300a903de0238457040201540068ba303fe07dc1c9802906c1016e02a827d008e001400685430c5a03dc3288a1d073a016c10b83ab0a16137c83d811902b50eae26f86110a86451410682990faa0c5c74a424784fa181c4a7899b134e262c24482470dfe0afc4bc40f7800a003402380550a86412c0ff81f707260e741d5829d09be1434316846b0c2209f418b80f687cb417c1f2848915a10eae006862d008e00142a183ab0caa41ec2e285a5083e132a1d5c055001a150c5d181ff03ee18b40238457072611ac086920a873b150c28c907b02330eac2d24055800a01541ce84c9023106362018593031913764cb8549133513263308046881f3c7c0c6865c875b266c21489a68403195434b405b8c5a40e202ac00d00aa016c1008543000a18b426f85390a16011c189c2670655080602d800d00aa162426f85430402016c028800d00aa142c2a3804708ae05fa14ec17b131e10c440d417b885210dc40e40558c6e18b402d800d2006015430882ef070a137c0bd83ad062e0df42a1846b001a400c07bc00d05de0b943168047000a150c07b864f0d920c4c14e40f7870a003426f862d0c22102c07b920101e6321440d881f103a417c24e8f970e550eb626f85430b0905ee02d804708ae003480182ef00aa0e1426f862d0c22150c1d684dd0c6e05ea1d6d00300aa137c2a182018b0a080203ed14500fa0c4c1d640f789be18b4308854302ce085c81c405b80b600342a1914505ca412c2c386510ad6137c958862d008e0014308820d05de102c1c283c30b0a0c5c1be81671d2a03dc0da840f084a01f2207c255216623c47e243ada096195414ec5c5099508ee4be848d1141084e244889e80fb412c32a85c50991016e00685432096194426f91450c5a18442c285d4808f003402382fb00b6084c0ff81f704b2417403e86ab0a86103c16686552491))) (q (q (ReplayFast.packedGroup 6 0x1c86109922683d70a0c0f544dda1d208c2227cacf217a1372077c44f0e4203bc24b8c468e0b184428785f90cb1016e4ff86070c3239a43c087870cfe003438c8055215a1c12006c05b00190ede1db850e8f63181c30c8fc886b318643038fc906b2249c7b343598f62165426e419186b242ca068d0b31fde1e04225905f07da0644068494b84aa489a3d6c2550f5a25522d4c9e1001a29cc3d68a4e8b2325744ab825520d901f62a9807c8447258c15e897681ef41fc111405b81ee0af416189eb00b627c42c889e681ef258c04c85a90b2203da4a2c0b10f22415a49fc58909c6101404892528ba70bec49845a993aa0afc51842238ab2174c111838f0b51026604c89da92670b9448b48cb800a489a1cad07f0b0219ac1de85590bd617442d483bd072a450435648c9863a0c640bf862724e91e3e3c788ca837f06fc15a48b58ffe10dc46482c5058622d2464c9d7058e23223ffc7ff058a0b0c3fe47ff905a0b1c3ff49318aa6451233dc5530cf60cba0c4c6110d8213840c4492d8cda42ba493c1830b2a05aa0d9c81903662092492cb531ed110be2178a2a9247198488e4085822209f430a81f30166108404291ee92433cdc82647d3928e120c4a042f38fa60bca13dc27b04d524661c18372922f15647b9479f818e1e7a489c383065d12de25b8f02922318545474835906a4642487c5810ab224c21d9c3b30651133606386ab04a5027e04f84cc8883110469a490b87de20ac4d4842f137d24265718b59066e2e0208ec10d023a00b2482c0750171240e4a192d912811bae5518a8d084e2a5a2a5c97912d625cc4b8854b12d1013602686ea91ff10e45d4487190e24702108c9c50422262a39ec98f133225f439e899091fb10dc42b46b38d6624ba029c0530ece0a62359cb6d16b22c54359888e91f72b9c2bd8b7a91f32a845408aa7034e2a2a450c8a9114e22840d3889e8f07272c4de8783133523de4c8906d135523ce54181ad14f523c62a992b290a73c3c4618eb48a33214c28c47718c0e1dc2477c5790aea252244cc899090e251a467c94d13764b244564357936e22a41ab89a08a9b26644e1898913922694173857b0a9910c64bc897112ee25d42c88968873f0e7c21c843083670b9c0d942119336269c10889ca80db01b475881f304fd214e21c842d10a510c62188910919b2ccc58448a5968e2ddc2138b1e8b8b07dc2e24835914a10e42168834914b20e42188a1087df0fbc4cf8431104121d623d88a490e311ec242898090cb1aec4df89a9084e26722e2c4050b89201e4a389451286124449f40d190e2219406888068f3b233c5018577145d1cce399879c826304c43384357890e1e9a094c12906ad16f638483210cfe2c8443a85bc9183230446648eda04215bc84d48e984f60d1423b8471036248bc1b741af890206ba473d1f31ed11cde304873691cb2cfc58a875516d91fa63f48aee91c32d0c58d842716e523762178eda91a728b43dd8a2691a33a4c18c8eb4919f15fc2bc8aee8a7f04a429f869480df39a43c0844b0ea63f6c79d8b4115ca01bc58b461d8c3a186c59c452382763b8c61644298a4610a42198a90919b2dac2bc8a1a824f0f3409392b6918b2e045718b7d16b2445c91945d58b060ecc2ea448989124532461c2ed0d29225e44a8593112d1f8e3f18a2f0aea289a460c57d0aea287a45fcdf11d124ada45cc4431fc1221e09483f291030d041cb487982d6428c0c147ef90da120c56d8b710fdd1ece58f87b3151921b658c90c490a321444368b8290ef0cd4195434f803e00ac18b834e90d321a42bd857d13ed21d65868b2107362af2436c5750af62bba435d2cb04a121a6504857f156d152e2a581a690b3225c4498c8b111d21562be92e290a315dc2ba8ae28e4b0964392484589a2203a417cb73092a2d0a40dc1651bc9203e30490fa900b453c2db480396ee12545a347438e8600b2400d1f300291fbe2ca8b6e8fdb3a1c19447eb8a423992123c259048d1f568cc847285431f54150853c8fd30b9c59047e38af215f45c145f78bee180c21147e1858e0afc40047dd926e144a14dc29b03e607e42a347d9903215fc91343399326124c4c840c381860ce447547d18fa230ca381c397017118ae3d887031865082e31584690a8106f60dd81bd0712082c2f447d7816a09da2b2d0c10aca00b23e6c7cd10551f4e2b7856d1389107e20f88268487137c12147d18eca3f6c2da47cf8b2a27223e6c827215a20a2007c98d001e20aa3e5cbd30599107e410881910523cc440f427f84fe107a3e4c81d10363ccc41047c78cce0b323e2c94323ea2502018c0bf1e41008601080308b470b042d147c38052007c09647c18ed61bfa3dfc2c1105d1ee629085a11ccd1ede05a8ffe82d746fc0b544e58c021394273841e8f67087c507416b966a12740b547ab9d620a5c0288e908a8b0f1479f85b6841f1514268820e8ac319142b044dd89ba2b3423d8ad68f53229c24089aa8f4f18742168c328e731ce4241848b124d1c16382848909062b621fcc45305f6144c2ff83f887d713d42f083ea8f4707b4723479f80960cc23cecb4b0902248a0c5c58708ae0bdc1d8818b1f0e0ca232ec65d14a610b452b41fb83f63c0475882ef05fe09fa3cdc3cd229641ca3cac5591c750e7e404842d10090bce4e18575139d06161cf818505e6) (ReplayFast.packedGroup 6 0x113c0028437085a0014232846b9f7a2562232c3f90b21113e01c884514e110de1fc9226816306b400686071746001429c80b1244e1bfc3a784170872205440985271049105e01c8f3b1371103e02183e48703181c3868e73214508060f790a0835b19840d641b39ece099c36c41ad801a06cc3038619035a0ab457088190ff620a4162848d0e321c9c85a41ad9746003438b81b30402001404e8815216610dc4b28955035a1c820d9cc35174600340d9417b82f642ca0d9c005013a42cc30c8717016206cc45a87ff034214c20d9d0b30e4210dc21286cf077a06cc2aa86ad016a0e020d9c60703650fe62be857b13a905c60b88a6884232b8410843e583de020c67f43cf8c26191475a8f0f0d6a0b942d89200813327ac04c43c986020fca0f5c4e703d503c632280ac815f0f3c07840a9815202ba060c30101810eb62bb9000872b15b453e429d8aa60a721b0c42b0d010d6618e846a85b31884320424d8506136a058c0b10af615f493b4223849a4092106d2510a7617fc263867306320fea077c0ef149d08062bd87ae83d30b1415e889c837f0f2423241898c7202e20b8c2c5057a238a087c9a523ea266203fc07f0cb103de4dd8989034e2662077ca73034e297a055c5930155038622983dc8177286c41d88bd085e284a058d2e510aa3282053c645079a102a011c5f30d12101200dc4dd10d5003600d800d09be24c42a9820d214a18b4958822d03d60bbc308838501760df2006c01b00460bec4a2802305f6006c500868307e22e8c0028619013a0fbc0068e69014e113c3c0878705960f343ea86f90cfe06040588fa1086102c64ff860712c629f42d440a78036008c17d807d0fb90276336844d0d2d01f62ff879107f5016e05c901704ce3a04251809c8047008c5d1800500b603dc03e82cb014e02c402390b30c6e10dc2198a7d110902c600d805b01ee01f4053858905961584914808b017216840028fef0efe39cc73a848f10f238e41cb893f01620c5428740a78b12184423a82270bf20dda03ec6310036016c07b85a10b12022c011861104a2125c10d8fc103d202e418c831508ea029c0c78157008e1654317807d20324c049148397082e1a82053cba3000a3fbc3c087870df219fc2188aab21e6258a04dc4170e05016e011801b1746001405382cb01c209dc04d80db00b618c4740872924d903862c085590bd6245c91c83b71eae0df407381b8814f008c5d18005075a026c19e805a8137146c0358191001901f617f82ef070a0622006c9ff0c0e3fbc00689b08047006c33080231746001403e858901c20994165856101de029c17286bb0c322ad473487810f0e1dfc225867f1ce6026a053c5890a2a144c93e85f30d1224fa04dc619013630cc053905f0c4a0f9478f8b2881df1844224862f028e49ec0c6827081c301f42c480230cc2094410d85ef00823b6430c86bb17460014734806b0fca1e0461982230ec21b540708566814f21b42dd87228137192410080a70c4a15c436f856d158901f601186611746001403e805b8d76016a03ec611089218bc0a3927b031a01d41388277126d008e88f8917247208642f9868906f9006e5d1863100fa006c26f907f1262154c85282fb256215ac88e85031196109401182d902ad008e03e801b12620bec88e90a50ad62e8c26f85532562140c465907f0d76051c2ef90972115006e08780ef05f618440b880230b1209bc058851524fa17fc2fc86010be6138c980925310d6026c00d86e32439008e5d180ef05f6043c0df83f100fa008a0b8cba301de0bec08781bf00fa0fc424b8023872a1e845d18619083e103c011410f81de0fc417d807d17463ef4288810f0b1227fc281853906b1043e17d83f90a26047c087840481df05c407782cb04ca01f45d180050a3e0d8430c84c48a3f03bc165870482e303bc5d180eb0c320b2c132807d223a001438284c51cde05c435b44c5a23a253a077c0ef098a01f40c783ad008e165430c911d1746181c28f90b308661e2c7e444978b12125c12844c580fa03bc5d183d181d61aea0c6c5ff0bf20632077c07d075a44745d180050c0e3fbc3c0876101de1624128821b0fca1c843cb88d501c21b521d6c5810cd6156437285da872b181c29c80ee82e339bc100857702e109c6289831d0a1d03be4ff85030e3101f65d1866d04e2109403e82fb1fbe1cfc77084c518de24c42fa85ff0c060f3c1e8835101de04ac00e82191f7d01f61388425072a0eb4316807c875b09c421283950cda2e8c002833d04ca0eb41b0c51f0426249c1b043ad867a09941388425072a19b45d1800501d6084c1d686370d6f29f446a87cf0ee1179e85a896286c342cc21b83611051147e1008437105215b42bb885e86c31dc42f3851e84e32e8c308827105f611347ef873f1dc231bc4988f0f0bea17fc30183cf07a20d44077812b003a0d821bbc0b106324ac2138c6b7067a09c4132866d1746001430c8377129f1f94619892791aa29f43cb46b78cda1adc382c5810ab21c1235bc33d17460014132837713fe19ee30c85031865125e05884e304610b662ef867b041a2f0401d42b5892e3ad478782d90569179e2c9877088ff046c23f81b487bb046c962918a813b067404e9024801b3e2c00643778bce14a41ee407f8d3619dc35b863f0d0e1b1403f81bd06ee2b520dfc1bf1d25)) (q (ReplayFast.packedGroup 6 0x185413e81f903e63b2c02f815708ba066c088921d0a56001c364860507860214318815708ba1b2408880fb000a09ec31881571fde1e243a6878108962ad41f3835a833709f430a862d0f560d9c89e80ed0a56001c364860480bf0b4c76581f304fa18c430a814f09d6157c3168fd1022a4874297852b000e1c4c254805f0b160bd434a853f06f60c7c36986cd0d8a0dcc0b585b317a61a6a02fc27d03f207cc7658fd10c5a045490e87130952066c316827d0e26001c30a85170d2a230c12c82cf06f60b8c5fb80410da64a5436686a30d2229741a781c304c202d402f911b0d310b4e0f6814f09d60014844861907de3fbc3c0875308960b4c8598f7f0ad20b6c738840e85b742cc2758ae100d6260c83684f70bc20f9c146895485a7053c27586310abe18b4232908905a61abc90e82170326081a169c14f09d600141f7877d11a2172473a414f89d618c42af814f0892051c87092a907a60f5c1ea86a1042e0b6c16982d7070601cc17c832885a7010c08b82d285b7074c169cea50955053e0a78ba309d618c40a782d305b6162c0d38097042a1234345817d070613141f441a787561aec2c5800509d60bcc0d3922685b7157c229886305ea3b74301830303d6078422c42d3829e010c16980a389d6010c76a806b000a1aec570837f09023fbc3c0877f05b6112c739856901463e7452144818516489a1bfc4eb00d61aec57090a10c320dfc7ed828d12c50dfe2758ae10d763fbc3c0875309ee178422583e705b71aec7f787890e9a0d6a169c45306fd053e27586310abe0b6c0a78ecb01f63cac76a81ed000a0b4c378890107a211be2b78575168a47d458e43d192020e3c30c8fef1fb61e043a9844b09ee1d742f083e707a1053e16d858b029a13ac318855f0c5a08cc84484650a4a1aec293819f012e12343458e71012606dc24086c909da081c0a7846f005e0c541b8452783da0014207c3ab0d76162c27582f3081d1496232855f08a6218c17a8edd09d2180c10b8459a27a2e7c1c1832885b70b6c35d842983da001430c80f79fb603da08bc091022e06e21c7c42908b20b0487e83c0816307b400284eb15c2447435d80b121410b6e22982db06ff462c8c6831d240e3b2216dc4eb1e5618c42af81ad15c21194844845303da001429c837f0caa0b6c1fe82e51d4614943cb88d50c6a391a0d6c64503590dfe795853909d62b840f68005081e13ac795853915c207b400286090c6a0dfc1c785930ace43f21c7c8d51ed2269424a89ba86ff10343d887a50f2e058446a42db88a6184c316811f09d20e142348217227a2e7c16683e90a820e3c8668329195a0b6c1bf45258f2e42b446a440fa142069e20788d481df197407790d3034e292a02ac6191cd21dfc739878100aa1d4c3048c33086e0a2c4798f9d153d147e57d8f9d161513f60028fdb12c50fce22587531e7613dc92e85e1058a0a341f38906827304e41f944f989d613e427e84d10aea23ea288c25907ed143e2698524880319b430a840112590f061e088cc89cf2b84037435b9326266c4c7835b12f9137637f9171101d136e0dc81b7021606721b4c36922bd13160db836f06863bea251c5d7219a00ba246c319063e4102240c785174911ae05c83832335024e08b809288cb00ac872444f91fe23f454240558c1213ac02a88f9086f0af438c40a394ca295c0518a46883f2f2481142b98c9a1bf40c382b8882f19b412586bd0a69103e30c8fef18661e1c0b0879687f332bc1f183b887cb109473a43d187a20b0454443d18c121ce446f8b1c879f1ea42438874858f0b1c23d848112510b1e5a88487123d08f611e89e7058e236a11ec2bf058222ca062c0c52099069e53881a714b506fe24e81be83cb171c7f741ad8c260f3435f81e48157020c11e4043801a010c5d18171008600345d18717035a0f3c57080aa879f00340218ba30e2e06b461a89fd015700141ab89b7000a18648368fbd1329010e0218ba301562554162889e815702ac0028ba3008606b43c583cf058a0a2c457839b0eea22b21e7cba311360b044a940ab974602ac02140b191420b042a540ab986a140a021c3f9035a2e8c29c800500860f944c14043835a02c45d1853907f2010c0558005034e103c1568607244e1bfc38c87a70e9e1db41e783d1082e14cc7de89a4882f3ef44d343cf884a00140d3862d21660f3c20f440f800a489c3d38439089e2052055c1ad00860fe429c80050c0e26f438c870d0eda1d144dd84d301561eea021cc3507f206b45d18539000a003420b804307cb25541569227103210cc216897d1f7a25fa021c005001a06b40588ba30a72105c0d383f9244e1e9c2128439086e113c20785551f7a010c4a183e51145103e0d680b1174600140068539082e069c1fc92270f4e10e421b844f084a25044508555081d113e2358956886f204c40a8adf2169105e01c90fd13750fe60068ae1186a27f2058c1ad001a02c461a838195c214e4002838107f200143d386070e321864913906d082e101c4d18fbd132d101e3d0876d080e461a20bc005134e3ef43c143f98c0e489c38c84390f420fe441443818a7226e41c089bc87f3428c41240b1816206b400686071746001429c83f913fa489c20b8433085a3a8421b8fbd1286149c4d14437932e149c4a044178c0e3a8420b43f98a7200141fc84370c6a) (q (ReplayFast.packedGroup 6 0x18641f78fdb1cd21e043a982608127001402f802f1d962e8c0f98093186a04340908ed503da0144057874301f60014480846f014d02be002805f005e3b2c5d181f3012630d408681211daa07b402884eb15c2029c05186190d7601ba053c0fb000a0f42051c64504f5024e086805104fa185489181cf04da1154033c007052900be0178c350ca6019c3368005072a179a033c02f186a00140578093014e017c05880668127024c017811f032230d43298265000a028a08fcc35005e024c32984eb014e047c5c88042823f0994002877d18ea109405140a7986a00bc0cd40a38a52179a049c02f186a001427580a30126029c10a90891efe39c2049c9370146017c0338093016318b48e5843d024a131c29e82170271028e0178c35000a028c057c65303220682051c02f186a001432986190146162c02187a30bcd028e017805f00ce184c00280930796028c1288257018e0a5435f8230814713ac3be91ca812700bc30c8c350ca600141f78e6905b61e1a033c02f186a001403382650ca6011430d8093032239a43c3867f0b2a433a049c02f00ce01142688c350ca609940028595219e1db43b787530cf242047f782e514020fba033c937000a019c051821500be30d401780a70c260114329825104ae02440638295012618bc1e590d303ce109409c40938436024a051c02f186a001405182650ca601142688595219e1db43b787530cf242047f782e5084a0fbc3de8190814700bc61a8653008a028c0c890d2814730d4017865300ce010c2c58251008a086c5c8809387de246c2f34067805e30d40f686531916011202ac3d7101900be330805f005e07140338055012609bc051858b012e02e426d8383169d028e1528c350145024e02a8067054a30d410a80a280cf00bc02f81c509d600bc02a806700be30d435d80af0162024c10384a300c902c62758067085102be275802f00aa019c35d8193040e076c807842880cf184c8c5811b1d92024490d922324861afa02ac02f00be071461a805500ce069c021406780aa30d429380b080ab00bc02f8c3508a601540218863015e047c27481d1066a019202ac02f00be13ac22981c0805f076402f84eb005e18bc0a3844900ce49ec0bc805505964bd412d8e7901df11240a3862f04b643842f685fb0c060e34183832680ab051c31782cd0caa094412d8fc10d4100be0ec8c35000a13ac35d82f103c2186473487810ea600bc4e584d100aa162c04b891905ca0bcc27a405589d601ac108402f80aa0994002861903b21aec73487870cfe15d42df839901de025c738802f036e042c1f48343033903be275806b0d760014294854c80ab076435d8c35000a13ac10a806b15c2015407741e1800a18640ec86bb1cd21dfc7398781089630d41d581e10a3e22bc4b2865f134d07861d580050c321aec734878108960be41118575000a39a43bf8e7303c2232a17cc8ab1346258432f899685e3076435d8c35000a13ac0f686191cd23f6c3c0875305e6098679d89c88447001420f822283c30a2c3c591a50f1d076602f81d903c2098402182a59fe617349208ec884c3114c309858b1dba17ec5c941e188a611fc021858b05ea0bc4128832d03c205ea0ecc05f09d607642298c3508fe0e043cb805f03b2114c23f826083b3114c17a82f1065a07640bd426189d6186461a838103da001472388d4844715d430c80051cd21e0433e83f309f9074617a85110662085c0bd41c18b5a11942d3858503a105ee1fa82a507f9053e344802c80bf05ec5d1805f0cda3b2c0a78e7d03e607e431884b109d6074c0188725000100c619e8401044631941248f85036d00063168ba303f23b2c13e86150f56153c1b3913d0a5e14ac64a920100024a5479485e917ee010435183870492070434884610c7e09840aa803082f705ec28d805e82f730d40a7805f000a194c04e817b0385074e61a855e829f198402f407f8c5e09f475887ab1de20aaa01ac43d10a60f2c13e8eb100a2230c80a803500761fb2033c14708ca074c1c290ca80bf30d427586310abe053c02f807f1d962e8c0fc81f303d609f430a826d05da019c2468111077e1d5c743901480cf162c5d181f303f23b2c136827d0c2a18b41b387c30f5638e47f0913d091e425c18c8325063e14ac95a806706d50bb65d181f303f23b2c13681eb0c2a07b41ff8517000a186410681110a8e09ac16786510462133434886a3061a1c447838f5d0d0e0b4c21280f685a70a8c261420d974607cc0fc8ecb04da09f400283670f5638e47f0848f07c907ae21e8563022a214c01a8e87007612ac19482ed1d4901fe0a7807f0322194c00281a19fde1e1c17c80a78322068203fc20d0c6213ac2af805f1722010c500831d062a280417682fd0c5a10f41e586130a2e19cc09c80a708161fcc0f581e11f5e1944656807e841b053c318805f09d600140f68619041a06447ed85e6841b11942af86131722158c8e5877d00a2131c50086af040e1b0418a9299042e12ac7c4820c80bf017c5d1814f03370014329819b07de3fbc3c3865305a60be62c582db82c2179a169c3ef03433fbc3c0844b0ea642cc3298619034215d403582db090225520e1d0ad0bcd066e1f7819b07de00147f787810ec2123c2e48c3b066613c42f3419b800a3fbc3bf8e73211a179a02fc14f09d618c42af862d05a6) (ReplayFast.packedGroup 6 0x6162ca8fca8283203c14785b6823f29d451d8a608237066435240f78f7613ac07b88d2815f0f343ea40938fe61c2a02fc00504ce024a017c05f015e00bc02f80a7800a0cf40cd8093828239d203dc1ef1029017e017811f00f62e8c275802f03e208140ef9287049e00440f6861500be00143188093014e20fc0ab844f074e0afc08d880f0f6213442c7820b031d046e31a81a0814f00bc02f807b03e22e8c0f684eb002208140ef80931d9603ec30a8609030a029c08d843902d20fbc4538971035e0e9c4d5411b884a001430481a9101e3a8c08d85e305ca202442b82b910f906a63f087bf0ff9046e21280050c12203c75185e105ca3c3c500839f239a14644398322814f01ec017818500be024c1f78b910a71024e03d8ba309d600bc0f8820503be4a1c12781ed1d9603ec13e861500be001430c8fef1fb61e043a9844b1e7613dc2f08093014e0f9c4a0852d12d5029e00281a10d82487431689c8812700140178185012501ee017805f00f615f40e7407b80f6017c0c880a700f600bc00286190b21029e03d805f005e001408d80a70e36489a08dc2ad005e046c41984831071046e15680050236219c7f787810ea60fe208dc483216501ee03d805f005e18c408d842503a220d41e583f503660b9402f802f000a0ab441b883908f606a20e8c11b084a01ec02f802f000a074415682c303de207c41083ef08f6079c63a41d1884a001442183cb07ea0b945c8916112c61eec15f80990872210208dc07b00be00bc00281cf0236256c4ae847b1295046e15682c3244e207c23d882080f700bc02f81cf00f6109475a80fb1e1e0b940028f130235073e49e82ad1025046e08d8815087225720d9c82d0872276a0d4c2ad0e361eec41e411b855a07bc657810f0eb61bbc1488857090a213a07bc10f12c501ee002805f1fde1e041e6802f035203dc03d894a81ef03dc08d41a980be001426481c30ca5046e30487ad12b901ee03d82ad13b612144ea407b90721214418405f805e0014275805f1d963b545d18f2b01f64a1c0e7807b0d7a248c0e8839d036501ee01784eb00be2e8c94381cf1d9603ec7958005023606a42b7857d00f6282c0f28a168353017c01784eb17464a1c0e78f2b02363b5448081ed000a0e3c0f680050351046e02f802f09d62e8c94381cf1d9603ec7958005023607440788a2283a315ec2be864709d621a48fa89f88237017c76a802f09d62e8c94381cf03da3cac002811b01e206a431a8e6f1c8e0f020d4c4eb0c323f6c39c87d082373cac49186bb1fde489c3c0876b0ad208f202fc02f09d6046c02f82030d7a010a02fc05f005e047a02fc11b00be0eac017800503a2140c34681a9051e43f475183e11331074608d805f075600bc002867a80bf00bc7de805f0afa081c08d802f00be15f47de800503b23fbc0ed87810e76201a02fc02f1f7a046c00281d10c6a07641e7820100be081e4a3842d1285080600585031ecd017e28281ef00be079e07d81a683c307bc0d341d1805e046c00281d1079e19ea0e8c0051fde1e0408d802f079a074428280f71132489a0ecc4eb005e046c10181d883b722ec09288b683b31fc402141d1800a140c91387f1118d046e330811a8337036c05c83af04ed046e017811b023f15f42b7894c823700bc002811f084a18d408d86bb028e05e407d819b034206a434641c1828e1dcc16b82170d4106a62758255034e00e40f78462834f182426e41a18c9623dc23d847d1325066e212814724f618bc20e84a71209064e1e9825a8237046c78c83dc823f0014017811f129504967f790430efd047e0028619023e00bc2c880051fde1e043a98619005e1f4c0f78caf07723f6c1f18998823f00bc070d1b901c1039e89e80e72439043e2be8aea81ef1d4c1dc9155195d029e2be82c30401024e3048e691fb6233c3c0405f98663a8c21291ce808f29e44b1402f808e00bc5d1805f000a029c049858b0cda319473e82948127029c0498047005e017c28d8005174619b473e82951d9609f430a84eb01ee18b4183831281ef30d40578005174607b4275861909cd02be2128474814f011c017805f0b5e029c22b83b105d60c9a053c00500be00bc7658ba30b5e043402381ed00a209f430a8c3508ae019c1338bbf091e0c9c17284f91f2e1d42033c62d08d20a84033910c8127011c017806f974607cc76580510e49011e0178093174607cc765805104fa185402f80050c62011c03780a70222151c1df809705d60ed45eb803b05c20a5419690c708b9029e017809300de029c106807e814f024c037802f04fa1eac02f8047186a2e8c0f68ecb01f618c4002845d014e44f40038912814f18c422e81570b4218647338fdb0fde043a037c047005e017c61a8093174607cc0f68ecb00a209f430a800509d63f4413f8115172202bc17980a6808f00bc02f8c3501262e8c0f981ed1d96014413e8615000a13ac08f8619024a04442a38ae100de0bb407b818f1916011a037c1ed000a18c40ab845d00de31c4316846905410496002802f0126047c30c805f186a2e8c0f68ecb00a213ac1b3854f0d3a2b8409282ed00fd049688e863109d6055c22e8fdb09f630cc3cf8dbb0352346208fc02f00be30d40498ba303e607b4765805104fa185400284eb1fa209fc08a8035015e2b8405340af8c5a0dec033921c814f))))) (q (q (q (ReplayFast.packedGroup 6 0xaf421b864d03661db437782e505ce2634277863b1ce1043e01c802f02c2043a0b4c05911620a644ce88651352041c012410f807200bc0878061116200e401780590c1206bc37f872f137e2674083875501d626a2087c02f007201840b080ab021d058e4df8487116105862ba89d2821f00e4017810f035e18240d3880f1d4603ec2ee82e508823a4c492410f80720534017828b13a60ac445886f3074625ec30487770e821c243af87190eda043c22f89d10ef61eea087c9bf136a3ef424889a8802f005c01c80a1805e259a00bc0a100c200e401781ab005e00e48f884eb0fc6053400b8101937e120c4ce4017834e203c751803f09aa135c15887db0fbe267437980ff002d03f683e916c8163069c458810713390286017803912ce0184070802f007206ac030814d014102ae8b287f1206902868f884eb0fc60ac43ed87df137e254445886f3090e043c0d3880f007e03f426a84d7002d018601c802f12ce02c401c802f02c2058c61a81ab105625442be81ef0e2a26740828061105630d42a189d112f6254410f84d303de15f4458810105221bb4117875f015602844c64163816230d40b080b1005e00e40d5882b12a215f40f78715133a0414030882b133a04144a8857d035622c424581e082c302c401c802f02c230d441589bf12a226742be82d682c300e4058802f186a26fc4a8897b13a20544242847b131a13244da415184f2182415b40b1807200bc05889668227120c1e28621092a0542058c18908ea00e401789d3105626fc058899d086a0582058c039005e26fc0b189d30aea20ac30484eb022609bc0b48543254602c42b18b91038d05a601c802f137e08cc4e985750fbe1f6c415860917222634242839b04fe06140b489cd0dc212fa137c039005e0a620b1c039005e274c2ba882b031225440f782c302c626741c58475137d058e0c48475007200bc4a882c303de062408983cb007200bc4e989bf0aea20ac30484eb02c6150c95180b121be3b740e3c8b1206a123c4c681c70c85058e4e989bf0aea20ac3048edd131a12147d681a70e9a058c0af8670822700e4485811283130b142128039005e259c4e9857505b6267417584431056041433689a9078a25ec15e802509120cf423e898d04de26d473c818885d7274c2ba882b12ce06ac4a881ef088626a408283611162018619e826500c225ea16dc44d058b109401c802f058a0b6a170c4830b6e057c7fe42db933a259c41589d3137e05864bd857505ae25442418105057a4244190838b05ce13cc4c6858b02c2274216bc1ef05860e2a162c425087a044e01c802f0c12259c41589d3135226fc2ba8113092a188416288b112f60af41d6898d0b160bd404b837106662744269859320350b16162849e822700e40178951058607bc4df89d30aea26a4309860909d612541d6898d05ea0b5c23d8487136a22c432283cd0226033c35f80fb12f62744951850e85af188424a82c30aea18247b44299857a25ea13fc7991f963c0c7bd849b0932165c78640398c52199401c419784fa065c765807b03e62e8a0aac1551d9506a655a8141812e136a01cc14100723b4c81e8451063e0c640d4904100d505069338140841f09541468544828300e40a08ecb174607cc0aac27d0c52199c81e8efd0aae01ea0a8c15102be0554803875482a30f1425e8ecf0e96054439a4141851e00e40a0895d0c52198c0a08ed3084a199c77e900912ca25644ab881512c20f1424a8595041e05448f141419da6109481e85430cce3bf480486290cc609fc4cf89bd132626e44b883c50aea134415e814084ff199c77e90090c52198c13f8299020a083e76984250cce3bf4804903d0c52198c27582d715c215144d189a7041e25fa16bc3250c1e162c246812f0b36196214cc6091052205c40e8575057a095213fc609133625ac4cb898f0aea0af48bb408f811e02e212ac4950c423da20cbc27d01b6031414c824f02473bc490e40db84fa2e8c765812302221a7c90e40c585aa01ee10c90bf243900e6769845b0071018612a82908073199c31484eb007209f45d1824f250e3bf490e4039a07a1574030828f1da6111c33382cd04ee034c06d87d7207a3b4c19284eb0406183c256827b0aae0c6401c81b901f61f2413f8c9f02b2351201cc4eb144600e403d80c502ba065c857858d06da0ccc15cc49522a2268a0cbc2b9032d095e4ad829112dd03164b181ef1299018681e855d207a3b4c19284eb040610942a186670c52183c147812f0aae3bf412b867700c232143fd8815102e204c062882684af13ac511807b04ae32143228060857313ac2498038851f1144769425789d600e4832807b038e13ac01c9065090e140c0cb849304ad09fe0aa8165192509ee09f81b880f701ec409426188222aba12bc60909d63ff401c42558dda1b9c11786f7047e100c7d04223850a493210dc86f161a071c486421196a634e2030c0611d7a052a106c2b10cea1b6a103c16502be3232100cb77112a42ec76d893883cf2ddc44a8b471006237449c41db8b421faa0ecc43b08e9044e74983cd21d6044c016834511d230ec23b8369245e0db20e8c621093a11f48cf40c583de03120d9c6091d461bfc147874f0e5e0faa0d7c8d9147e0b1447541ab8356279415f8a3e83570b0c15e89f483534474480818f8c8a06aa00ace730029) (ReplayFast.packedGroup 6 0x39f476581f10f5610f41e58b91006a30d415a89110056024a030c04b0cd6005c0f88ba304fa13ac0308ed500ce155461a8065840a1a7c3e58065227a03741ef4067809630d401c802f09d6222400b80611daa00bc01c8ba31d963cac07d808080c3012c00b81f1174609f401c802f09d6019c2aa8c3500fe1a7c051806080cf012c3358017174639f476580390c2a00bc2758067033e3f44088845d02ae065c0a586c90bea1b9407b80f1215e1f540d88153059a172c09e8bc5055103de2548b53033a32cc6bc8db902b20832033cba304fa13ac0338c35014719ac29a87cb0baa2242033cba31de230d4030c66b174607b413e84eb049e14d43e585d5018640d4030404b802e3b2c0f88ba3007200bc30484eb00963b54795810d01620584033854311624a8c23480f703e6028c4da8b5316060c8c4bd40f783e22e8c275869f221902c60f881c10775019e017801700963b2c0868ed5007207c45d18067016207cc05180f71e562d4c76a8059174607b4304880f0bba3da2058ced51e5601645d181ed0c12030c40790fd0bba200c7b440678072005c0258ed5005e3cac02c8ecb01f62e8c0f680f70c12019a040c05903da18240618067901e1bfc2f084d10e5e2c6c47083e68097005c76581f1174609f401c8615005e13ac025811102c2019c2a192a3057601fc88386c1221a26d410b80070392059a03fcecb057618b40888fd1174609f430a845d02ae487406d800705361b241504067802e3b2c0258111005e00e47e8819f03e22e8c13e8615050e13ac03383ff010201fc05885170576041c11981f302ce1944327823123fa39f434880b91dbe1a8c1c48375061e0acc1648710820f019c00b827d0c2a012c7658039005e3f44275808100fe02c415d86c10c5e03ec5d181f10d3e0aac87b8f890b4a0cd45e087d70076041c7c78260820f437c19483c305ca267436889d0816318bc00b8ecb02223f445d181ed04fa00e430a802f09d6157c05881f3053616842908c7b0842176471a91ef0fd2322c57440b1802e2e8c0f68039005e13ac42582bf12f502063178fd103e22e8c30a805715ba19141e99029122207741f48231201d01fe76580fb174607b413e86150c12203c87e86ff099e1cbc3608b77163e22547ea8b6280cf005c765804b02223f4401c81f1174609f430a802f09d611740ab80b100fe041c0f9829b010218b40518067243a12a45a9852f000e3994659889702ca3782040cfd102ae11740404107802e3f4401c8ba303da00bc27580db0c5a041c15f884a81633f440ab845d1d9607c45d1805715ba02c40f9829b0b1623a2058c0db0c5a02062af87b880ff3b2c7e880fb174607b440790fd0bc216dc58f404b8072005c5d181ed1d9609f401784eb00fe150c45892a3010201641b385350f560b5489e800704622744476897b09a60b0439b82e5016238e4195821d0706012c49b825281632e8c13e87ab227a001c8d4408189d64a8c31688b10a863b2c0f8827d022a13943898269136a25ec0c38081243a12a45a98217180a0964135408189ca3b2c2c2803480ff005c01c802f09d6020403f88ed016101fe00b8ecb01020d9c076827d0f5600e45d181ed005e043c03f8fe1084a38e42478143127624e42c991eb2099050e1608aa310b62ac44908eda821f055c08382c11256204448681131229041e0ab8aa310b62a340898a96816309f4765836701da1f0c3d5805901f62e8c0f681f10c2a43f492e880f0e92133c2f080b1074e01fc7f08425040102c602c81570b6e21bc586890d085e2bf2040c039002e3b2c0f88ba3005e045404081f301ee058405890350e86459207bc039005e22c4160897a81632e8c0f98ecb006a07b487e925d0e92079a050c82b137e22c421789a88103005c765811500722e8c0f681f104fa00bc275869f0fc6030c0b18061a4ba203c751874909a20b94500921d0c5a224c5b98935085e2d0a00bc0170cc2018200bc039014202040178039002e018427580b11d3e03dc61a897b12a204040a889d081630184040802f0072005c0588c3512f60af41528609137e26a44e9810110ca188424a85750bc902c60308017010200bc01c8609137e25ec4d489510afa02c407e899d0202219410740b1937e26a424a862112a2274c070810110ca14b43f34081802e018401c84eb016203dc61a802f0072018405884eb035e18244448fbd00b2193436e86ef0dfa020445840f78a86071495140b1805e00e400b8061016230d427588ed254603dc0d68168816300bc01c81af00c202c4275888923e2182402c864d0dfe1b7437786fd0e5e22c40838a8d141e050c58f4107820e434414886ea816300bc01c80f70fe2114c15a408192a225ec0a189d0802f00e40178967002e19ac0308039005e13ac05882cd186a0994188820323e206ac07e808115ba015c2c18e8307520d0c857847706d60dbc6118319063a481a040c4eb1112182487e864d034e28b436e80fb010208fa07ecc3501c102c600b8061007200bc61a80b081ef1824458897b135227444da856f0b4502c607b805901fa47c42758889016103de7de80ab01fa47c487e84eb0c12222407b8ab112722d1c0d382e50b4603ec7498b62802f00bc01c8967007200bc0b08061021e0a9401c802f0202018400b810f054a00bc01c89d3005e00e4304899d12f6)) (q (ReplayFast.packedGroup 6 0x229a07fc0ff090a120c23d80ab0072015c08086bb08ce25f486990d5132d040602b9263021103fe018805701fe1aec0028101020a041c0b1c2bf12a5041e7f7877f1ce63e744ec410585860a343e241018d76232a07fc057015600e400280cf0d0604044ff850301c31e9c4d38181134502ae01c8001138a26dc0558483031203844ca40ab8002015c4a48579007202ac35d80cb8002001407f40ab8002001407080cb06ad00e602b80050072000438b815107de184405586530cd6156419f85810bd6058c859845d09061ab41cc90af020d02ae1f780050385015e01c89bf020a015c055862f02f6051c22484450366184429b818d223d069e741825a82f7041402b866b015618bc01c8001138e2544308858102f6170c0d38a51035615fc5309011109a429c8578a6d078e124c17041a792a226740d3857f1319069e161860d0b02184433587770e82069c43090af10fe404c19b8894834f18343bb8731071610d47cc81ed126505ee30883f107961b8c21e8ee1165a07741044105807226fc05580390002120c4e38fdf1339015e01c89bf0072259c01c80ab0c1a05ec3ce805703561c347398449028e18bc93d80730382064c0d340578072254416181df133a05ec3ce80ab035a274c41584350716041419081ed05ca24c44e689d100ae25ea0efc03901563f7c0d641a793a627345bf89b482f700e48be8039035a2544161860d0e1a39cc86a89d321462732096c2f721aa161c308862f028e11240c684450a25033e229868305f6161c43d88630b4e3ed401b817b21f20ca2055c0390002033c0d381df0156067c0708add037a2db4241812c83bf069c06780390002271c19f81bd02c62b720d3c0cf0072069c0d98537037a463c05290a70b02184433590af16a606ac47341c98e321e8440041c78b02156433586e50ba106f62ac861105ee1e5425985ff0bf217cc94f868e814b16042ac9279014a49241a941b3807206b600089c6834f033c33580390002271c4d489bf0ab20cfc2c0816302ae1c7c22581a6832f11740ab812f02061d5410d8d2882c746141f89279165a17cc09140ab81560162096c001125e038458a41018c5a0bec229829d0ba5033e01c917d137e065c08080390002271c8be89bf032e033c31690d50ba604b48b940cf800200e44e382fb137e45f40cb89a9090a11ec4e98163139a259c4c689b500fa469463480cf12f61e840f680fb0dd20a420d3c9a91056259c847899c832f06ac4d489670c1a09520c4c8f50e661fc428541818c0e06020c3ce690f0e19fc2914181a44e1c64203416982d215e45aa8b3d085a39d20b4c61d0c0e30cc38c87a7167a101c59c405789b2187c2ca82c30af2183413c82af043e1bec3b1875f187e060476087a500ae48b432d41618a4205842418b21141e2bf458d8a8d163e1da478282ae82c314848be87190e121e843af91f3233e1da44178803169228541578a9682bb264c4cf865f114d05464ae82ad1041052e0e785730bcd0526081812f0421050e7c48e38827b0264913412d879a04b2049c345012504b6322861322a6460a094c0011f7a1c5a084c871079e256c8dc82ad103d041e2e48eb881ff23bc1b2922680af121423d805722c62b4c728830100fa161c07d851303da0a4454d40f78ab63d3a073c49501cd039607f810905121894072877881cf12ec79a90c881b713fc03e4039a01218a43318ed308b640f42ad828f00723b4c212903d0a86000451189b706ca111c18c831f064a1f1c13287d7095a09dc069827b01b6039c1b683330572270a073c017009e039c00b804f0e323ff47bd874916aa19c43c9885d158644ec5244039a07a156c01c4077825e166c80c81a50b2601da01cced300021144223803881cf12dc5aa40dd967a164c59d40db82ba223423c888a809704fc0da403992be22a44db89a120f22652018c41b0af215b44a640178c16183452c40018002198402540018096146c0004009974607e476581f304da09f43d588b880030024316804b002e13ac00080db005f3b2c0188ba28003002402584b1002e09f401c802f09d62e8c0f88ecb0cda39f40308217250e1c94000826701ba191494a88b1136a061c4bd40dd8f86092c3b3832a8147185413e860503e2091c76540098096146c004405386c22672004c04b002e09f430a8039005e13ac5d18ecb0cda39f477881ed0d52099c15585f1013a028c19e8031044e099400880dd0656014c0048583254503762e5855e801325444e8800912f5028e00b827d0cda2e8c35481ed1cfa00e401784eb0a6a074c1ed92a310b216842908cbb02b23602049c3d9165e48bc2384081822a04a2030c62d01cd012e00b84eb1746012c038806709d6005c5d1804b00e23b2c0f8827d007200bc0308543186a0814008824f0dca077c049910d0c1213ac0404093802e19ac2758ba304fa00e40178ed51fa239f4354845d02ae0cc407b80f100a502068f98c3501ea030c0408f2b00b227444448f691f9216644174081849e04b405180af22ca2492038cc35250d019e0338c3504fa18bc37282ab029219ac5d180b11cfa3b2c0f88615040a41d400881df074e06740388bc506a21c2c13e8615082a0ca2038c6e50cd616ac1aa8583011a317405c869117ee1a1c362837500ba097c31f8071037a30da033c27d0c5e0aac3358ba30162) (q (ReplayFast.packedGroup 6 0x1d0c2548881017100fe25485a10a422d4c06b8e331a7a36fc7048df7007e038c02e81d705d100f600a8057004a000c068821901aa011c2a182310079011e2c4850d0a2a17cc0fe814e807b0094001858900ae00f400a80f70756034406a8219214e02d402181fd005a0514934850d008e03ec05ecb9b02e9011e35d86191cd21dfc739878108961ba402181ed081a21b402381e921a102d607b81af0a422bb438c876d016a099405e40b581ee1624128841903fa02d48d88075005a0d340a281cd010d0356001802500ae00f400a80d106fa08c406a4069931a274c2bb806881ab162407b83ab01a208643448617028a0bfc172886b03da142484a80fb20d60354132811901fa001408241198756429c35d811f0dd606bc5768176820b0eac07e8e690f02112c1f6886d1dd503f685381af0a422bb42de40d5828a1a8420c8f2d236201d406a8473065e021c2128005001639d2068d0e91192042205ec5bb15de2d2408c8b78807b005402b802501ee000c2c482f7021208641c18095005a051493486a10a1a144c2a180fd0952066408d85a1046200f4165812502e602f435d86eb0a422d4c45280d1020902f62d084a906aa028405e8db91be6399472d8e190d0a4aac02e825c824b0ca421280b7810e02f473a40878b4212a42908b531c3d00f62d081450d42046c0cc84a90a861a2430b814d0466021c0b982cd049202dc01e86bb0dd614845a988a501a335fc7268e091cc208840f1403d8952028401e80bd82d6434c0c140b78952041435d80d1007a352c6e58dd1016e33da043c689028a066430b8355029a08cc31382cd084a092405e80871cd21dfc73988791ce9021e2d084a90a422d4c6bf8dbf1972021c68e40bd89520414734877f1ce6049405e887919f104962548879194504162d084a90a422d4c6f340fd84623dbc23540d18756028473487810f0e1e24225867f0e9a13044dc815d12c604ec4de40a196a6076a04ac589003a07f404a925280af005401280e102ae041c02b80a1000a194c0228fef0b2a1e1c774867f046e25fa050c1071352065c22587490141027e0ab845d0952052400280d080af000c01280e1020a00540ab858905ee015c002809f0ca503862ad903c802b00947ef8014811f18bc1c2863d005902260478f2c802b000c00a802505f6042407e83f680170f3c5a9800b02d6181c0f4863701c2040201ecd791bc2345c0d18e2d011200f2084c58909c607d428940fd8bfe42ac12c40158006009400a858905f63a4c1219027025603a40574015800600942048003004a162400a80cd85f634bc1fa8243204e220a00ac00301fa00942c482fb002a14342ff824307f5005617d8425079e03fc25481070002150c19280150b42041473a89a9035e148416c8c771c66467c7268cb9019a0b441ae81650e0d041e0a889be802b03fc08284bd1d6e1d1c2908014820b186431089a881ff17245a940fd815200960128c3500050096012800101fa3b1c075806281fb000421f8fbd00c500960008025000a26dc4d0842d019d03264e289a11dd216544e04025835a000c000903d1da6109418c8325063e114422d850b025e202c4ca89b702e203240c789a115c20092064c171095200cc8818d311a6e323469983e70b6e0d7406482d108961c1c3a482070979039e317822281cb173c2138b1481a7112c311904f14ee1fe43fb8b1511ca120c21383c501c9032e1cd80e6814f43fc5718b3f10a22df41cd84951d75015e0ab812f08ba040c02b403996da2cfc497888f17062df42178f352349000e001803908ea109405340ab8c3230cc21286070e321e840c290c90732123c679409f808a061c2f340838a420742001c0390cda000c19e819b0996027c1398082814b274c1b189d0813f1284252902501a602e2041c0390006029404181bd0bd6016a041c0390cda000c05280ab067a066c04e84cb0fae09dc97a84af01a606e4396871d036e09ec861800f88da003a034c967116208e44ce4053935226344da81bf13a1000e01c866d0d4e00e402981d9015619b41a48443025e040c4a8809f000622c4041898c80ab0a1402a4053815600e40d580a50196014c2c0890f04ea15641de806906f242da029d17d105626a402988b08197027401c40ab852600e2052c03900020a4c4e3409997122d94577831b1715015e29085a11a7500e602b8005000200e431780ab013210cc24180a50cd603f40a380cb06ca489c2b581a681fb00e405580990906029402b8433000a000438b81cf0b8603f40a58005039e058c91340fd855a0b0c3ec40998132015c00090b301962652055c057000226dc0658150814b00e404c8057014a02ac065c449025a111400640ab800a073c0c886530af2489c1618162814b00044e289950866032a04cc0571fbe04a201cc057000a000401c80ab014a02643238619034219142a489b70906265204cc057007202ac05286bb000a000407e89b7037a02644fd922681fb015c01c80ab014a1aec0028001019e071c2c78eea819f04944d040a581fa114c052820300860bd42ea8f87076502ae01c8057015603fc4de80cf020a1aec86989b921aa01aa082d2630d060f3a067c05701fe26f406786bb000a04144ed85790279041608289470af2489a067c05701fe02ac01c860724c6033c34189ff0203267c4b889ab0b46) (ReplayFast.packedGroup 6 0x5c3088325003301dc1134017889a033200ac50900862c0c034400d8bfa010411880272439002e00180170032002c00a81c50019005600c800b028e18bc00180170b1218442a98449031a0054084851303fa130a00ac449063a49ea005c0190006005c2c486110016093400684df0bbe18cc3608142801b43a42c4801d0a2a14340fe80288017000c01281070032005c308800b0aa615640068a01002a07f4280801f004619141e983a7240646ac199808f0b4200ac80a9067236900ae2a18425064a0c7c01589d3131a0e6c098804b1961008e0058019001a280401180e7033a46d2015c653008a30b42f340238006005c00685530212086200fca01012e459a006c0170ab2154c0018025003218bc2c48611001613fc28482ff063a0bdc177831501160e141d3808f22f216843698605001a3f0404d86a0801b005c28480030b12002c1288265004a15642a984ff05fe006430882ef074e168417b800d15da45e404583150a8602e41cb848f0149007610c80e706f9005608485890a26005404880288033000c00b85890016006400e84df2006154c0118632803b002c00c80170006007c8748219003a0df4011c10b0b3d007e00580190006005c308802b00e60c7408482190046007c00180170b1200ac00c8073063a04240058219004609c40f6807501721a2c1928543004a30d434180bd0d4203ec085802d05c60ccc1c88347035200f435d8701023e1bac47088a515da40dc848403d8142186473487810f0e1ba4225867f04ae10c47e982911481007e0b6801e8057150c0128003001630d400b85890c2200ac13282cb0ac200f4023803e80ab21b432b403f801a2d4c57680a48057002c00c8003022e150c0128c35002e1a0c30882cd0c9e00ac25a817f02fa101407d82a7053e2abc1e1803f03ea1424016831705be06a48f788650952028430c8e690f02112c39d83e706721cf201fc215001a21944df899d026e26a2015c0030016006408b8543004a30d400b85890c22109418c8109092e08642808f2d005605d435081b10faa02da015c16f003f0a9c14f81b5062e3bea00cc0250006005c2c486110016067c08380190c5a137c85290030aa6102486a863303ea07f41778359049a11740ab80df0d920c5c302801f01fe12a455a80f3135235e465986211fba289200cc003004a005c2c4800b003243a4015845d02ae086401f80c704f6459c1db403f807e0b2c2b080ff095237847318cb3000a012e0b2882a807f00fc945804a807f054c6fa80051055006600180170b12002c00c80c7064a0c74084801503fa1aac09c859c8033000c012801902ae11742a18c350b42023c3e6881b196d00662a180250006005c2c486110016036c17d89452156042409c8019084a086401f82cb008f0924613403f827e30d479681b1015e03fc73a808680570bec03e850c804b038400bc00b002e18bc0018001004a3b1c0318147089230d493d8179022e01d40e081930abe02e40a080ee802f00ac0058003000200948048c35002e26544db8483134203943108495007e271402380051ea61f9c428844b0e320a344724047800226844ca8483008e0e6c16c4047819e2b8a01fc6b91ce100f62c58097184d00ae0058003000200940158c35254626dc064803d17060d54053403da546032459f8b7d170612540698b5a8057000400b86290cc640f47698425091a116c02789b713422654570820f04aa044c423402580020a3c1528062803b162428684e1008d00562c492528017000c61a8003004a162400e803d003a002c01280150aa6071200ac025003a137c005801500061624308812f214a400c0fe82ef007d007600a8055223a002c00180250b1218442e090a700ba0074013802b09c607d4874828302660e9c006886b04e2150c0d78aed0a423f042d080991f963b645fc810300ad0176005801501d6009400580030b1201542e08015223a017404a82310999025600180250b12015400582190b82023c2d080e7002a44741be805d03fa00b401491ab07aa0e4c30886d302ce025455784c2812b168400580250b82023c3698333020e015400a8611084a025413085f7091e39d4576889522a2224a04ac12f00ae057c04a408f811e148204ac1a5020604c4298408f8ca61654022405d825e1624853800d020606bc57685210b42494c7e480c70c3e209402bcc8f02ca34b202ac00b002a0094308800305ee042404a8055028e112426140558b120bdc86a8109012a00a42898611025e00fc1ea91ab06820d1402a80570956405202bc58905ee435408480950052143418f837280ab0924044403f870a00b40b38f1d00a900a630885ff0bf21384047400b800600942c4800b005200f60fa90a480530054012800b0aa20eac26f862d000616243088553214a400c126863306b207f417283170952027c0149201052a1b340028b52805305140ba401f800a0e1418b80ff1ce9002e00180250b1200f417784e10a26002c12082451e59002e02b8015007a212400180250b120bbc270850d017a00ac02e82190a2600a400f8393059e03dc3088233032a0a9c14f83170952002c01f8b93049230145e68f83182e2f6c0dd80bf0396303a01fc00b0756429c000841900ea05fc2128e75035e2bb401f8099075a040202ec003007a00ac2d082310706007c014802b1ede)))) (q (q (ReplayFast.packedGroup 6 0x2c80480010022000c5d1827d00163b2c0308217000e07c4316800109ca1c9438980a3095200cc366400b803e003c002800300163b545d1827d1d96044409186290c2e17c407d80511fa200042e280ad186a265400b8019009e006a00fc00300163b545d1827d1d960444091800f000a18a430b85f30be217d407d80511fa2005c00f83a503f607dc010805f00d627fc73487870cfe1e042258c3308620afc481402182220df4734877f1ce61e043b0844b01f6161c0ea88e905c60ccc02a8fd3143206847e992d9164e44b4594401f801e000c0058ed5174609f476581110246185c0028fd10c52005c7348781089603ec00089950abe007c017845d0b42399c3f792d901b9007e001800b17463b2c028907501f6003c76a827d0222048c30b80051fa218a400b8001132a157c00d848300be117450d80791c0d006e73487810896006a007c00300163b545d1827d1d960444091862901f63f44000800f03f600bc349400f8016000c76a8fd1174609f47658111024618a400b85f101f6014430a8001001e1714349822900330cf413a805a802f109423a8156801f000c0058ed51fa23b2c5d1805104fa044409185f10c52005c1d281f700320df401083930caa39f409f801f067a099c0268e81204a003c0db40219746005c0fb8ed504fa3b2c08881230c520a1c01086550a0e3bc473e822b0b42148465d813f1bf2382c6c081590d95008676a8ba304fa3b2c08881230c5217c47e88615044e007e56e802a8033161c0ea88e908ba055c25480a0802f3b545d1827d1d960444091862901f63f44000888f002e4a8c2af866d0d5239f4010400b8062001400c80030046002c0ff801f0b0217ac33585590b8a043437285d10d5a163c777401f806e000c00f80310c3200140138019001603ec0fd80251246198443289ff244e39a43c3867f0f021d8422586790c0e00e431585b9047a1d9460383ec804b186400281fb13fe084c012833b0eb21ac40ab8a05057e02aa01bc031000a009c00c80030046002c0ff81f7003e07ec09087250c32242c29c80248063010401f8425004e000c00581fb003e1e7401b88d70032008c2d0852108ea00c413180c3007900c606180308083009c00c80030046002c0ff801f0b0217ac33585590b8a03b407486e506161744239858f139a274426c8052807f009c00f803711ae000c00581fb0046006407d827d0f3a03d4061804104ce1b5c06283670f8617d445f803e808314842d0803104c61f5201fc805133900f646b879d0b42148401881350fa900c62548b53006100de00c80030046002c0fb82fb006e109444340378006002c01181ff003204542e28027003e07dc3929035005726344e989cd1352032c4df40278032000c011800b03fe07dc00f81fb0b0e0bdc013802b006e04340c5811d0b8a00140498865120218640124039941a1f0201bc58703f609f406282430be212cc30c800518ca055c1d580248057009c00582f70b0e0064001802303fe07dc00f81fb005604340c5811d0b8a016404984a916a6030c2d0917d0a4200c663b81c8805709f406282430be212cc2c381fb18ca11740ab810f0b4214846398161137d009e00582f70b0e0064001802303fe07dc00f81fb04fa048439283c9022a030434a8037060a01ec212831f064a171419983450c2e0dcc8b48219027e021c73487810efe1d847398025123a1b1c16340259cd219e4303839d00621bfa011cba30005007e0058003003218a4054827d01ee031200ccecb000500464e38005134222a44e38995091647d2005c00b0cc20042009cb7d12121472008c00300163cac9338ecb01f600040c48011186a4a8c00b861d0b9e39a43c0877f089639cc009844b0032006e96c89a080332c1457a91a51625005e5b68b7d11ca2cfc5c18f510e550046000926703123b2c79580fb0b6a004434980050c3a173c7348c330f02112c11d89fd25b23f4c0788b24802316d425c92a3002218742e78a23186500465b68b7d167e2e0c3f191768017000c76581f1174609f4005866d05263bc473e86a90556099c2f880110a6a1f0c20b81d30469005677581e50449004604e800b80063b2c07d8001001626844db8f331329002e001800b186a00040018ba3001607cc0aa92a3002a00e437a8010802b09f40368ecb174607cc03d85f5024e0d1c07a84ad08e500460198e7480172e8c13e80010a6a093c008828f024617d42f886170b6a002c47a80f50f3627f446280050dea30ca005c5b51dba02b421292a300723fbc3c4874d0176002c32381691181002e95183568007002c330800b0a36002c00180010526018c3088589125a005423a833d044e40942fc824906ed0056001800100160a4c0318589002e005400c80030002002c149806321d21624801837d0c5a09340978611125a40e4151819901f217ec11340198006005461a800100160a4c0318589002e1844336801b0032145200dc003001619b4000829300c600542c48c35002e184417f82f70036006673e80188037162400d40158016000414980630006162400b8611125a00540118003001619b4000829300c61624308892d002e005400f8e7d04ce0ca2011c5890c22144c24b85f9172500562ac8553214e142417b8043002a274c4c689a9035e26742158577010621fa00fc2930002018c2a985590b12) (ReplayFast.packedGroup 4 0x17e432783ff1de239f400e80e70d0e1a44337828120320b3c351838706123d043c6400d8006002c0038ba303e207dc01483a08017001c001800b1746448c3278ec70a363bc473e80670abe4a8c14a400b8016001c0018ba300e2146c033400b800e18bc001827d0c2a00045d181f11d963b1c05880fb0abe4a8c28d8ef101ce0aac0058367001a1b0c0ee8a8f09da0b7488785a123de003c86b83270f6a0cb2007c42508262f8c0098015132900361e984111df6003418380d8801b023401d8912801718bc30a83cb03ba00d2003c00b000609f45d181f11d96001c76a810d001a155461a866b0b8a0192006c00303e2002c7658007021a11a45d1862d001a07dc2a9837d207228a419a815a801b0004001800b20123b2c07d80071e563b54008400780063b2c5d1800b04fa0184003853700e1001e005800304fa3b2c03082171746001c0068111001e154c1be88771451003e005862d000609f47658061042e18540f8800d05760c5c8048fd1002e2e8c00380fb00024a1c017845d00fe0d7c3648543010a18141e1800f21622652007c90906950036005800304fa3b2c03082171746001c07d900903e218b430a800f11e2090c2a990d5062e028c328864f001a0a5434889ff0fea3e3c00287b311ae19a406187291009003e0018ecb01f6)) (q (ReplayFast.packedGroup 3 0x144804800d03e6004c32280010f56003c2118049091e0012009c06f03d5003613e862f174617e414b80510c9e093c34f820b0a7a15543db85a48013002c00380030012137c1d08ba28013001c00180b1001a000c005800704fa3b2c040900903e22e8c30a91c90c5e07cc14d8565005a09b400487ab0846493c2478425000a129c1f481f1174607cc016829b1d9624dc04488be800b000400780051ce9003e3598aa8801b000c005800704fa3b2c040900903e22e8c317800112224a1c2ff90f70a3614f42c785431046271c5ea8eea8017001c00180b10006001c005800f00190046776803a801f2e8c0fb81fb045a) (q (ReplayFast.packedGroup 2 0xa5c5d18051016200040fb86450ca244ac2ef900305a60df422181428003000c13e800700122e8c2fd829700a20044005851707fe1a8c00681f304621a4400980050f5622e40004005822202cc76f82cf07120c3438787111d4e3c1c81585e905463d7434340018006001c00580090bf618bc13e82971746) (ReplayFast.packedGroup 0 0x30c2a09f4003800b0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32371 : (runProg 6 (evenMask 217) (s32371,get4 s32371 0) p32371).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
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
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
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
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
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
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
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
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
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
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h69 h80 h84 h91 h94 h95 h96 h99 h100 h110 h117 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u96 (R u95 (R u91 Z1580 91) 95) 96)
  have u87 := (R u96 (R u95 (R u91 Z1584 91) 95) 96)
  have u79 := (R u96 (R u95 (R u91 Z1585 91) 95) 96)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s32371 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4737 u93 93),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z911 u84 84),Z5265,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z2194,Z6276,Z2194,Z2194⟩,⟨(R u121 Z2962 121),(R Z7669 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z247,Z4883,Z247,Z247⟩,⟨(R u121 Z1271 121),(R Z5539 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u62 Z2358 62),Z6725,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3337⟩,⟨⟨Z452,Z5013,Z452,Z452⟩,⟨Z1755,Z5762,Z1755,Z1755⟩,⟨Z2590,(R Z6975 u99 99),Z2590,Z2590⟩,Z3613⟩,⟨⟨Z599,(R (R Z5140 u20 20) u84 84),Z599,Z599⟩,⟨(R u7 Z1992 7),(R Z5858 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2809 126),Z7292,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4761 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1038,Z5296,Z1038,Z1038⟩,⟨(R Z2240 u99 99),Z6392,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7798 u99 99),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4911 u20 20) u84 84),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u91 Z1381 91),(R Z5569 u93 93),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2428,(R Z6789 u80 80),Z2428,Z2428⟩,Z3388⟩,⟨⟨Z482,Z5034,Z482,Z482⟩,⟨(R u100 Z1862 100),Z5786,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2629,Z7048,Z2629,Z2629⟩,Z3689⟩,⟨⟨Z653,(R (R Z5159 u20 20) u84 84),Z653,Z653⟩,⟨(R Z2053 u36 36),Z6008,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z7372,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4785 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1103,Z5363,Z1103,Z1103⟩,⟨Z2272,Z6488,Z2272,Z2272⟩,⟨(R Z3121 u92 92),(R Z7824 u99 99),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4933 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u62 Z1510 62),Z5718,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2480 u64 64),(R Z6886 u80 80),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3489⟩,⟨⟨(R Z518 u27 27),(R (R Z5063 u20 20) u84 84),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1898,(R Z5807 u117 117),Z1898,Z1898⟩,⟨(R Z2665 u99 99),Z7186,(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3739⟩,⟨⟨(R u7 Z716 7),(R (R Z5178 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z2075 100),Z6060,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2905,(R (R Z7437 u80 80) u99 99),Z2905,Z2905⟩,(R (R Z4126 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4857,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1145 7),Z5380,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2304,Z6660,Z2304,Z2304⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z7847,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4972 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1704 65),Z5740,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2541 121),Z6911,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3547⟩,⟨⟨(R u28 Z560 28),(R (R Z5083 u20 20) u84 84),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1949,(R Z5832 u117 117),Z1949,Z1949⟩,⟨Z2729,Z7268,Z2729,Z2729⟩,Z3803⟩,⟨⟨(R u65 Z849 65),(R Z5204 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2151,(R Z6176 u80 80),Z2151,Z2151⟩,⟨(R u57 Z2945 57),(R Z7483 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4278⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4744,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z915,Z5271,Z915,Z915⟩,⟨Z2204,(R Z6296 u80 80),Z2204,Z2204⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7686,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z270,Z4887,Z270,Z270⟩,⟨(R u28 Z1291 28),(R (R Z5547 u93 93) u117 117),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u62 Z2365 62),Z6743,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3355⟩,⟨⟨Z460,(R Z5017 u117 117),Z460,Z460⟩,⟨(R Z1787 u36 36),(R Z5770 u117 117),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2602,(R Z7020 u99 99),Z2602,Z2602⟩,Z3642⟩,⟨⟨Z612,(R (R (R Z5144 u20 20) u84 84) u117 117),Z612,Z612⟩,⟨(R u7 Z1997 7),Z5866,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2816 126),(R Z7304 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4765 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),Z5305,(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨Z2245,Z6408,Z2245,Z2245⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7809,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4915 u20 20) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u91 Z1387 91),(R Z5575 u93 93),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2450 u79 79) u127 127),Z6858,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3425⟩,⟨⟨Z486,Z5039,Z486,Z486⟩,⟨(R u100 (R Z1866 u99 99) 100),(R Z5792 u117 117),(R u100 (R Z1866 u99 99) 100),(R u100 (R Z1866 u99 99) 100)⟩,⟨Z2640,(R Z7078 u80 80),Z2640,Z2640⟩,Z3696⟩,⟨⟨Z660,(R (R Z5163 u20 20) u84 84),Z660,Z660⟩,⟨Z2059,Z6020,Z2059,Z2059⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z7379 u99 99),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,(R (R Z3903 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4794,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1114,Z5367,Z1114,Z1114⟩,⟨(R u100 Z2277 100),Z6516,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u62 Z3192 62),(R Z7828 u99 99),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u7 Z341 7),Z4942,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1521 u32 32),Z5723,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R (R Z2503 u80 80) u110 110),Z6890,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,Z3501⟩,⟨⟨(R u91 Z535 91),(R (R Z5067 u20 20) u84 84),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R Z1918 u117 117),Z5814,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨Z2671,(R Z7197 u80 80),Z2671,Z2671⟩,Z3759⟩,⟨⟨Z773,(R (R (R Z5183 u20 20) u84 84) u117 117),Z773,Z773⟩,⟨(R u57 Z2095 57),Z6086,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2914,(R Z7463 u80 80),Z2914,Z2914⟩,(R (R Z4154 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4862,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1205 u20 20),Z5388,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2332,Z6680,Z2332,Z2332⟩,(R u126 Z3304 126)⟩,⟨⟨(R u65 Z418 65),(R Z4976 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1735 u36 36),Z5745,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2556 u117 117),Z6926,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3564⟩,⟨⟨(R u28 Z565 28),(R (R (R Z5104 u20 20) u84 84) u93 93),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1969,(R Z5839 u117 117),Z1969,Z1969⟩,⟨(R Z2744 u61 61),(R Z7276 u99 99),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3825⟩,⟨⟨(R u65 Z856 65),(R Z5225 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2160,Z6216,Z2160,Z2160⟩,⟨(R u121 Z2950 121),(R Z7488 u80 80),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4562⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4749,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z941 u20 20) u27 27),Z5278,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z2219,(R (R Z6324 u80 80) u99 99),Z2219,Z2219⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7715 u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z290,(R Z4894 u117 117),Z290,Z290⟩,⟨Z1313,(R Z5552 u93 93),Z1313,Z1313⟩,⟨Z2402,(R Z6749 u80 80),Z2402,Z2402⟩,Z3373⟩,⟨⟨Z472,Z5022,Z472,Z472⟩,⟨Z1791,(R Z5775 u117 117),Z1791,Z1791⟩,⟨Z2610,Z7028,Z2610,Z2610⟩,Z3649⟩,⟨⟨Z625,(R (R Z5149 u20 20) u84 84),Z625,Z625⟩,⟨(R u71 Z2018 71),Z5964,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2826,Z7338,Z2826,Z2826⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4773,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R Z5329 u93 93),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z2252,Z6436,Z2252,Z2252⟩,⟨Z3071,Z7814,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4919 u20 20) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32),(R (R Z5582 u93 93) u117 117),(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32),(R (R u28 (R (R Z1419 u20 20) u27 27) 28) u32 32)⟩,⟨Z2454,Z6877,Z2454,Z2454⟩,Z3446⟩,⟨⟨Z490,(R Z5047 u117 117),Z490,Z490⟩,⟨(R u100 Z1870 100),Z5797,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2648,Z7149,Z2648,Z2648⟩,Z3713⟩,⟨⟨Z683,(R (R (R Z5168 u20 20) u84 84) u117 117),Z683,Z683⟩,⟨(R u100 Z2067 100),Z6030,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2885,Z7388,Z2885,Z2885⟩,Z4030⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4816 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1124 u94 94),Z5371,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u100 Z2282 100),Z6628,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u126 Z3197 126),Z7834,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4946,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u1 Z1663 1),Z5729,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),Z6896,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3517⟩,⟨⟨(R u28 Z549 28),(R (R Z5071 u20 20) u84 84),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5820,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2694,(R Z7201 u80 80),Z2694,Z2694⟩,Z3775⟩,⟨⟨Z811,(R (R (R Z5188 u20 20) u84 84) u117 117),Z811,Z811⟩,⟨(R u121 Z2119 121),Z6104,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2925,(R (R Z7470 u80 80) u99 99),Z2925,Z2925⟩,(R (R Z4171 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4868,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u96 Z1223 96),Z5398,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2342 u110 110),Z6696,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3318⟩,⟨⟨(R u65 Z427 65),Z5004,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1743,Z5753,Z1743,Z1743⟩,⟨Z2572,(R Z6938 u80 80),Z2572,Z2572⟩,Z3581⟩,⟨⟨Z581,(R (R (R Z5108 u20 20) u84 84) u93 93),Z581,Z581⟩,⟨(R Z1975 u110 110),Z5844,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u62 Z2780 62),Z7283,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3829⟩,⟨⟨(R Z887 u20 20),(R (R Z5231 u93 93) u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2171,Z6232,Z2171,Z2171⟩,⟨(R u121 Z2954 121),Z7622,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4757 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z966 u84 84) u87 87),Z5289,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R Z2236 u99 99),(R Z6344 u80 80),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7727,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z4904 u20 20) u84 84),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1339 u94 94),(R Z5559 u93 93),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u63 Z2409 63),Z6760,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3382⟩,⟨⟨Z478,Z5030,Z478,Z478⟩,⟨(R u100 Z1858 100),Z5780,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2614,Z7032,Z2614,Z2614⟩,Z3670⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z5153 u20 20) u84 84) u117 117),(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨Z2030,Z5980,Z2030,Z2030⟩,⟨(R u63 Z2836 63),(R Z7346 u99 99),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4777,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1082,(R Z5335 u93 93),Z1082,Z1082⟩,⟨Z2261,(R Z6468 u99 99),Z2261,Z2261⟩,⟨(R Z3092 u64 64),(R Z7820 u99 99),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87),Z4929,(R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87),(R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z5713 u117 117),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2472,Z6882,Z2472,Z2472⟩,Z3470⟩,⟨⟨Z500,(R Z5052 u117 117),Z500,Z500⟩,⟨Z1885,Z5802,Z1885,Z1885⟩,⟨Z2661,Z7167,Z2661,Z2661⟩,Z3733⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R (R Z5173 u20 20) u84 84),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z2071,(R Z6044 u80 80),Z2071,Z2071⟩,⟨(R Z2899 u64 64),Z7392,(R Z2899 u64 64),(R Z2899 u64 64)⟩,Z4082⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4823 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1132 7),Z5376,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2287,(R Z6644 u99 99),Z2287,Z2287⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z7842,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4950,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u65 Z1692 65),(R Z5734 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2518 57),Z6900,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3528⟩,⟨⟨(R u28 Z554 28),(R (R Z5079 u20 20) u84 84),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1928,Z5826,Z1928,Z1928⟩,⟨(R u100 Z2704 100),Z7246,(R u100 Z2704 100),(R u100 Z2704 100)⟩,Z3782⟩,⟨⟨(R u65 Z840 65),Z5199,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u121 Z2126 121),Z6124,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2929,(R Z7478 u80 80),Z2929,Z2929⟩,(R (R Z4179 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4873,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1242 57),Z5409,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2347,Z6708,Z2347,Z2347⟩,Z3324⟩,⟨⟨Z436,(R Z5008 u117 117),Z436,Z436⟩,⟨(R u100 Z1751 100),(R Z5757 u117 117),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2584,(R Z6943 u80 80),Z2584,Z2584⟩,Z3591⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R (R (R Z5112 u20 20) u84 84) u93 93),(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R u7 Z1984 7),Z5850,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2787 62),Z7287,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3835⟩,⟨⟨Z907,Z5259,Z907,Z907⟩,⟨Z2186,Z6248,Z2186,Z2186⟩,⟨(R u121 Z2958 121),Z7632,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4687⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4740,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z912 u84 84),Z5266,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z2196,Z6280,Z2196,Z2196⟩,⟨(R u121 Z2963 121),(R Z7672 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z267,Z4884,Z267,Z267⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5542 u93 93),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u62 Z2360 62),Z6726,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3351⟩,⟨⟨Z453,Z5014,Z453,Z453⟩,⟨Z1756,Z5766,Z1756,Z1756⟩,⟨Z2593,Z6976,Z2593,Z2593⟩,Z3620⟩,⟨⟨Z603,(R (R Z5141 u20 20) u84 84),Z603,Z603⟩,⟨(R u7 Z1993 7),Z5860,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2812 126),(R Z7293 u80 80),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4762 u20 20) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1046,(R Z5299 u117 117),Z1046,Z1046⟩,⟨(R Z2241 u99 99),Z6394,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u57 Z3032 57),(R Z7802 u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4912 u20 20) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u95 (R u91 Z1384 91) 95),(R Z5570 u93 93),(R u95 (R u91 Z1384 91) 95),(R u95 (R u91 Z1384 91) 95)⟩,⟨Z2429,(R Z6790 u80 80),Z2429,Z2429⟩,Z3390⟩,⟨⟨Z483,Z5036,Z483,Z483⟩,⟨(R u100 Z1863 100),Z5789,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2630,Z7050,Z2630,Z2630⟩,Z3690⟩,⟨⟨Z654,(R (R Z5160 u20 20) u84 84),Z654,Z654⟩,⟨Z2054,Z6012,Z2054,Z2054⟩,⟨(R (R Z2874 u87 87) u117 117),Z7376,(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4790,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1105,Z5364,Z1105,Z1105⟩,⟨(R u100 Z2273 100),Z6492,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R Z3123 u92 92),(R Z7825 u99 99),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u7 Z338 7),Z4934,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u62 Z1518 62),Z5719,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2485,Z6887,Z2485,Z2485⟩,Z3495⟩,⟨⟨(R Z519 u27 27),(R (R Z5064 u20 20) u84 84),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1899,Z5809,Z1899,Z1899⟩,⟨Z2666,Z7187,Z2666,Z2666⟩,Z3754⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z2083,(R Z6076 u99 99),Z2083,Z2083⟩,⟨Z2908,(R Z7442 u80 80),Z2908,Z2908⟩,(R (R (R Z4134 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4859,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1148 7),Z5382,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2310,Z6664,Z2310,Z2310⟩,⟨(R u126 Z3301 126),Z7849,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4973 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1706 u99 99),Z5741,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u121 Z2542 121),Z6912,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3550⟩,⟨⟨(R u28 Z562 28),(R (R (R Z5084 u20 20) u84 84) u117 117),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1951,(R Z5833 u117 117),Z1951,Z1951⟩,⟨Z2735,(R Z7272 u99 99),Z2735,Z2735⟩,Z3805⟩,⟨⟨(R u65 Z851 65),Z5205,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2154,Z6188,Z2154,Z2154⟩,⟨(R u57 Z2946 57),(R Z7484 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4382 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4745,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z916 u84 84),(R Z5273 u117 117),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z2207,(R Z6300 u80 80),Z2207,Z2207⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7687,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z287,Z4889,Z287,Z287⟩,⟨(R u28 Z1299 28),(R Z5548 u93 93),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u62 Z2367 62),Z6744,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3357⟩,⟨⟨Z467,Z5018,Z467,Z467⟩,⟨(R Z1788 u36 36),Z5771,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2605,(R Z7021 u99 99),Z2605,Z2605⟩,Z3644⟩,⟨⟨Z615,(R (R Z5145 u20 20) u84 84),Z615,Z615⟩,⟨(R u71 Z2007 71),(R Z5869 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z2818 126),(R Z7305 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4766 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5307 u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z2246,(R Z6424 u99 99),Z2246,Z2246⟩,⟨(R u121 Z3058 121),Z7811,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4916 u20 20) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R u91 Z1391 91) u92 92),(R (R Z5577 u93 93) u117 117),(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z6866 u99 99),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3427⟩,⟨⟨Z487,Z5040,Z487,Z487⟩,⟨(R u100 (R Z1867 u99 99) 100),Z5793,(R u100 (R Z1867 u99 99) 100),(R u100 (R Z1867 u99 99) 100)⟩,⟨Z2643,(R Z7080 u80 80),Z2643,Z2643⟩,Z3707⟩,⟨⟨Z663,(R (R Z5165 u20 20) u84 84),Z663,Z663⟩,⟨(R u100 Z2061 100),Z6024,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2878,(R Z7381 u99 99),Z2878,Z2878⟩,(R (R Z3978 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4796,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1115,Z5368,Z1115,Z1115⟩,⟨Z2278,Z6524,Z2278,Z2278⟩,⟨(R u62 Z3193 62),(R Z7829 u99 99),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u7 Z342 7),Z4943,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u96 (R u95 Z1641 95) 96),Z5725,(R u96 (R u95 Z1641 95) 96),(R u96 (R u95 Z1641 95) 96)⟩,⟨(R (R Z2504 u80 80) u110 110),Z6893,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,Z3503⟩,⟨⟨(R Z541 u79 79),(R (R Z5068 u20 20) u84 84),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1919 u69 69),Z5817,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2677,(R Z7198 u80 80),Z2677,Z2677⟩,Z3760⟩,⟨⟨(R Z779 u32 32),(R (R Z5184 u20 20) u84 84),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u121 Z2112 121),Z6088,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2917,(R Z7464 u80 80),Z2917,Z2917⟩,(R (R Z4162 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4863,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1206 u32 32),Z5390,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2334,Z6684,Z2334,Z2334⟩,(R u126 (R u96 Z3305 96) 126)⟩,⟨⟨(R u65 Z421 65),(R Z4977 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u100 Z1739 100),(R Z5747 u117 117),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2560,Z6927,Z2560,Z2560⟩,Z3566⟩,⟨⟨(R u28 Z566 28),(R (R (R Z5105 u20 20) u84 84) u93 93),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1971 u110 110),Z5840,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2772,Z7278,Z2772,Z2772⟩,Z3826⟩,⟨⟨Z859,(R Z5228 u93 93),Z859,Z859⟩,⟨Z2161,Z6220,Z2161,Z2161⟩,⟨(R u121 Z2951 121),Z7561,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4582⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4751 u20 20) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z942 u20 20) u27 27),Z5279,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z2222,(R Z6328 u80 80),Z2222,Z2222⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7717 u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z291,Z4896,Z291,Z291⟩,⟨Z1322,(R Z5553 u93 93),Z1322,Z1322⟩,⟨(R u63 Z2404 63),Z6750,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3375⟩,⟨⟨Z473,(R Z5025 u117 117),Z473,Z473⟩,⟨(R u100 Z1855 100),Z5776,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2611,Z7029,Z2611,Z2611⟩,Z3651⟩,⟨⟨Z632,(R (R Z5150 u20 20) u84 84),Z632,Z632⟩,⟨(R u71 Z2019 71),Z5968,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u63 Z2827 63),Z7339,(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4774,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1076,(R Z5331 u93 93),Z1076,Z1076⟩,⟨Z2254,Z6440,Z2254,Z2254⟩,⟨(R u28 Z3080 28),Z7816,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u71 Z319 71),Z4926,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1455,Z5709,Z1455,Z1455⟩,⟨Z2459,Z6878,Z2459,Z2459⟩,Z3454⟩,⟨⟨Z491,Z5048,Z491,Z491⟩,⟨Z1871,(R Z5798 u117 117),Z1871,Z1871⟩,⟨Z2652,(R Z7155 u99 99),Z2652,Z2652⟩,Z3716⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z5169 u20 20) u84 84),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u100 Z2068 100),Z6032,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2888,Z7389,Z2888,Z2888⟩,Z4038⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4817 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1126 u94 94),Z5373,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u100 Z2283 100),(R Z6632 u99 99),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R u126 Z3200 126),Z7836,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4947,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u1 Z1666 1),Z5730,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2512 57),Z6897,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3519⟩,⟨⟨Z551,(R (R (R Z5074 u20 20) u84 84) u93 93),Z551,Z551⟩,⟨(R (R Z1923 u69 69) u117 117),Z5821,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u100 Z2695 100),Z7236,(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3776⟩,⟨⟨(R u1 Z814 1),(R (R Z5190 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u121 Z2121 121),Z6108,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2926,(R (R Z7472 u80 80) u99 99),Z2926,Z2926⟩,(R (R (R Z4173 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4869,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1224,Z5400,Z1224,Z1224⟩,⟨(R Z2344 u110 110),Z6697,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3319⟩,⟨⟨(R u65 Z428 65),Z5005,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1746,Z5754,Z1746,Z1746⟩,⟨Z2576,(R Z6940 u80 80),Z2576,Z2576⟩,Z3582⟩,⟨⟨Z587,(R (R (R Z5109 u20 20) u84 84) u93 93),Z587,Z587⟩,⟨(R Z1976 u110 110),Z5845,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u62 Z2781 62),Z7284,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3830⟩,⟨⟨Z895,(R Z5232 u93 93),Z895,Z895⟩,⟨Z2177,(R Z6236 u80 80),Z2177,Z2177⟩,⟨(R u121 Z2955 121),Z7627,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4758 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,Z5292,Z1023,Z1023⟩,⟨(R Z2237 u99 99),(R Z6348 u80 80),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u57 Z3020 57),Z7728,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z4905 u20 20) u84 84),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5564 u93 93),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u63 Z2411 63),Z6761,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3384⟩,⟨⟨Z479,Z5031,Z479,Z479⟩,⟨(R u100 Z1859 100),Z5781,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2619,Z7033,Z2619,Z2619⟩,Z3671⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R (R Z5154 u20 20) u84 84),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z2044,Z5984,Z2044,Z2044⟩,⟨(R u63 Z2840 63),Z7348,(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4778,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1098,(R (R Z5336 u93 93) u117 117),Z1098,Z1098⟩,⟨Z2269,Z6472,Z2269,Z2269⟩,⟨Z3118,(R Z7821 u99 99),Z3118,Z3118⟩⟩,⟨⟨Z334,Z4930,Z334,Z334⟩,⟨(R Z1472 u61 61),Z5714,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2475 u64 64),Z6883,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3471⟩,⟨⟨(R Z514 u27 27),Z5054,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1893,(R Z5803 u117 117),Z1893,Z1893⟩,⟨(R Z2662 u99 99),Z7169,(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3735⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z2072,Z6048,Z2072,Z2072⟩,⟨(R Z2900 u64 64),Z7393,(R Z2900 u64 64),(R Z2900 u64 64)⟩,Z4086⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4824 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1135 7),Z5377,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2288 100),(R Z6648 u99 99),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7843,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4968 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u65 Z1694 65),Z5735,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2521 57),(R Z6902 u80 80),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3531⟩,⟨⟨(R u28 Z556 28),(R (R Z5080 u20 20) u84 84),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1931,(R Z5828 u117 117),Z1931,Z1931⟩,⟨(R u100 Z2706 100),(R Z7265 u99 99),(R u100 Z2706 100),(R u100 Z2706 100)⟩,Z3783⟩,⟨⟨(R u65 Z843 65),Z5201,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u121 Z2128 121),Z6160,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2930,(R Z7480 u80 80),Z2930,Z2930⟩,(R (R Z4181 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4874,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1254 57),(R Z5533 u93 93),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u62 Z2351 62),Z6712,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3326⟩,⟨⟨Z440,Z5009,Z440,Z440⟩,⟨(R u100 Z1752 100),Z5758,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2585,(R Z6944 u80 80),Z2585,Z2585⟩,Z3594⟩,⟨⟨(R Z596 u92 92),(R (R (R Z5113 u20 20) u84 84) u93 93),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u7 Z1986 7),Z5854,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2789 62),Z7288,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3840⟩,⟨⟨Z908,Z5261,Z908,Z908⟩,⟨(R Z2187 u110 110),Z6252,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u121 Z2959 121),(R Z7636 u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4733 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4742,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z913 u84 84),Z5268,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2198,Z6284,Z2198,Z2198⟩,⟨(R u121 Z2964 121),Z7678,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z268,(R Z4885 u117 117),Z268,Z268⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5544 u93 93),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u62 Z2362 62),Z6731,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3352⟩,⟨⟨Z456,Z5015,Z456,Z456⟩,⟨Z1758,Z5768,Z1758,Z1758⟩,⟨Z2596,(R Z6985 u99 99),Z2596,Z2596⟩,Z3632⟩,⟨⟨Z606,(R (R Z5142 u20 20) u84 84),Z606,Z606⟩,⟨(R u7 Z1995 7),(R Z5863 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2813 126),(R Z7296 u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4763 u20 20) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1047,Z5300,Z1047,Z1047⟩,⟨Z2242,Z6400,Z2242,Z2242⟩,⟨(R u121 Z3046 121),Z7804,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4913 u20 20) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u95 (R u91 Z1385 91) 95),(R (R Z5573 u93 93) u117 117),(R u95 (R u91 Z1385 91) 95),(R u95 (R u91 Z1385 91) 95)⟩,⟨Z2432,(R Z6791 u80 80),Z2432,Z2432⟩,Z3422⟩,⟨⟨Z484,Z5037,Z484,Z484⟩,⟨(R u100 Z1864 100),Z5790,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2632,Z7054,Z2632,Z2632⟩,Z3691⟩,⟨⟨Z657,(R (R (R Z5161 u20 20) u84 84) u117 117),Z657,Z657⟩,⟨(R Z2055 u36 36),Z6014,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),(R Z7377 u99 99),(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4792,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1108,Z5365,Z1108,Z1108⟩,⟨Z2275,(R Z6508 u99 99),Z2275,Z2275⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7826 u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4935,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u62 Z1519 62),(R Z5721 u117 117),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2501 u110 110),Z6888,(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3498⟩,⟨⟨(R u91 Z522 91),(R (R Z5065 u20 20) u84 84),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1902,(R Z5811 u117 117),Z1902,Z1902⟩,⟨Z2667,(R Z7188 u80 80),Z2667,Z2667⟩,Z3756⟩,⟨⟨(R u7 Z723 7),(R (R Z5180 u20 20) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u57 Z2086 57),Z6080,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2910,(R Z7443 u80 80),Z2910,Z2910⟩,(R (R Z4146 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4860,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1182,Z5383,Z1182,Z1182⟩,⟨(R Z2316 u61 61),Z6672,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u126 Z3302 126),Z7850,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4974 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1712,(R Z5743 u117 117),Z1712,Z1712⟩,⟨(R u121 Z2547 121),Z6918,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3551⟩,⟨⟨(R u28 Z563 28),(R (R Z5085 u20 20) u84 84),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1954,Z5835,Z1954,Z1954⟩,⟨(R Z2740 u61 61),(R Z7273 u99 99),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3806⟩,⟨⟨(R u65 Z853 65),Z5206,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2157,(R Z6208 u99 99),Z2157,Z2157⟩,⟨(R u57 Z2947 57),(R Z7485 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4386 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4746,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z938 u20 20) u27 27),Z5274,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z2210,(R Z6304 u80 80),Z2210,Z2210⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7713 u99 99),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z288,Z4891,Z288,Z288⟩,⟨(R u28 Z1300 28),(R Z5549 u93 93),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u62 Z2368 62),Z6745,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3359⟩,⟨⟨Z469,Z5019,Z469,Z469⟩,⟨(R Z1789 u36 36),Z5772,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2607,Z7025,Z2607,Z2607⟩,Z3645⟩,⟨⟨Z618,(R (R Z5146 u20 20) u84 84),Z618,Z618⟩,⟨(R u71 Z2012 71),Z5956,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2821 u117 117),(R Z7306 u80 80),(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z3868⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4768,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R Z5308 u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z2248,Z6428,Z2248,Z2248⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7812,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u28 Z1410 28),(R Z5578 u93 93),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6869,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3428⟩,⟨⟨Z488,(R Z5043 u117 117),Z488,Z488⟩,⟨(R u100 (R Z1868 u99 99) 100),Z5794,(R u100 (R Z1868 u99 99) 100),(R u100 (R Z1868 u99 99) 100)⟩,⟨Z2644,(R Z7081 u80 80),Z2644,Z2644⟩,Z3708⟩,⟨⟨Z664,(R (R Z5166 u20 20) u84 84),Z664,Z664⟩,⟨(R u100 Z2062 100),Z6028,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2879,(R Z7382 u99 99),Z2879,Z2879⟩,(R Z3994 u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4797,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1118,(R Z5369 u117 117),Z1118,Z1118⟩,⟨(R u100 Z2279 100),Z6532,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7831 u99 99),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z4944,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),Z5727,(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96)⟩,⟨(R (R Z2506 u80 80) u110 110),(R Z6894 u99 99),(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,Z3505⟩,⟨⟨Z546,(R (R (R Z5069 u20 20) u84 84) u117 117),Z546,Z546⟩,⟨(R (R Z1920 u69 69) u117 117),Z5818,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z7199 u80 80),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z3762⟩,⟨⟨Z780,(R (R Z5185 u20 20) u84 84),Z780,Z780⟩,⟨(R u121 Z2115 121),Z6092,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2922,(R Z7467 u80 80),Z2922,Z2922⟩,(R (R Z4166 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4865,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5395,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2336,Z6688,Z2336,Z2336⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨(R u65 Z422 65),Z5002,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u100 Z1740 100),(R Z5748 u117 117),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2561,Z6931,Z2561,Z2561⟩,Z3568⟩,⟨⟨Z574,(R (R (R Z5106 u20 20) u84 84) u93 93),Z574,Z574⟩,⟨(R Z1972 u110 110),Z5841,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u62 Z2774 62),Z7279,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3827⟩,⟨⟨Z864,(R Z5229 u93 93),Z864,Z864⟩,⟨Z2162,Z6224,Z2162,Z2162⟩,⟨(R u121 Z2952 121),(R Z7612 u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4590⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4752 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z943 u27 27),Z5283,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z2225,(R Z6332 u80 80),Z2225,Z2225⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7723,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z292,(R Z4899 u117 117),Z292,Z292⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5555 u93 93) u117 117),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u63 Z2407 63),(R Z6757 u99 99),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3376⟩,⟨⟨Z476,Z5027,Z476,Z476⟩,⟨(R u100 Z1856 100),Z5777,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2612,Z7030,Z2612,Z2612⟩,Z3663⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R (R Z5151 u20 20) u84 84),(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨(R u71 Z2023 71),(R Z5972 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 Z2830 63),Z7340,(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4775,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1077,(R Z5333 u93 93),Z1077,Z1077⟩,⟨Z2255,Z6448,Z2255,Z2255⟩,⟨(R u28 Z3081 28),Z7817,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u71 Z322 71),Z4927,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1464,Z5710,Z1464,Z1464⟩,⟨Z2461,Z6879,Z2461,Z2461⟩,Z3456⟩,⟨⟨Z492,Z5049,Z492,Z492⟩,⟨Z1876,Z5799,Z1876,Z1876⟩,⟨Z2657,Z7161,Z2657,Z2657⟩,Z3719⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R (R Z5170 u20 20) u84 84),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨(R u100 Z2069 100),Z6036,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2890,Z7390,Z2890,Z2890⟩,Z4042⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4818 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1127 u94 94),Z5374,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u100 Z2285 100),(R Z6636 u99 99),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u126 Z3201 126),Z7838,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4948 u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u1 Z1672 1),Z5732,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2515 57),Z6898,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3521⟩,⟨⟨(R u28 Z552 28),(R (R Z5077 u20 20) u84 84),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1924,Z5823,Z1924,Z1924⟩,⟨(R u100 Z2698 100),Z7243,(R u100 Z2698 100),(R u100 Z2698 100)⟩,Z3778⟩,⟨⟨(R u1 Z817 1),Z5197,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u121 Z2123 121),(R Z6112 u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2927,(R Z7474 u80 80),Z2927,Z2927⟩,(R (R (R Z4174 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4870,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u96 Z1228 96),Z5401,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2345 u110 110),Z6700,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3320⟩,⟨⟨(R u65 Z430 65),Z5006,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u100 Z1749 100),Z5755,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2581,(R Z6941 u80 80),Z2581,Z2581⟩,Z3585⟩,⟨⟨(R (R Z593 u80 80) u92 92),(R (R (R Z5110 u20 20) u84 84) u93 93),(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨Z1977,(R Z5847 u117 117),Z1977,Z1977⟩,⟨(R u62 Z2783 62),Z7285,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3831⟩,⟨⟨Z897,(R Z5233 u93 93),Z897,Z897⟩,⟨(R Z2183 u110 110),Z6240,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u121 Z2956 121),Z7628,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4759 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1027,(R Z5294 u117 117),Z1027,Z1027⟩,⟨Z2238,(R Z6376 u99 99),Z2238,Z2238⟩,⟨(R u57 Z3021 57),Z7729,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R Z4907 u20 20) u84 84) u93 93),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u95 (R u91 Z1378 91) 95),(R Z5566 u93 93),(R u95 (R u91 Z1378 91) 95),(R u95 (R u91 Z1378 91) 95)⟩,⟨(R u63 Z2413 63),Z6762,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3385⟩,⟨⟨Z480,(R Z5032 u117 117),Z480,Z480⟩,⟨(R u100 Z1860 100),(R Z5783 u117 117),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2620,Z7035,Z2620,Z2620⟩,Z3675⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),(R (R Z5155 u20 20) u84 84),(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨Z2046,Z5988,Z2046,Z2046⟩,⟨Z2848,Z7349,Z2848,Z2848⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4780 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1101,(R Z5337 u93 93),Z1101,Z1101⟩,⟨(R u100 Z2270 100),Z6476,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R Z3119 u92 92),(R Z7822 u99 99),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u7 Z335 7),Z4931,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u62 Z1507 62),Z5715,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2477 u64 64),Z6884,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3472⟩,⟨⟨Z515,(R (R Z5057 u20 20) u84 84),Z515,Z515⟩,⟨Z1894,Z5804,Z1894,Z1894⟩,⟨(R Z2663 u99 99),Z7171,(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3737⟩,⟨⟨(R u7 Z710 7),(R (R Z5175 u20 20) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z2073 100),Z6052,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R Z2902 u64 64),Z7394,(R Z2902 u64 64),(R Z2902 u64 64)⟩,Z4114⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4853,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5378 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2291,(R Z6652 u99 99),Z2291,Z2291⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z7844,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4969 u93 93),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u65 Z1695 65),Z5736,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2522 57),Z6909,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3534⟩,⟨⟨Z557,(R (R Z5081 u20 20) u84 84),Z557,Z557⟩,⟨Z1936,Z5829,Z1936,Z1936⟩,⟨(R u100 Z2709 100),Z7266,(R u100 Z2709 100),(R u100 Z2709 100)⟩,Z3793⟩,⟨⟨(R u65 Z845 65),Z5202,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2131,Z6168,Z2131,Z2131⟩,⟨(R u57 Z2939 57),(R Z7481 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4182 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4876,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5537 u93 93),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u62 Z2354 62),Z6713,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3328⟩,⟨⟨Z446,Z5010,Z446,Z446⟩,⟨(R u100 Z1753 100),Z5759,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2586,(R Z6945 u80 80),Z2586,Z2586⟩,Z3596⟩,⟨⟨(R (R Z597 u80 80) u92 92),(R (R Z5138 u20 20) u84 84),(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨(R u7 Z1987 7),Z5855,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2790 62),Z7290,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3854⟩,⟨⟨Z909,Z5262,Z909,Z909⟩,⟨(R Z2188 u110 110),(R Z6268 u99 99),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u121 Z2960 121),(R Z7660 u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4734⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4743,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z914 u84 84),Z5270,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z2200,Z6292,Z2200,Z2200⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7683,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z269,Z4886,Z269,Z269⟩,⟨Z1288,(R Z5545 u93 93),Z1288,Z1288⟩,⟨(R u62 Z2364 62),(R Z6733 u80 80),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3353⟩,⟨⟨Z459,Z5016,Z459,Z459⟩,⟨Z1763,Z5769,Z1763,Z1763⟩,⟨Z2599,(R Z7017 u99 99),Z2599,Z2599⟩,Z3633⟩,⟨⟨Z609,(R (R Z5143 u20 20) u84 84),Z609,Z609⟩,⟨(R u7 Z1996 7),(R Z5864 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2815 126),(R (R Z7300 u80 80) u99 99),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4764 u20 20) u84 84) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1049,Z5301,Z1049,Z1049⟩,⟨Z2243,Z6404,Z2243,Z2243⟩,⟨(R u121 Z3047 121),Z7808,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4914 u20 20) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u95 (R u91 Z1386 91) 95),(R Z5574 u93 93),(R u95 (R u91 Z1386 91) 95),(R u95 (R u91 Z1386 91) 95)⟩,⟨Z2438,Z6857,Z2438,Z2438⟩,Z3424⟩,⟨⟨Z485,(R Z5038 u117 117),Z485,Z485⟩,⟨(R u100 (R Z1865 u99 99) 100),Z5791,(R u100 (R Z1865 u99 99) 100),(R u100 (R Z1865 u99 99) 100)⟩,⟨Z2633,(R Z7068 u80 80),Z2633,Z2633⟩,Z3692⟩,⟨⟨Z658,(R (R Z5162 u20 20) u84 84),Z658,Z658⟩,⟨(R u100 Z2057 100),Z6016,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R (R Z2876 u87 87) u127 127),(R Z7378 u99 99),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4793,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1109,Z5366,Z1109,Z1109⟩,⟨(R u100 Z2276 100),Z6512,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u62 Z3191 62),(R Z7827 u99 99),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4941,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u62 Z1520 62),Z5722,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2502 u80 80) u110 110),Z6889,(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,Z3500⟩,⟨⟨(R u91 Z529 91),(R (R Z5066 u20 20) u84 84),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1908,(R Z5812 u117 117),Z1908,Z1908⟩,⟨Z2668,(R (R Z7195 u80 80) u99 99),Z2668,Z2668⟩,Z3758⟩,⟨⟨Z771,(R (R Z5181 u20 20) u84 84),Z771,Z771⟩,⟨(R u57 Z2089 57),Z6084,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2911,(R Z7462 u80 80),Z2911,Z2911⟩,(R (R Z4150 u20 20) u84 84)⟩⟩,⟨⟨⟨Z141,Z4861,Z141,Z141⟩,⟨(R (R Z1203 u20 20) u32 32),Z5384,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R Z2318 u61 61),Z6676,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u126 (R u96 Z3303 96) 126),Z7851,(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4975 u93 93) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1729,Z5744,Z1729,Z1729⟩,⟨(R u121 Z2548 121),(R Z6925 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3563⟩,⟨⟨Z564,(R (R Z5086 u20 20) u84 84),Z564,Z564⟩,⟨Z1963,Z5838,Z1963,Z1963⟩,⟨(R Z2741 u61 61),(R Z7274 u99 99),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3823⟩,⟨⟨(R u65 Z854 65),(R Z5224 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2159,Z6212,Z2159,Z2159⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7487 u80 80),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,Z4554⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4748,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z940 u20 20),Z5275,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2212,(R Z6308 u80 80),Z2212,Z2212⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7714 u99 99),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z289,Z4892,Z289,Z289⟩,⟨(R u28 Z1302 28),(R Z5551 u93 93),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2401,Z6747,Z2401,Z2401⟩,Z3372⟩,⟨⟨Z470,Z5021,Z470,Z470⟩,⟨(R Z1790 u36 36),Z5774,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2608,Z7027,Z2608,Z2608⟩,Z3647⟩,⟨⟨Z621,(R (R Z5148 u20 20) u84 84),Z621,Z621⟩,⟨(R u71 Z2013 71),Z5960,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2825,(R Z7336 u99 99),Z2825,Z2825⟩,Z3873⟩⟩,⟨⟨⟨Z35,(R Z4770 u93 93),Z35,Z35⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z5310,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2249,Z6432,Z2249,Z2249⟩,⟨(R u121 (R u91 Z3060 91) 121),Z7813,(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4918 u20 20) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R u28 (R (R Z1415 u20 20) u27 27) 28) u32 32),(R (R Z5581 u93 93) u117 117),(R (R u28 (R (R Z1415 u20 20) u27 27) 28) u32 32),(R (R u28 (R (R Z1415 u20 20) u27 27) 28) u32 32)⟩,⟨(R (R Z2453 u79 79) u127 127),Z6875,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3430⟩,⟨⟨Z489,Z5045,Z489,Z489⟩,⟨(R u100 (R Z1869 u99 99) 100),Z5796,(R u100 (R Z1869 u99 99) 100),(R u100 (R Z1869 u99 99) 100)⟩,⟨Z2646,Z7146,Z2646,Z2646⟩,Z3710⟩,⟨⟨Z675,(R (R Z5167 u20 20) u84 84),Z675,Z675⟩,⟨Z2064,Z6029,Z2064,Z2064⟩,⟨Z2884,Z7383,Z2884,Z2884⟩,Z4014⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4815 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1123 u94 94),Z5370,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2281,Z6620,Z2281,Z2281⟩,⟨(R u126 Z3195 126),Z7833,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4945,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1659,(R Z5728 u117 117),Z1659,Z1659⟩,⟨Z2507,Z6895,Z2507,Z2507⟩,Z3506⟩,⟨⟨Z548,(R (R Z5070 u20 20) u84 84),Z548,Z548⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z5819 u117 117),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨Z2693,(R Z7200 u80 80),Z2693,Z2693⟩,Z3763⟩,⟨⟨(R Z783 u32 32),(R (R (R Z5187 u20 20) u84 84) u117 117),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u121 Z2117 121),Z6100,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2923,(R (R Z7469 u80 80) u99 99),Z2923,Z2923⟩,(R (R Z4170 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4866,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u96 Z1222 96),Z5397,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2339,Z6692,Z2339,Z2339⟩,Z3317⟩,⟨⟨(R u65 Z424 65),Z5003,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u100 Z1741 100),Z5750,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2563,(R Z6932 u80 80),Z2563,Z2563⟩,Z3570⟩,⟨⟨Z576,(R (R (R Z5107 u20 20) u84 84) u93 93),Z576,Z576⟩,⟨(R Z1974 u110 110),(R Z5843 u117 117),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u62 Z2777 62),Z7281,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3828⟩,⟨⟨Z882,(R Z5230 u93 93),Z882,Z882⟩,⟨Z2164,Z6228,Z2164,Z2164⟩,⟨(R u121 Z2953 121),Z7621,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4754 u20 20) u84 84) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z958 91),(R Z5288 u117 117),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2228,(R Z6340 u80 80),Z2228,Z2228⟩,⟨Z3018,Z7726,Z3018,Z3018⟩⟩,⟨⟨Z293,Z4901,Z293,Z293⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5557 u93 93),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2408,Z6759,Z2408,Z2408⟩,Z3380⟩,⟨⟨Z477,Z5029,Z477,Z477⟩,⟨(R u100 Z1857 100),(R Z5779 u117 117),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2613,Z7031,Z2613,Z2613⟩,Z3665⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z5152 u20 20) u84 84),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R Z2024 u99 99),Z5976,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u63 Z2834 63),Z7342,(R u63 Z2834 63),(R u63 Z2834 63)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4776,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1078,(R Z5334 u93 93),Z1078,Z1078⟩,⟨Z2258,Z6452,Z2258,Z2258⟩,⟨(R u28 Z3091 28),(R Z7818 u99 99),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u71 Z329 71),Z4928,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1469 u31 31) u61 61),Z5711,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2463,Z6880,Z2463,Z2463⟩,Z3469⟩,⟨⟨Z493,(R Z5051 u117 117),Z493,Z493⟩,⟨Z1879,Z5800,Z1879,Z1879⟩,⟨(R Z2660 u99 99),Z7164,(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3722⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R (R Z5172 u20 20) u84 84),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z2070,Z6040,Z2070,Z2070⟩,⟨Z2897,Z7391,Z2897,Z2897⟩,(R (R Z4050 u20 20) u84 84)⟩⟩,⟨⟨⟨Z87,(R Z4819 u93 93),Z87,Z87⟩,⟨(R Z1128 u94 94),Z5375,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u100 Z2286 100),(R Z6640 u99 99),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u126 Z3204 126),Z7839,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4949,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u1 Z1675 1),Z5733,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2516 57),Z6899,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3524⟩,⟨⟨Z553,(R (R Z5078 u20 20) u84 84),Z553,Z553⟩,⟨Z1925,(R Z5824 u117 117),Z1925,Z1925⟩,⟨(R u100 Z2700 100),Z7245,(R u100 Z2700 100),(R u100 Z2700 100)⟩,Z3780⟩,⟨⟨(R u1 Z823 1),Z5198,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u121 Z2125 121),Z6120,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2928,(R Z7477 u80 80),Z2928,Z2928⟩,(R (R Z4178 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4871,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R Z1231 u84 84) u87 87),Z5406,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R Z2346 u110 110),Z6705,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3322⟩,⟨⟨(R u65 Z431 65),Z5007,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u100 Z1750 100),Z5756,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2582,(R Z6942 u80 80),Z2582,Z2582⟩,Z3589⟩,⟨⟨(R Z594 u80 80),(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R u7 Z1981 7),(R Z5848 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2786 62),Z7286,(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3833⟩,⟨⟨Z899,Z5258,Z899,Z899⟩,⟨(R Z2185 u110 110),Z6244,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u121 Z2957 121),Z7631,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4685⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4760 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1032,Z5295,Z1032,Z1032⟩,⟨(R Z2239 u99 99),Z6380,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7731,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R Z297 u69 69),(R (R Z4910 u20 20) u84 84),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u95 (R u91 Z1379 91) 95),(R Z5567 u93 93),(R u95 (R u91 Z1379 91) 95),(R u95 (R u91 Z1379 91) 95)⟩,⟨Z2423,(R Z6779 u80 80),Z2423,Z2423⟩,Z3386⟩,⟨⟨Z481,Z5033,Z481,Z481⟩,⟨(R u100 Z1861 100),(R Z5784 u117 117),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨Z2623,(R Z7038 u80 80),Z2623,Z2623⟩,Z3677⟩,⟨⟨Z652,(R (R Z5158 u20 20) u84 84),Z652,Z652⟩,⟨(R Z2052 u36 36),(R Z6004 u99 99),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2857,(R Z7370 u99 99),Z2857,Z2857⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4782,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1102,(R Z5338 u93 93),Z1102,Z1102⟩,⟨Z2271,Z6484,Z2271,Z2271⟩,⟨(R Z3120 u92 92),(R Z7823 u99 99),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u7 Z336 7),Z4932,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u62 Z1509 62),Z5717,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2478 u64 64),Z6885,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3473⟩,⟨⟨(R Z517 u27 27),(R (R (R Z5059 u20 20) u84 84) u93 93),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1897,Z5805,Z1897,Z1897⟩,⟨(R Z2664 u99 99),Z7183,(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z3738⟩,⟨⟨(R u7 Z714 7),(R (R Z5176 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z2074 100),Z6056,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R Z2904 u64 64),Z7396,(R Z2904 u64 64),(R Z2904 u64 64)⟩,(R (R Z4122 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4855 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1141 7),Z5379,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2295,Z6656,Z2295,Z2295⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z7845,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z387,(R Z4971 u93 93),Z387,Z387⟩,⟨(R u65 Z1703 65),(R Z5739 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2535 121),(R Z6910 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3545⟩,⟨⟨(R u28 Z558 28),(R (R Z5082 u20 20) u84 84),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1937,Z5830,Z1937,Z1937⟩,⟨(R Z2714 u84 84),Z7267,(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3801⟩,⟨⟨(R u65 Z847 65),Z5203,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2136,Z6172,Z2136,Z2136⟩,⟨(R u57 Z2940 57),(R Z7482 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4183 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4881,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1270 121),(R (R Z5538 u93 93) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u62 Z2356 62),Z6723,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3335⟩,⟨⟨Z450,Z5012,Z450,Z450⟩,⟨(R u100 Z1754 100),Z5761,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2589,Z6957,Z2589,Z2589⟩,Z3603⟩,⟨⟨(R (R Z598 u80 80) u92 92),(R (R Z5139 u20 20) u84 84),(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨(R u7 Z1990 7),(R Z5857 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2792 62),Z7291,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3858⟩,⟨⟨Z910,(R Z5264 u117 117),Z910,Z910⟩,⟨Z2189,Z6272,Z2189,Z2189⟩,⟨(R u121 Z2961 121),(R Z7668 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4735⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32371 ok32371)
