import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1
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
private def s31076 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260743) (lf 90117) (lf 90117)) (node (lf 10625756950164884619280) (lf 819749695013699628) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 48933166964745) (lf 7453277316283856453644) (lf 48933166964745) (lf 48933166964745)) (node (lf 1859683) (lf 1044936280029069354) (lf 1859683) (lf 1859683))) (node (node (lf 9195012228) (lf 3416479) (lf 9195012228) (lf 9195012228)) (node (lf 11068532865974057410572) (lf 125351842578504) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 7449731147) (lf 936849887495585812) (lf 7449731147) (lf 7449731147)) (node (lf 66527500738633) (lf 7674755366246876266558) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11879456905) (lf 1008900883859898412) (lf 11879456905) (lf 11879456905)) (node (lf 11437512784544503578646) (lf 7674521149379438624776) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 119311307415701) (lf 7969885235038023893014) (lf 119311307415701) (lf 119311307415701)) (lf 135255098540210)) (node (node (lf 85231410240267290920763402) (lf 1117012563684425818) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416589985) (lf 7969885227341442498568) (lf 12416589985) (lf 12416589985)) (node (lf 6510321755) (lf 909828290536620064) (lf 6510321755) (lf 6510321755)) (lf 3244301))) (node (node (node (lf 1597573) (lf 3244369) (lf 1597573) (lf 1597573)) (node (lf 11476983971) (lf 981884780365283382) (lf 11476983971) (lf 11476983971)) (node (lf 50032947060803) (lf 7969885229540465754124) (lf 50032947060803) (lf 50032947060803)) (node (lf 13134604257418583777378) (lf 7969876242132420296752) (lf 13134604257418583777378) (lf 13134604257418583777378))) (node (node (lf 112710479126669) (lf 9060614155) (lf 112710479126669) (lf 112710479126669)) (node (lf 3154468903) (lf 1026943867859796064) (lf 3154468903) (lf 3154468903)) (node (lf 53331750412365) (lf 8560262109091584475156) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906660555) (lf 8560289157077627813956) (lf 15906660555) (lf 15906660555))) (node (node (lf 10403111059) (lf 1035927979182309430) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925158) (lf 7305631303900850290696) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967005383) (lf 7010483408616565243930) (lf 14967005383) (lf 14967005383)) (lf 2023607)) (node (node (lf 18143888236557) (lf 136348770959472) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624713411) (lf 5534689831825006821388) (lf 13624713411) (lf 13624713411)) (node (lf 15101304989) (lf 8191264183819008819232) (lf 15101304989) (lf 15101304989)) (lf 3211543))) (node (node (node (lf 1409392645) (lf 3490145) (lf 1409392645) (lf 1409392645)) (node (lf 30239724199971) (lf 1008908577555415098) (lf 30239724199971) (lf 30239724199971)) (node (lf 44535388872717) (lf 5903651739295679725588) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407277777123) (lf 891817192172601406) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 81605370723245044590002182) (lf 123154631229464) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 6124949611188743929864) (lf 1450033) (lf 1450033)) (node (lf 123709085556881) (lf 8191075027137100775446) (lf 123709085556881) (lf 123709085556881)) (node (lf 7315497005) (lf 8560262138778398425162) (lf 7315497005) (lf 7315497005))) (node (node (lf 14295408787) (lf 116557561364552) (lf 14295408787) (lf 14295408787)) (node (lf 11584834533905444192282) (lf 7453250292487068925960) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 48933972287513) (lf 7453277323980437848090) (lf 48933972287513) (lf 48933972287513)) (lf 2105581)) (node (node (lf 990879889489084564) (lf 100063074762776) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 117111747289283) (lf 5682272791614206427148) (lf 117111747289283) (lf 117111747289283)) (node (lf 1008928926708908190) (lf 891813892429758502) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3277089))) (node (node (node (lf 319495) (lf 3359091) (lf 319495) (lf 319495)) (node (lf 32438747504683) (lf 981901273039798344) (lf 32438747504683) (lf 32438747504683)) (node (lf 130306155323533) (lf 7969714097152671875092) (lf 130306155323533) (lf 130306155323533)) (node (lf 8781695141208057757862) (lf 1044943977549987910) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1187857) (lf 1026906486276390940) (lf 1187857) (lf 1187857)) (node (lf 12282388643) (lf 7231790284410349322248) (lf 12282388643) (lf 12282388643)) (node (lf 1728707) (lf 891813891356016662) (lf 1728707) (lf 1728707)) (lf 62129856716849)) (node (node (lf 12282224791) (lf 1008918476045942860) (lf 12282224791) (lf 12282224791)) (node (lf 4228341791) (lf 1044936277747367944) (lf 4228341791) (lf 4228341791)) (node (lf 50033349713947) (lf 8560199061995336056858) (lf 50033349713947) (lf 50033349713947)) (lf 3252619)) (node (node (lf 10805829783) (lf 123152819290136) (lf 10805829783) (lf 10805829783)) (node (lf 12027628456416746422278) (lf 6125039685380314759180) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 141302345490641) (lf 7969885243834116915238) (lf 141302345490641) (lf 141302345490641)) (lf 3359035)))) (node (node (node (node (lf 548871) (lf 3457353) (lf 548871) (lf 548871)) (node (lf 10805813393) (lf 981879282807144492) (lf 10805813393) (lf 10805813393)) (node (lf 44535120437257) (lf 891813890684928012) (lf 44535120437257) (lf 44535120437257)) (node (lf 15504023779) (lf 8560262121186212380714) (lf 15504023779) (lf 15504023779))) (node (node (lf 352267) (lf 3539325) (lf 352267) (lf 352267)) (node (lf 11611234445) (lf 136347495825480) (lf 11611234445) (lf 11611234445)) (node (lf 14027448523) (lf 7674728321559367811092) (lf 14027448523) (lf 14027448523)) (node (lf 8121098345) (lf 8781560010671462629438) (lf 8121098345) (lf 8121098345))) (node (node (lf 14027202705) (lf 100060390408199) (lf 14027202705) (lf 14027202705)) (node (lf 101717107957911) (lf 8781325793804024987656) (lf 101717107957911) (lf 101717107957911)) (node (lf 972894631594852500) (lf 7969903249436533407766) (lf 972894631594852500) (lf 972894631594852500)) (lf 2023543)) (node (node (lf 102815008792731) (lf 123154362925152) (lf 102815008792731) (lf 102815008792731)) (node (lf 104465954111648) (lf 7674755336560062316552) (lf 104465954111648) (lf 104465954111648)) (node (lf 6510321749) (lf 7305766425083811184672) (lf 6510321749) (lf 6510321749)) (lf 3162383))) (node (node (node (lf 1597575) (lf 3490133) (lf 1597575) (lf 1597575)) (node (lf 15235113123) (lf 100063074910262) (lf 15235113123) (lf 15235113123)) (node (lf 120410416455883) (lf 5682272796012252938260) (lf 120410416455883) (lf 120410416455883)) (node (lf 15369789637) (lf 7674737344151785357360) (lf 15369789637) (lf 15369789637))) (node (node (lf 112711552966797) (lf 100064618266648) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449468967) (lf 1117019159479058534) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192783) (lf 7010456384819777716246) (lf 62128917192783) (lf 62128917192783)) (node (lf 15235375275) (lf 8560199086184591867974) (lf 15235375275) (lf 15235375275))) (node (node (lf 14161240211) (lf 102263910105146) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 8191075019440519381000) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16577716375) (lf 7969714100451206758426) (lf 16577716375) (lf 16577716375)) (lf 1693419988264583256)) (node (node (lf 51129505521685) (lf 918820090991050776) (lf 51129505521685) (lf 51129505521685)) (node (lf 14161600707) (lf 6272559594774731063308) (lf 14161600707) (lf 14161600707)) (node (lf 8265136760400524181660) (lf 8560262115688654241824) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3326231))) (node (node (node (lf 10000343173) (lf 3424613) (lf 10000343173) (lf 10000343173)) (node (lf 819750800901554310) (lf 1116994970222919738) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 100344827939109294114897932) (lf 7231817312605183361044) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131407277777095) (lf 1044939579503476798) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1433745) (lf 136348502523928) (lf 1433745) (lf 1433745)) (node (lf 7583703057) (lf 7305541231908302716936) (lf 7583703057) (lf 7583703057)) (node (lf 1008921229322190992) (lf 7305658333195195957270) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 15906676941) (lf 8560289163674697580624) (lf 15906676941) (lf 15906676941))) (node (node (lf 14295408773) (lf 123154362794056) (lf 14295408773) (lf 14295408773)) (node (lf 104466155454634) (lf 7305703361494888349704) (lf 104466155454634) (lf 104466155454634)) (node (lf 66526963769369) (lf 936849887898239002) (lf 66526963769369) (lf 66526963769369)) (lf 7449862207)) (node (node (lf 1302559) (lf 116553870278680) (lf 1302559) (lf 1302559)) (node (lf 117111747289221) (lf 7305586270103599759372) (lf 117111747289221) (lf 117111747289221)) (node (lf 53332689952801) (lf 1044936279760633894) (lf 53332689952801) (lf 53332689952801)) (lf 3457321))) (node (node (node (lf 1368199) (lf 3252619) (lf 1368199) (lf 1368199)) (node (lf 10994520702001000833034) (lf 116555749425224) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 8117504253868195217548) (lf 7305658332095684329492) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1908841) (lf 1044946176573243466) (lf 1908841) (lf 1908841))) (node (node (lf 5435957261) (lf 1116978478555529244) (lf 5435957261) (lf 5435957261)) (node (lf 1515699) (lf 7969660047360073564168) (lf 1515699) (lf 1515699)) (node (lf 1744981) (lf 1044936278686892054) (lf 1744981) (lf 1744981)) (lf 13577312604388730732592)) (node (node (lf 48929945346069) (lf 1117004867103031372) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819325103) (lf 7674701293364533772296) (lf 12819325103) (lf 12819325103)) (node (lf 122610379350219) (lf 828753601639006240) (lf 122610379350219) (lf 122610379350219)) (lf 3350935)) (node (node (lf 12819095707) (lf 819740898920677404) (lf 12819095707) (lf 12819095707)) (node (lf 13893165251) (lf 7305631306099873546252) (lf 13893165251) (lf 13893165251)) (node (lf 123709890961569) (lf 8191264187117543702566) (lf 123709890961569) (lf 123709890961569)) (lf 3162431)))) (node (node (node (node (lf 286739) (lf 3244363) (lf 286739) (lf 286739)) (node (lf 1335331) (lf 94565516771372) (lf 1335331) (lf 1335331)) (node (lf 57730333810761) (lf 7231979437793722482700) (lf 57730333810761) (lf 57730333810761)) (node (lf 1892579) (lf 936849889374634032) (lf 1892579) (lf 1892579))) (node (node (lf 1400971) (lf 3441023) (lf 1400971) (lf 1400971)) (node (lf 130304007577741) (lf 8412724216084984234060) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893198023) (lf 7674737328758622568468) (lf 13893198023) (lf 13893198023)) (node (lf 136355080093924) (lf 8191246189211708604484) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1812111379) (lf 918834388870463542) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669479) (lf 7231817306008113594376) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564352199) (lf 7969930271034297679894) (lf 14564352199) (lf 14564352199)) (lf 974951)) (node (node (lf 102815008776339) (lf 1035953267949748324) (lf 102815008776339) (lf 102815008776339)) (node (lf 140749837828256) (lf 8781559980984648679432) (lf 140749837828256) (lf 140749837828256)) (node (lf 6241820701) (lf 8191237162221244547104) (lf 6241820701) (lf 6241820701)) (lf 3293455))) (node (node (node (lf 1335443) (lf 3440987) (lf 1335443) (lf 1335443)) (node (lf 1876141) (lf 8265096208204882935862) (lf 1876141) (lf 1876141)) (node (lf 14698520779) (lf 828744804740546580) (lf 14698520779) (lf 14698520779)) (node (lf 15906676933) (lf 7969903263730184568880) (lf 15906676933) (lf 15906676933))) (node (node (lf 7527046286980976582794) (lf 9060286488) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819243183) (lf 666609718516678668) (lf 12819243183) (lf 12819243183)) (node (lf 62127843418129) (lf 8559982887014198624278) (lf 62127843418129) (lf 62127843418129)) (node (lf 129757540335786) (lf 8560226107782356140102) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 46731190542357) (lf 1026922978950807610) (lf 46731190542357) (lf 46731190542357)) (node (lf 2039993) (lf 7231871349203642138632) (lf 2039993) (lf 2039993)) (node (lf 1108004269683425430) (lf 7305658335394219212826) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 141303956054201)) (node (node (lf 88521223397525) (lf 1026906483658555416) (lf 88521223397525) (lf 88521223397525)) (node (lf 1613893) (lf 7231790286609372577804) (lf 1613893) (lf 1613893)) (node (lf 6510338127) (lf 7453250308979743342630) (lf 6510338127) (lf 6510338127)) (lf 3277083))) (node (node (node (lf 1155205) (lf 3285391) (lf 1155205) (lf 1155205)) (node (lf 8486322024707295297670) (lf 1026922977138868282) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912724082829) (lf 6125039689778361270292) (lf 114912724082829) (lf 114912724082829)) (node (lf 128108608413863) (lf 972885284000301124) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1695883) (lf 837755301926486044) (lf 1695883) (lf 1695883)) (node (lf 97318457409680) (lf 8559919828922833928200) (lf 97318457409680) (lf 97318457409680)) (node (lf 6107603027) (lf 828759098526138390) (lf 6107603027) (lf 6107603027)) (lf 7584211047)) (node (node (lf 30238650343447) (lf 126452897726536) (lf 30238650343447) (lf 30238650343447)) (node (lf 855786745484361882) (lf 8560081958509419560968) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16711885013) (lf 8191210137324945391642) (lf 16711885013) (lf 16711885013)) (lf 210014103650366)) (node (node (lf 6375612447) (lf 126450682888216) (lf 6375612447) (lf 6375612447)) (node (lf 1026932878448541828) (lf 6125012663782550487052) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 12986944728738332016672) (lf 7305793449980110340134) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3260715))) (node (node (node (lf 1677860873) (lf 3449251) (lf 1677860873) (lf 1677860873)) (node (lf 12550791339) (lf 1035947767908483144) (lf 12550791339) (lf 12550791339)) (node (lf 8707854109071898083468) (lf 7453250299084138692628) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 66528037642343) (lf 1044949475108126800) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3288604689) (lf 94562832187399) (lf 3288604689) (lf 3288604689)) (node (lf 12349489300) (lf 5682272789415183171592) (lf 12349489300) (lf 12349489300)) (node (lf 102762974726248130400632852) (lf 7305793441184017317910) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 811059)) (node (node (lf 18143619751945) (lf 1026937272601968724) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015911309471) (lf 7453367386077380771848) (lf 105015911309471) (lf 105015911309471)) (node (lf 122610245001371) (lf 8560036935707285307424) (lf 122610245001371) (lf 122610245001371)) (lf 3383707)) (node (node (lf 14966841503) (lf 981870486714122268) (lf 14966841503) (lf 14966841503)) (node (lf 44535120453701) (lf 828753600296828940) (lf 44535120453701) (lf 44535120453701)) (node (lf 141302345441441) (lf 8560262118987189125158) (lf 141302345441441) (lf 141302345441441)) (lf 3309887)))) (node (node (node (node (lf 1106053) (lf 3391821) (lf 1106053) (lf 1106053)) (node (lf 1368227) (lf 9150620983040286703660) (lf 1368227) (lf 1368227)) (node (lf 99135754527527676485877828) (lf 7453367388276404027404) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1859747) (lf 8560145030894435418160) (lf 1859747) (lf 1859747))) (node (node (lf 80999653353768227677749252) (lf 100064886702087) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719403) (lf 9150593983432754987092) (lf 3288719403) (lf 3288719403)) (node (lf 16040714439) (lf 7674755343157132083220) (lf 16040714439) (lf 16040714439)) (node (lf 16644907238) (lf 8191291225207982391364) (lf 16644907238) (lf 16644907238))) (node (node (lf 10134659219) (lf 1008906381149601846) (lf 10134659219) (lf 10134659219)) (node (lf 105015642742935) (lf 6125039683181291503624) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967054487) (lf 8781695096670051434518) (lf 14967054487) (lf 14967054487)) (lf 2040055)) (node (node (lf 8043618171440365453450) (lf 126453166243942) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5033746499) (lf 8781587002582412951560) (lf 5033746499) (lf 5033746499)) (node (lf 14832853197) (lf 8191246169420499304480) (lf 14832853197) (lf 14832853197)) (lf 3227925))) (node (node (node (lf 1089541) (lf 3375457) (lf 1089541) (lf 1089541)) (node (lf 3154436131) (lf 1026920778115612726) (lf 3154436131) (lf 3154436131)) (node (lf 1679437) (lf 7674521155976508391444) (lf 1679437) (lf 1679437)) (node (lf 57731273252903) (lf 7969930285327948841008) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 647185) (lf 116557561364504) (lf 647185) (lf 647185)) (node (lf 16040452267) (lf 5460866824533992112136) (lf 16040452267) (lf 16040452267)) (node (lf 101553901283135817486237712) (lf 7231844335302459260950) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7584194637) (lf 7969930299621600002122) (lf 7584194637) (lf 7584194637))) (node (node (lf 10182981044251920580612) (lf 112159246352456) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 32439015923739) (lf 7969741112153366380552) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332287332425) (lf 7453250302382673575962) (lf 53332287332425) (lf 53332287332425)) (lf 1153058410315055288)) (node (node (lf 121506840682645) (lf 94562832187416) (lf 121506840682645) (lf 121506840682645)) (node (lf 55531042054213) (lf 7969660049559096819724) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101321423) (lf 7453277330577507614758) (lf 15101321423) (lf 15101321423)) (lf 3522845))) (node (node (node (lf 1613957) (lf 3441009) (lf 1613957) (lf 1613957)) (node (lf 7046832137) (lf 1026932871938015304) (lf 7046832137) (lf 7046832137)) (node (lf 121510062301381) (lf 7010483405318030360596) (lf 121510062301381) (lf 121510062301381)) (node (lf 131407143297191) (lf 909835988728627270) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433759) (lf 954848892238331932) (lf 1433759) (lf 1433759)) (node (lf 1532083) (lf 6124985639985762959368) (lf 1532083) (lf 1532083)) (node (lf 14698586323) (lf 7674638250666331865110) (lf 14698586323) (lf 14698586323)) (lf 16040911055)) (node (node (lf 10256632915856673923078) (lf 136348502523976) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1423171021246398492) (lf 909828288926007304) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 52233044189211) (lf 8560172040397571784730) (lf 52233044189211) (lf 52233044189211)) (lf 3162371)) (node (node (lf 4228112407) (lf 1008918473160097816) (lf 4228112407) (lf 4228112407)) (node (lf 1630279) (lf 7231817308207136849932) (lf 1630279) (lf 1630279)) (node (lf 123710025212065) (lf 8191237165519779430438) (lf 123710025212065) (lf 123710025212065)) (lf 3211569))) (node (node (node (lf 79791760533807327459983364) (lf 3187075) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055131661) (lf 1035951066443415624) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376005711) (lf 8560081965106489327636) (lf 6376005711) (lf 6376005711)) (node (lf 7047274569) (lf 7674728344649111994430) (lf 7047274569) (lf 7047274569))) (node (node (lf 10805715085) (lf 918828891312324652) (lf 10805715085) (lf 10805715085)) (node (lf 34638307581975) (lf 828744803935240200) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311307530437) (lf 8191237156723686408214) (lf 119311307530437) (lf 119311307530437)) (lf 2023603)) (node (node (lf 1269787) (lf 1117009265149542484) (lf 1269787) (lf 1269787)) (node (lf 17248542905) (lf 8560172030501967134728) (lf 17248542905) (lf 17248542905)) (node (lf 999920078253801626) (lf 7453277327278972731424) (lf 999920078253801626) (lf 999920078253801626)) (lf 3260681)) (node (node (lf 10625473221738958618640) (lf 85769423749148) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 48933703852103) (lf 7231889365801174908940) (lf 48933703852103) (lf 48933703852103)) (node (lf 9445746397716005191840) (lf 8560081977201117233194) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3227973))))) (node (node (node (node (node (lf 155653) (lf 3293511) (lf 155653) (lf 155653)) (node (lf 10625756950164750401552) (lf 837764093523214380) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 57729259986953) (lf 7674638245168773726220) (lf 57729259986953) (lf 57729259986953)) (node (lf 6913040483) (lf 7453340383171314171946) (lf 6913040483) (lf 6913040483))) (node (node (lf 1138699) (lf 3441021) (lf 1138699) (lf 1138699)) (node (lf 11879686315) (lf 1117018059967332424) (lf 11879686315) (lf 11879686315)) (node (lf 6375989319) (lf 972878684514615316) (lf 6375989319) (lf 6375989319)) (node (lf 8121032805) (lf 7969903271426765963326) (lf 8121032805) (lf 8121032805))) (node (node (lf 14026940553) (lf 1026915282369413164) (lf 14026940553) (lf 14026940553)) (node (lf 11437512780695877238806) (lf 7969669054559328321544) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 121510330671253) (lf 8191246163922941165590) (lf 121510330671253) (lf 121510330671253)) (lf 991349)) (node (node (lf 85232590831888008332066826) (lf 1026943869403299936) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 17248493745) (lf 8191246156226359771144) (lf 17248493745) (lf 17248493745)) (node (lf 6241869909) (lf 936849888300892192) (lf 6241869909) (lf 6241869909)) (lf 3260685))) (node (node (node (lf 1138823) (lf 3342673) (lf 1138823) (lf 1138823)) (node (lf 12013854883) (lf 1008906378532159542) (lf 12013854883) (lf 12013854883)) (node (lf 99739700883462732043010058) (lf 8560181039900245147660) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13134604257418583777348) (lf 8191237171017337569328) (lf 13134604257418583777348) (lf 13134604257418583777348))) (node (node (lf 112711552868493) (lf 85770966892568) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228243499) (lf 1035953266137808996) (lf 4228243499) (lf 4228243499)) (node (lf 62127843434573) (lf 8560289130689348747284) (lf 62127843434573) (lf 62127843434573)) (node (lf 15906660523) (lf 7674755370644922777670) (lf 15906660523) (lf 15906660523))) (node (node (lf 12013723795) (lf 100064618741814) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 7453205256490795139080) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14161600663) (lf 7231844337501482516506) (lf 14161600663) (lf 14161600663)) (lf 2039929)) (node (node (lf 15944730714125) (lf 774704900767711256) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 5682263784414951669772) (lf 14161584323) (lf 14161584323)) (node (lf 14832804045) (lf 8560199065293870940192) (lf 14832804045) (lf 14832804045)) (lf 3227927))) (node (node (node (lf 4630618117) (lf 3514795) (lf 4630618117) (lf 4630618117)) (node (lf 56628003266595) (lf 1026922976333332538) (lf 56628003266595) (lf 56628003266595)) (node (lf 100344827939109294114947140) (lf 6125012668180596998164) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 128108608643271) (lf 909831590682116158) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1187979) (lf 125353386082328) (lf 1187979) (lf 1187979)) (node (lf 3288719405) (lf 6493884492663606050824) (lf 3288719405) (lf 3288719405)) (node (lf 123159329751244) (lf 8560009908611962896406) (lf 123159329751244) (lf 123159329751244)) (node (lf 1941733) (lf 8781623067663315697738) (lf 1941733) (lf 1941733))) (node (node (lf 10537312389) (lf 119855827861576) (lf 10537312389) (lf 10537312389)) (node (lf 105015911276699) (lf 7969759126551875895304) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526426865689) (lf 8560081968405024210970) (lf 66526426865689) (lf 66526426865689)) (lf 2105565)) (node (node (lf 990879889489084556) (lf 102259413696536) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125907840311491) (lf 5903633720499123699724) (lf 125907840311491) (lf 125907840311491)) (node (lf 1843297) (lf 909828290939273254) (lf 1843297) (lf 1843297)) (lf 3227943))) (node (node (node (lf 581639) (lf 3391859) (lf 581639) (lf 581639)) (node (lf 32438613270563) (lf 1008922871206674504) (lf 32438613270563) (lf 32438613270563)) (node (lf 121509793800333) (lf 8560009907512451268628) (lf 121509793800333) (lf 121509793800333)) (node (lf 9076843046387410583718) (lf 936859785516154954) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1140957193) (lf 1035913685262712860) (lf 1140957193) (lf 1140957193)) (node (lf 12282388627) (lf 7305577260705321746440) (lf 12282388627) (lf 12282388627)) (node (lf 1728659) (lf 909828289865531414) (lf 1728659) (lf 1728659)) (lf 62129722499121)) (node (node (lf 819742003734659206) (lf 1026932874555457612) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4228309023) (lf 1071957875511640072) (lf 4228309023) (lf 4228309023)) (node (lf 12765570287955625001034) (lf 8781559990880253329434) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3260675)) (node (node (lf 12819112095) (lf 1117015860944044056) (lf 12819112095) (lf 12819112095)) (node (lf 98531217785703672605851654) (lf 6272613637970259607564) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123710025113761) (lf 8560181054193896308774) (lf 123710025113761) (lf 123710025113761)) (lf 3391803)))) (node (node (node (node (lf 155659) (lf 3490121) (lf 155659) (lf 155659)) (node (lf 15100813469) (lf 1008900880974020652) (lf 15100813469) (lf 15100813469)) (node (lf 57730333745221) (lf 909828289194442764) (lf 57730333745221) (lf 57730333745221)) (node (lf 1876195) (lf 882806693846089776) (lf 1876195) (lf 1876195))) (node (node (lf 614411) (lf 3359103) (lf 614411) (lf 614411)) (node (lf 15906218155) (lf 8265096220299510841420) (lf 15906218155) (lf 15906218155)) (node (lf 14027448519) (lf 7969876226739257507860) (lf 14027448519) (lf 14027448519)) (node (lf 7584161865) (lf 8560262132181328658494) (lf 7584161865) (lf 7584161865))) (node (node (lf 7674638256168252833928) (lf 100064618414134) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015777091751) (lf 5903651732698609958920) (lf 105015777091751) (lf 105015777091751)) (node (lf 990909030104334484) (lf 8191264178321450680342) (lf 990909030104334484) (lf 990909030104334484)) (lf 991351)) (node (node (lf 102814874558611) (lf 1117015861950873696) (lf 102814874558611) (lf 102814874558611)) (node (lf 140750240546992) (lf 7969903241739952013320) (lf 140750240546992) (lf 140750240546992)) (node (lf 6510321741) (lf 7453340377673756033056) (lf 6510321741) (lf 6510321741)) (lf 3211535))) (node (node (node (lf 1204363) (lf 3178841) (lf 1204363) (lf 1204363)) (node (lf 1417379) (lf 1116992771199664182) (lf 1417379) (lf 1417379)) (node (lf 13893214411) (lf 5903633724897170210836) (lf 13893214411) (lf 13893214411)) (node (lf 130307766132933) (lf 7969885249331675054128) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 6346382602072256233604) (lf 100064886702104) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449600047) (lf 666607519493423112) (lf 7449600047) (lf 7449600047)) (node (lf 53331750395977) (lf 7231817313704694988822) (lf 53331750395977) (lf 53331750395977)) (node (lf 130857723248842) (lf 8781560015069509140550) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 7748434236364146507923) (lf 954865384912748602) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515703) (lf 8560009900915381501960) (lf 1515703) (lf 1515703)) (node (lf 1108007568621060294) (lf 8191075029336124031002) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 1693419988130267224)) (node (node (lf 33537319477261) (lf 954848888546885656) (lf 33537319477261) (lf 33537319477261)) (node (lf 15235342531) (lf 6493920523659648335884) (lf 15235342531) (lf 15235342531)) (node (lf 1826911) (lf 8560289137286418513952) (lf 1826911) (lf 1826911)) (lf 3162395))) (node (node (node (lf 1122437) (lf 3506533) (lf 1122437) (lf 1122437)) (node (lf 1035923583015338118) (lf 8265096210403906191418) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724082885) (lf 7305604288900155785236) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407277777063) (lf 891820490707484740) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1695889) (lf 136348770959384) (lf 1695889) (lf 1695889)) (node (lf 11216124826914795126800) (lf 7453115184498247565320) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 123159329751184) (lf 7453232285785140805654) (lf 123159329751184) (lf 123159329751184)) (node (lf 15906676909) (lf 8560289168072744091736) (lf 15906676909) (lf 15906676909))) (node (node (lf 954848892909928580) (lf 123151745351691) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 104466155454618) (lf 7453277314084833198088) (lf 104466155454618) (lf 104466155454618)) (node (lf 66526426767385) (lf 972878684917268506) (lf 66526426767385) (lf 66526426767385)) (lf 210014640652382)) (node (node (lf 2214846491) (lf 119852807815192) (lf 2214846491) (lf 2214846491)) (node (lf 125907840311429) (lf 7453160222693544607756) (lf 125907840311429) (lf 125907840311429)) (node (lf 53332287299617) (lf 1071957877524906022) (lf 53332287299617) (lf 53332287299617)) (lf 3162411))) (node (node (node (lf 1630343) (lf 3375481) (lf 1630343) (lf 1630343)) (node (lf 10994520702000933650442) (lf 1117009263874179144) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8707800064226900869260) (lf 7453232284685629177876) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129454243941) (lf 1071967774337515594) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 2214731785) (lf 1116978478823964700) (lf 2214731785) (lf 2214731785)) (node (lf 12416606357) (lf 8191020976244990836744) (lf 12416606357) (lf 12416606357)) (node (lf 46734814781461) (lf 7305766419586253045782) (lf 46734814781461) (lf 46734814781461)) (lf 974947)) (node (node (lf 18143619768329) (lf 981901276328181844) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819325087) (lf 7969849198544423469064) (lf 12819325087) (lf 12819325087)) (node (lf 122610379350171) (lf 7231871362397781671968) (lf 122610379350171) (lf 122610379350171)) (lf 3482023)) (node (node (lf 14966579355) (lf 837755297430192156) (lf 14966579355) (lf 14966579355)) (node (lf 15503777987) (lf 7453205258689818394636) (lf 15503777987) (lf 15503777987)) (node (lf 123709890896033) (lf 8560199068592405823526) (lf 123709890896033) (lf 123709890896033)) (lf 3211583)))) (node (node (node (node (lf 548883) (lf 3260747) (lf 548883) (lf 548883)) (node (lf 2886000675) (lf 1116987273641525292) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852041) (lf 7453340366678639755276) (lf 48933703852041) (lf 48933703852041)) (node (lf 15504007363) (lf 1044936280431722544) (lf 15504007363) (lf 15504007363))) (node (node (lf 1663115) (lf 3473791) (lf 1663115) (lf 1663115)) (node (lf 15906218125) (lf 1026932872743518284) (lf 15906218125) (lf 15906218125)) (node (lf 14966972619) (lf 7969885233938512265236) (lf 14966972619) (lf 14966972619)) (node (lf 136355080093924) (lf 8560181070686570725444) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1812127763) (lf 954863185621057590) (lf 1812127763) (lf 1812127763)) (node (lf 105015642841255) (lf 7305604282303086018568) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564352151) (lf 8560226081394077073430) (lf 14564352151) (lf 14564352151)) (lf 974903)) (node (node (lf 6862900449933387776138) (lf 125353654616164) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1597507) (lf 7969930263337716285448) (lf 1597507) (lf 1597507)) (node (lf 6241755165) (lf 8560172043696106668064) (lf 6241755165) (lf 6241755165)) (lf 3326223))) (node (node (node (lf 1597587) (lf 3277151) (lf 1597587) (lf 1597587)) (node (lf 1876101) (lf 9150539923744552026166) (lf 1876101) (lf 1876101)) (node (lf 14698537163) (lf 7231799298206673846292) (lf 14698537163) (lf 14698537163)) (node (lf 1062977070778040516) (lf 8191264192615101841456) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 7527046286980775231620) (lf 112159246352408) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040468655) (lf 765696606900404250) (lf 16040468655) (lf 16040468655)) (node (lf 62128917192777) (lf 6125039690877872898070) (lf 62128917192777) (lf 62128917192777)) (node (lf 130857051963562) (lf 8191327255104513048646) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 46731190509573) (lf 102263910432826) (lf 46731190509573) (lf 46731190509573)) (node (lf 1531963) (lf 7305658325498614562824) (lf 1531963) (lf 1531963)) (node (lf 1108007568620961942) (lf 7453232287984164061210) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 136904835801273)) (node (node (lf 88521223397517) (lf 1035913683047514136) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042021443) (lf 7305577262904345001996) (lf 55531042021443) (lf 55531042021443)) (node (lf 6376087631) (lf 8560054953404329705510) (lf 6376087631) (lf 6376087631)) (lf 3293467))) (node (node (node (lf 13221601413) (lf 3309935) (lf 13221601413) (lf 13221601413)) (node (lf 3288653833) (lf 954875276826345544) (lf 3288653833) (lf 3288653833)) (node (lf 121509793849541) (lf 6272613642368306118676) (lf 121509793849541) (lf 121509793849541)) (node (lf 131407143526567) (lf 999906881764573252) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1302663) (lf 85770967253020) (lf 1302663) (lf 1302663)) (node (lf 1466419) (lf 5534689829625983565832) (lf 1466419) (lf 1466419)) (node (lf 5704933443) (lf 7231916392896497319958) (lf 5704933443) (lf 5704933443)) (lf 7584211023)) (node (node (lf 84022336846697872777953286) (lf 126453166161992) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4094124077) (lf 855785093397463048) (lf 4094124077) (lf 4094124077)) (node (lf 16711950553) (lf 7305793443383040573466) (lf 16711950553) (lf 16711950553)) (lf 17249018081)) (node (node (lf 2080595991) (lf 7516782616) (lf 2080595991) (lf 2080595991)) (node (lf 1026937276495052932) (lf 6272586616372495335436) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 12986944727638820388896) (lf 7453367402570055188518) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3309867))) (node (node (node (lf 40133852274697) (lf 3473785) (lf 40133852274697) (lf 40133852274697)) (node (lf 12550758563) (lf 119854284357704) (lf 12550758563) (lf 12550758563)) (node (lf 1695823) (lf 7453277320681902964756) (lf 1695823) (lf 1695823)) (node (lf 7584161895) (lf 1071971072872398928) (lf 7584161895) (lf 7584161895))) (node (node (lf 5436088337) (lf 94567060275244) (lf 5436088337) (lf 5436088337)) (node (lf 1499191) (lf 5903633718300100444168) (lf 1499191) (lf 1499191)) (node (lf 102762974708232082422267924) (lf 7453367393773962166294) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 13651122103079349665842)) (node (node (lf 48930482233365) (lf 1035944471588290644) (lf 48930482233365) (lf 48930482233365)) (node (lf 860289795624386718) (lf 7674728314962298044424) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 120410684874907) (lf 7453250305681208459296) (lf 120410684874907) (lf 120410684874907)) (lf 3178761)) (node (node (lf 8191210140627843104918) (lf 1008892084880998428) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 48933166964805) (lf 7305658327697637818380) (lf 48933166964805) (lf 48933166964805)) (node (lf 141302345375905) (lf 828759099868315690) (lf 141302345375905) (lf 141302345375905)) (lf 3350935)))) (node (node (node (node (lf 1138821) (lf 3457357) (lf 1138821) (lf 1138821)) (node (lf 1400995) (lf 837769591081353270) (lf 1400995) (lf 1400995)) (node (lf 99135754527523827993837576) (lf 7674728317161321299980) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1876069) (lf 7305793455477668479024) (lf 1876069) (lf 1876069))) (node (node (lf 81000833945388945089052676) (lf 100064618266635) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719399) (lf 1026937270790029396) (lf 3288719399) (lf 3288719399)) (node (lf 16040845519) (lf 8191264177221939052564) (lf 16040845519) (lf 16040845519)) (node (lf 16644907236) (lf 8560226106682844512324) (lf 16644907236) (lf 16644907236))) (node (node (lf 10403094675) (lf 1008906381418037302) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322663) (lf 6493974564656153624584) (lf 135802505322663) (lf 135802505322663)) (node (lf 16577667271) (lf 6125039693076896153626) (lf 16577667271) (lf 16577667271)) (lf 16712130743)) (node (node (lf 8043618172539877081226) (lf 1117019160485757030) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5570617411) (lf 8191327221019652587528) (lf 5570617411) (lf 5570617411)) (node (lf 14832853149) (lf 8560181050895361425440) (lf 14832853149) (lf 14832853149)) (lf 3277077))) (node (node (node (lf 872488965) (lf 3408225) (lf 872488965) (lf 872488965)) (node (lf 3691307043) (lf 918836583665827898) (lf 3691307043) (lf 3691307043)) (node (lf 44535388921925) (lf 7969669061156398088212) (lf 44535388921925) (lf 44535388921925)) (node (lf 61029808136231) (lf 8560226095687728234544) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 385055) (lf 119855827861528) (lf 385055) (lf 385055)) (node (lf 12819226791) (lf 5534653800828964536328) (lf 12819226791) (lf 12819226791)) (node (lf 101553901350691461298487312) (lf 7305631311597431685142) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7584194605) (lf 8191291228506517274698) (lf 7584194605) (lf 7584194605))) (node (node (lf 10182981046450943836164) (lf 112155286896651) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11584834534455804051498) (lf 8560036922513145774088) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 66526963769429) (lf 8560054946807259938842) (lf 66526963769429) (lf 66526963769429)) (lf 892989)) (node (node (lf 121506840682637) (lf 954857684640038936) (lf 121506840682637) (lf 121506840682637)) (node (lf 55531042086981) (lf 8191020978444014092300) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101321375) (lf 8781442903887011250214) (lf 15101321375) (lf 15101321375)) (lf 3178785))) (node (node (node (lf 1105927) (lf 3457393) (lf 1105927) (lf 1105927)) (node (lf 162734700625958) (lf 1035940071326974024) (lf 162734700625958) (lf 162734700625958)) (node (lf 130306155323589) (lf 7231844334202947633172) (lf 130306155323589) (lf 130306155323589)) (node (lf 135805189808295) (lf 936857586492899398) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695903) (lf 981870490002604060) (lf 1695903) (lf 1695903)) (node (lf 1466531) (lf 6493920521460625080328) (lf 1466531) (lf 1466531)) (node (lf 14295916739) (lf 7969786155846221561878) (lf 14295916739) (lf 14295916739)) (lf 16040911023)) (node (node (lf 10256632915856606773254) (lf 136348770959432) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564735) (lf 936849886690279432) (lf 1564735) (lf 1564735)) (node (lf 52232909905995) (lf 7969885237237047148570) (lf 52232909905995) (lf 52232909905995)) (lf 3195139)) (node (node (lf 6375596055) (lf 112157702848536) (lf 6375596055) (lf 6375596055)) (node (lf 43435608825923) (lf 7305604284502109274124) (lf 43435608825923) (lf 43435608825923)) (node (lf 123710025179345) (lf 8560172046994641551398) (lf 123710025179345) (lf 123710025179345)) (lf 3359031))) (node (node (node (lf 79174032212100) (lf 3219847) (lf 79174032212100) (lf 79174032212100)) (node (lf 33538124898317) (lf 123152819290184) (lf 33538124898317) (lf 33538124898317)) (node (lf 7449747535) (lf 855785094202769428) (lf 7449747535) (lf 7449747535)) (node (lf 66528037642341) (lf 8191237178713918963774) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11879456909) (lf 954857688331354156) (lf 11879456909) (lf 11879456909)) (node (lf 65425170161703) (lf 7231799291609604079624) (lf 65425170161703) (lf 65425170161703)) (node (lf 119311307530389) (lf 8560172038198548529174) (lf 119311307530389) (lf 119311307530389)) (lf 1859795)) (node (node (lf 32437673631771) (lf 1008926172627337306) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819243169) (lf 8781532959386884407304) (lf 12819243169) (lf 12819243169)) (node (lf 990912328639266970) (lf 7674638256163890004000) (lf 990912328639266970) (lf 990912328639266970)) (lf 3326217)) (node (node (lf 87046200935750735069642768) (lf 1116978477548503068) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 57729796874311) (lf 7453250294686092181516) (lf 57729796874311) (lf 57729796874311)) (node (lf 9445746397716005126304) (lf 909828291207708714) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3162439))))) (node (node (node (node (node (lf 286725) (lf 3342663) (lf 286725) (lf 286725)) (node (lf 10805829789) (lf 918828887084433452) (lf 10805829789) (lf 10805829789)) (node (lf 48933703852101) (lf 8560081960708442816524) (lf 48933703852101) (lf 48933703852101)) (node (lf 6778806339) (lf 7674755355251759988778) (lf 6778806339) (lf 6778806339))) (node (node (lf 106507) (lf 3473789) (lf 106507) (lf 106507)) (node (lf 97318390292621) (lf 126451354222664) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 7453340371076686266388) (lf 7449731143) (lf 7449731143)) (node (lf 7047258185) (lf 8191264200311683235902) (lf 7047258185) (lf 7047258185))) (node (node (lf 11879587985) (lf 1116987274916986924) (lf 11879587985) (lf 11879587985)) (node (lf 93696104730988573316399126) (lf 8191029983444245594120) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 990910679573217476) (lf 8560181045397803286550) (lf 990910679573217476) (lf 990910679573217476)) (lf 958565)) (node (node (lf 85232590957989897477251082) (lf 1026943869671735392) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 17248493729) (lf 8560181037701221892104) (lf 17248493729) (lf 17248493729)) (node (lf 6241869901) (lf 972878685319921696) (lf 6241869901) (lf 6241869901)) (lf 3293453))) (node (node (node (lf 1204359) (lf 3391829) (lf 1204359) (lf 1204359)) (node (lf 15235080355) (lf 1026920777310076982) (lf 15235080355) (lf 15235080355)) (node (lf 12175202411205714526218) (lf 8560226075896518934540) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 130307766132963) (lf 8560172052492199690288) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 95118293049477) (lf 85771235328024) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449468971) (lf 9150621013826612281444) (lf 7449468971) (lf 7449468971)) (node (lf 53331750412361) (lf 5903651740395191353366) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040878251) (lf 7969903275824812474438) (lf 16040878251) (lf 16040878251))) (node (node (lf 14161207443) (lf 100064887177270) (lf 14161207443) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 7674566185375712411656) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16577716423) (lf 7305631313796454940698) (lf 16577716423) (lf 16577716423)) (lf 13872496543863466164312)) (node (node (lf 18143888187405) (lf 819740897712504856) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235326147) (lf 5903624713299868942348) (lf 15235326147) (lf 15235326147)) (node (lf 14832803997) (lf 8781559994178788212768) (lf 14832803997) (lf 14832803997)) (lf 3277079))) (node (node (node (lf 4630683653) (lf 3375461) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 1035930175722291258) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100344827939109294114947084) (lf 6272586620770541846548) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108608643239) (lf 936853188446388286) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1187975) (lf 126452897726488) (lf 1187975) (lf 1187975)) (node (lf 7583703087) (lf 828739306377019400) (lf 7583703087) (lf 7583703087)) (node (lf 1008921229322190992) (lf 828753600967917590) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1941709) (lf 8781650089261079969866) (lf 1941709) (lf 1941709))) (node (node (lf 117108525670533) (lf 119852807815179) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015911211163) (lf 8560054936911655288840) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526963769417) (lf 891813891624452122) (lf 66526963769417) (lf 66526963769417)) (lf 1941725)) (node (node (lf 990878240020267148) (lf 1035930175722176536) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125908377182403) (lf 828744804203675660) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332690051161) (lf 936849888703545382) (lf 53332690051161) (lf 53332690051161)) (lf 3260711))) (node (node (node (lf 1122439) (lf 3424627) (lf 1122439) (lf 1122439)) (node (lf 90067113590792198824411146) (lf 1026937269984591944) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886822541) (lf 6494001592850987663380) (lf 130305886822541) (lf 130305886822541)) (node (lf 9076870068535266164902) (lf 972888582535184458) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2214731789) (lf 85770967580700) (lf 2214731789) (lf 2214731789)) (node (lf 12550824099) (lf 7453151213295266594824) (lf 12550824099) (lf 12550824099)) (node (lf 14698569923) (lf 936849887629803542) (lf 14698569923) (lf 14698569923)) (lf 13577312605488510992464)) (node (node (lf 18143619768341) (lf 112159246647372) (lf 18143619768341) (lf 18143619768341)) (node (lf 11732412989545260630046) (lf 7305766411889671651336) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12765570287955625000986) (lf 8560262112390119358490) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3285391)) (node (node (lf 14966595743) (lf 1117019159478976536) (lf 14966595743) (lf 14966595743)) (node (lf 12027736546106405347334) (lf 7010483400919983849484) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 141302345490593) (lf 7674755353052736733222) (lf 141302345490593) (lf 141302345490593)) (lf 3522875)))) (node (node (node (node (lf 286731) (lf 3162443) (lf 286731) (lf 286731)) (node (lf 15100813457) (lf 1026915279751938092) (lf 15100813457) (lf 15100813457)) (node (lf 48933166948361) (lf 936849886958714892) (lf 48933166948361) (lf 48933166948361)) (node (lf 15369789635) (lf 891813893100847152) (lf 15369789635) (lf 15369789635))) (node (node (lf 1155211) (lf 3383707) (lf 1155211) (lf 1155211)) (node (lf 11879686285) (lf 8412670172889455689804) (lf 11879686285) (lf 11879686285)) (node (lf 14966989007) (lf 8191237155624174780436) (lf 14966989007) (lf 14966989007)) (node (lf 8121032777) (lf 7674737355146901635140) (lf 8121032777) (lf 8121032777))) (node (node (lf 1204243) (lf 100060390408203) (lf 1204243) (lf 1204243)) (node (lf 105015777091735) (lf 828747002958528520) (lf 105015777091735) (lf 105015777091735)) (node (lf 990910679573102740) (lf 8560199059796312801302) (lf 990910679573102740) (lf 990910679573102740)) (lf 8121147495)) (node (node (lf 120407060603027) (lf 1117015862219309152) (lf 120407060603027) (lf 120407060603027)) (node (lf 140750240546976) (lf 8191264170624869285896) (lf 140750240546976) (lf 140750240546976)) (node (lf 6510321693) (lf 7305793446681575456800) (lf 6510321693) (lf 6510321693)) (lf 3244303))) (node (node (node (lf 1335435) (lf 3359067) (lf 1335435) (lf 1335435)) (node (lf 1876131) (lf 7822338321638029361206) (lf 1876131) (lf 1876131)) (node (lf 120410282221763) (lf 6124994653782087483412) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906709733) (lf 8560181059691454447664) (lf 15906709733) (lf 15906709733))) (node (node (lf 7526974222789667537028) (lf 102263641554968) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702699) (lf 675614718748180488) (lf 11879702699) (lf 11879702699)) (node (lf 62127843418185) (lf 7453178242589612261398) (lf 62127843418185) (lf 62127843418185)) (node (lf 130857723248810) (lf 7969930297422576746566) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1220629) (lf 981886982677020730) (lf 1220629) (lf 1220629)) (node (lf 16711622839) (lf 8781370829800298774536) (lf 16711622839) (lf 16711622839)) (node (lf 999917878626533526) (lf 8560009910810986151962) (lf 999917878626533526) (lf 999917878626533526)) (lf 136905775325369)) (node (node (lf 85837127663781805736280076) (lf 981870486713761816) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14161633475) (lf 828743704692031500) (lf 14161633475) (lf 14161633475)) (node (lf 53332690034767) (lf 8781695102167609573408) (lf 53332690034767) (lf 53332690034767)) (lf 3195163))) (node (node (node (lf 13221568645) (lf 3457383) (lf 13221568645) (lf 13221568645)) (node (lf 1035927981061849222) (lf 8265123232001670463546) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121510062301387) (lf 7453178241490100633620) (lf 121510062301387) (lf 121510062301387)) (node (lf 135805324288199) (lf 909834889216999492) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1302667) (lf 774704907143184412) (lf 1302667) (lf 1302667)) (node (lf 11879702701) (lf 7674476113383164837896) (lf 11879702701) (lf 11879702701)) (node (lf 123159329734800) (lf 7674593214670058078230) (lf 123159329734800) (lf 123159329734800)) (node (lf 15906480301) (lf 8781695132953935151192) (lf 15906480301) (lf 15906480301))) (node (node (lf 1237015) (lf 125353386082376) (lf 1237015) (lf 1237015)) (node (lf 104466155389082) (lf 7674638242969750470664) (lf 104466155389082) (lf 104466155389082)) (node (lf 12691792317210304249880) (lf 999900282681540634) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 210014640652350)) (node (node (lf 2214846487) (lf 123151745351704) (lf 2214846487) (lf 2214846487)) (node (lf 1026937276964839618) (lf 7969669056758351577100) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 12986944728738600517712) (lf 7453340380972290916390) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195179))) (node (node (node (lf 1677795333) (lf 3408249) (lf 1677795333) (lf 1677795333)) (node (lf 11611234467) (lf 1008926169741606984) (lf 11611234467) (lf 11611234467)) (node (lf 8707854109071898132620) (lf 7674593213570546450452) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 66527500755045) (lf 972891881070067792) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3288473609) (lf 819749699509993516) (lf 3288473609) (lf 3288473609)) (node (lf 1466517) (lf 8559955857719852957704) (lf 1466517) (lf 1466517)) (node (lf 48933972254741) (lf 7453340372176197894166) (lf 48933972254741) (lf 48933972254741)) (lf 974931)) (node (node (lf 48930482233367) (lf 1008922873824018516) (lf 48930482233367) (lf 48930482233367)) (node (lf 12819292335) (lf 8560145008904202862600) (lf 12819292335) (lf 12819292335)) (node (lf 121510733373595) (lf 7305658338692754096160) (lf 121510733373595) (lf 121510733373595)) (lf 3514795)) (node (node (lf 12819095703) (lf 918820090991411228) (lf 12819095703) (lf 12819095703)) (node (lf 15503843527) (lf 7969714092754625363980) (lf 15503843527) (lf 15503843527)) (node (lf 141302345441489) (lf 7969930279830390702118) (lf 141302345441489) (lf 141302345441489)) (lf 3244351)))) (node (node (node (node (lf 548899) (lf 3293515) (lf 548899) (lf 548899)) (node (lf 3422871587) (lf 8412724198492798189612) (lf 3422871587) (lf 3422871587)) (node (lf 57729796874249) (lf 8560145011103226118156) (lf 57729796874249) (lf 57729796874249)) (node (lf 15504007331) (lf 7305766433879904206896) (lf 15504007331) (lf 15504007331))) (node (node (lf 1155085) (lf 3539327) (lf 1155085) (lf 1155085)) (node (lf 1062946280693907596) (lf 9150621000632472748108) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040714443) (lf 8191246162823429537812) (lf 16040714443) (lf 16040714443)) (node (lf 15638249700) (lf 7674755369545411149892) (lf 15638249700) (lf 15638249700))) (node (node (lf 5570224147) (lf 954863185889493046) (lf 5570224147) (lf 5570224147)) (node (lf 105015642841239) (lf 7453178234893030866952) (lf 105015642841239) (lf 105015642841239)) (node (lf 14967054535) (lf 8560262110191096102934) (lf 14967054535) (lf 14967054535)) (lf 7986798647)) (node (node (lf 8043492070650799079562) (lf 1117018061242564708) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4765294659) (lf 8191291192222633558024) (lf 4765294659) (lf 4765294659)) (node (lf 15101305051) (lf 7453376406470775062560) (lf 15101305051) (lf 15101305051)) (lf 3178773))) (node (node (node (lf 1597603) (lf 3318163) (lf 1597603) (lf 1597603)) (node (lf 125355869618308) (lf 8412724203990356328502) (lf 125355869618308) (lf 125355869618308)) (node (lf 14698504387) (lf 7305586274501646270484) (lf 14698504387) (lf 14698504387)) (node (lf 1892455) (lf 8560199074089963962416) (lf 1892455) (lf 1892455))) (node (node (lf 253969) (lf 112159514787864) (lf 253969) (lf 253969)) (node (lf 11745452199) (lf 111063023394890) (lf 11745452199) (lf 11745452199)) (node (lf 53331750363153) (lf 6493974572352735019030) (lf 53331750363153) (lf 53331750363153)) (node (lf 1941613) (lf 8560262136579375169606) (lf 1941613) (lf 1941613))) (node (node (lf 10182728842672787832836) (lf 1116994971498381370) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 33539064422427) (lf 7453232278088559411208) (lf 33539064422427) (lf 33539064422427)) (node (lf 1108007568218308758) (lf 8560036932408750424090) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 1153058410315186392)) (node (node (lf 121506572230797) (lf 85769423388696) (lf 121506572230797) (lf 121506572230797)) (node (lf 46734412161093) (lf 7453151215494289850380) (lf 46734412161093) (lf 46734412161093)) (node (lf 12913153249393756454942) (lf 828759099599880230) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3326235))) (node (node (node (lf 1220741) (lf 3342703) (lf 1220741) (lf 1220741)) (node (lf 7046832167) (lf 981896874993221704) (lf 7046832167) (lf 7046832167)) (node (lf 130305886871749) (lf 6493974571253223391252) (lf 130305886871749) (lf 130305886871749)) (node (lf 127008828350631) (lf 1044942878038360132) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433735) (lf 918820095219302428) (lf 1433735) (lf 1433735)) (node (lf 3959873587) (lf 5682263782215928414216) (lf 3959873587) (lf 3959873587)) (node (lf 5704933395) (lf 7305703369191469744150) (lf 5704933395) (lf 5704933395)) (lf 7449927759)) (node (node (lf 10256524826167014998022) (lf 9060614216) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 4094124061) (lf 882806691161735176) (lf 4094124061) (lf 4094124061)) (node (lf 136354476007636) (lf 7453367395972985421850) (lf 136354476007636) (lf 136354476007636)) (lf 2105593)) (node (node (lf 4228112411) (lf 136347495497752) (lf 4228112411) (lf 4228112411)) (node (lf 8412670172895966150788) (lf 828747003226963980) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123710025212121) (lf 7674728331454972461094) (lf 123710025212121) (lf 123710025212121)) (lf 3391789))) (node (node (node (lf 4899086345) (lf 3506553) (lf 4899086345) (lf 4899086345)) (node (lf 6862972516324592599178) (lf 1117012562409111624) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465227) (lf 7674638249566820237332) (lf 5436465227) (lf 5436465227)) (node (lf 66527500755017) (lf 1044953873154637912) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5436219409) (lf 94562832187403) (lf 5436219409) (lf 5436219409)) (node (lf 34638307680295) (lf 6124994647185017716744) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762974726246480931749908) (lf 7674728322658879438870) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2023651)) (node (node (lf 48929945329673) (lf 116557293158484) (lf 48929945329673) (lf 48929945329673)) (node (lf 12819308721) (lf 7969876220142187741192) (lf 12819308721) (lf 12819308721)) (node (lf 999920078253867210) (lf 7231916398394055458848) (lf 999920078253867210) (lf 999920078253867210)) (lf 3211529)) (node (node (lf 1318945) (lf 1026906483658915868) (lf 1318945) (lf 1318945)) (node (lf 57729259987013) (lf 7453232280287582666764) (lf 57729259987013) (lf 57729259987013)) (node (lf 9445746397716005191888) (lf 7305703380186586021930) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3547567)))) (node (node (node (node (lf 1204357) (lf 3490125) (lf 1204357) (lf 1204357)) (node (lf 1466531) (lf 918834384642572342) (lf 1466531) (lf 1466531)) (node (lf 99135754527527676485861384) (lf 8560172032700990390284) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 59930162520133) (lf 7453367408067613327408) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 81000834017446539126980612) (lf 9060286475) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228259887) (lf 9150621005030519259220) (lf 4228259887) (lf 4228259887)) (node (lf 1712209) (lf 8781559987581718446100) (lf 1712209) (lf 1712209)) (node (lf 16040960227) (lf 8191327254005001420868) (lf 16040960227) (lf 16040960227))) (node (node (lf 12013707411) (lf 1026920779659116598) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322647) (lf 828750301493461000) (lf 135802505322647) (lf 135802505322647)) (node (lf 14564253847) (lf 6272613645666841002010) (lf 14564253847) (lf 14564253847)) (lf 2023655)) (node (node (lf 1286173) (lf 1117019160754192486) (lf 1286173) (lf 1286173)) (node (lf 6644359235) (lf 8560262102494514708488) (lf 6644359235) (lf 6644359235)) (node (lf 15101305045) (lf 7674755349754201849888) (lf 15101305045) (lf 15101305045)) (lf 3326229))) (node (node (node (lf 1409359877) (lf 3440993) (lf 1409359877) (lf 1409359877)) (node (lf 3691372583) (lf 954865381221662778) (lf 3691372583) (lf 3691372583)) (node (lf 44535388921869) (lf 8191029990041315360788) (lf 44535388921869) (lf 44535388921869)) (node (lf 65427854647335) (lf 8560262124484747264048) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 647199) (lf 119856096296984) (lf 647199) (lf 647199)) (node (lf 16040452263) (lf 5682227753418909384712) (lf 16040452263) (lf 16040452263)) (node (lf 101553901350691461298454544) (lf 7453205264187376533526) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7315693645) (lf 8560226109981379395658) (lf 7315693645) (lf 7315693645))) (node (node (lf 10182981046451145187332) (lf 112159514787912) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 11584834534455804051482) (lf 828755799051681800) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 53332287332377) (lf 828759098794573850) (lf 53332287332377) (lf 53332287332377)) (lf 761917)) (node (node (lf 121506572181645) (lf 1026915279751708696) (lf 121506572181645) (lf 121506572181645)) (node (lf 55531042021381) (lf 8559955859918876213260) (lf 55531042021381) (lf 55531042021381)) (node (lf 14967070927) (lf 855785095410728998) (lf 14967070927) (lf 14967070927)) (lf 3211553))) (node (node (node (lf 73735) (lf 3482023) (lf 73735) (lf 73735)) (node (lf 162734700625928) (lf 112157702848584) (lf 162734700625928) (lf 162734700625928)) (node (lf 114912724033677) (lf 7305631310497920057364) (lf 114912724033677) (lf 114912724033677)) (node (lf 9076870068535266394310) (lf 972886383511928902) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1695919) (lf 1008892087498440732) (lf 1695919) (lf 1695919)) (node (lf 1466515) (lf 828743704423596040) (lf 1466515) (lf 1466515)) (node (lf 14295916691) (lf 855785094336987158) (lf 14295916691) (lf 14295916691)) (lf 131407076245678)) (node (node (lf 10671546515) (lf 954875280517398604) (lf 10671546515) (lf 10671546515)) (node (lf 34638576148527) (lf 972878683709308936) (lf 34638576148527) (lf 34638576148527)) (node (lf 52232909905947) (lf 7674755346455666966554) (lf 52232909905947) (lf 52232909905947)) (lf 3219847)) (node (node (lf 6375858207) (lf 1008922871206674456) (lf 6375858207) (lf 6375858207)) (node (lf 56629748359235) (lf 7453178237092054122508) (lf 56629748359235) (lf 56629748359235)) (node (lf 141302345490649) (lf 7453376409769309945894) (lf 141302345490649) (lf 141302345490649)) (lf 3424567))) (node (node (node (lf 79174032212100) (lf 3375485) (lf 79174032212100) (lf 79174032212100)) (node (lf 59926403964941) (lf 1117015860944044104) (lf 59926403964941) (lf 59926403964941)) (node (lf 5302214727) (lf 891813891221798932) (lf 5302214727) (lf 5302214727)) (node (lf 62129454227529) (lf 7453376422963449479230) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 14026940557) (lf 981879286095626284) (lf 14026940557) (lf 14026940557)) (node (lf 65424633159703) (lf 7305586267904576503816) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510599237829) (lf 7453376400973216923670) (lf 121510599237829) (lf 121510599237829)) (lf 1859763)) (node (node (lf 50031738724379) (lf 1026940571136852058) (lf 50031738724379) (lf 50031738724379)) (node (lf 17248542897) (lf 7453376393276635529224) (lf 17248542897) (lf 17248542897)) (node (lf 999919527894007962) (lf 8560081971703559094304) (lf 999919527894007962) (lf 999919527894007962)) (lf 3178765)) (node (node (lf 10625756950164884652056) (lf 9150539909450900865052) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 44535120453641) (lf 828759097855049740) (lf 44535120453641) (lf 44535120453641)) (node (lf 9445746397715736690848) (lf 936849888971980842) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3211591))))) (node (node (node (node (node (lf 548869) (lf 3408201) (lf 548869) (lf 548869)) (node (lf 15100813471) (lf 954857684640268332) (lf 15100813471) (lf 15100813471)) (node (lf 57729796874309) (lf 882806691430170636) (lf 57729796874309) (lf 57729796874309)) (node (lf 6778806307) (lf 8560226092389193351210) (lf 6778806307) (lf 6778806307))) (node (node (lf 221195) (lf 3506557) (lf 221195) (lf 221195)) (node (lf 130304007577771) (lf 1117019159478976584) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449862223) (lf 7305793440084505690132) (lf 7449862223) (lf 7449862223)) (node (lf 66528037642313) (lf 8560199081786545356862) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14027071633) (lf 837769595577647158) (lf 14027071633) (lf 14027071633)) (node (lf 101717107957927) (lf 8559964864919107715080) (lf 101717107957927) (lf 101717107957927)) (node (lf 990910679573217428) (lf 7674755344256643710998) (lf 990910679573217428) (lf 990910679573217428)) (lf 958549)) (node (node (lf 85232590957989897410068490) (lf 1035951068658057312) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 17248428193) (lf 8781541966586139164680) (lf 17248428193) (lf 17248428193)) (node (lf 6241869853) (lf 1044936279357980704) (lf 6241869853) (lf 6241869853)) (lf 3326221))) (node (node (node (lf 1335431) (lf 3424597) (lf 1335431) (lf 1335431)) (node (lf 12013887651) (lf 1035927976699035702) (lf 12013887651) (lf 12013887651)) (node (lf 12175256455500754599946) (lf 8560262104693537964044) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15638241507) (lf 7453376415266868084784) (lf 15638241507) (lf 15638241507))) (node (node (lf 112711552835717) (lf 94567328481304) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243495) (lf 1117018059967430756) (lf 4228243495) (lf 4228243495)) (node (lf 62127843434569) (lf 828747003898052630) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040681643) (lf 8191264204709729747014) (lf 16040681643) (lf 16040681643))) (node (node (lf 12013756563) (lf 1116992772475125814) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 7969714090555602108424) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14966907031) (lf 7453205266386399789082) (lf 14966907031) (lf 14966907031)) (lf 1693419988264583272)) (node (node (lf 33537319477269) (lf 85766739034136) (lf 33537319477269) (lf 33537319477269)) (node (lf 13624729795) (lf 6124985642184786214924) (lf 13624729795) (lf 13624729795)) (node (lf 14832738461) (lf 8560226086891635212320) (lf 14832738461) (lf 14832738461)) (lf 3293463))) (node (node (node (lf 9463472261) (lf 3391845) (lf 9463472261) (lf 9463472261)) (node (lf 127005338427555) (lf 102262098165818) (lf 127005338427555) (lf 127005338427555)) (node (lf 100344827939107644646129676) (lf 7010456383720266088468) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 135805726957799) (lf 972881985465417790) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1302673) (lf 9060614168) (lf 1302673) (lf 1302673)) (node (lf 7583703085) (lf 7231754255613330292744) (lf 7583703085) (lf 7583703085)) (node (lf 114912791199888) (lf 7231871356900223533078) (lf 114912791199888) (lf 114912791199888)) (node (lf 1941677) (lf 8560262142076933308496) (lf 1941677) (lf 1941677))) (node (node (lf 14295474325) (lf 119856096297032) (lf 14295474325) (lf 14295474325)) (node (lf 102816351084699) (lf 828759097586614280) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332287234073) (lf 909828290133966874) (lf 53332287234073) (lf 53332287234073)) (lf 17181802716)) (node (node (lf 990879889489035404) (lf 112155286896664) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 125908377247941) (lf 7231799293808627335180) (lf 125908377247941) (lf 125908377247941)) (node (lf 53332690018337) (lf 999900283486847014) (lf 53332690018337) (lf 53332690018337)) (lf 3309863))) (node (node (node (lf 1237127) (lf 3506547) (lf 1237127) (lf 1237127)) (node (lf 10994466657705893576714) (lf 1035944469373550664) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8707854109071898132676) (lf 828753600833699860) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9076870067985174806694) (lf 999910180299456586) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288473613) (lf 85771236016156) (lf 3288473613) (lf 3288473613)) (node (lf 12550824083) (lf 7674512142180183867400) (lf 12550824083) (lf 12550824083)) (node (lf 14698569875) (lf 972878684648833046) (lf 14698569875) (lf 14698569875)) (lf 13577312605488510992432)) (node (node (lf 13745439023113) (lf 112159515082828) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819325111) (lf 7453340364479616499720) (lf 12819325111) (lf 12819325111)) (node (lf 12765561280206010400794) (lf 6494001599448057430048) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3318163)) (node (node (lf 10671579287) (lf 774704902646890524) (lf 10671579287) (lf 10671579287)) (node (lf 12027736546106338197510) (lf 7231844329804901122060) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 123709890961617) (lf 7969903258232626429990) (lf 123709890961617) (lf 123709890961617)) (lf 3309885)))) (node (node (node (node (lf 548875) (lf 3195211) (lf 548875) (lf 548875)) (node (lf 1008894837821505680) (lf 1035922479140896812) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 57729259970569) (lf 1044936278015803404) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369789603) (lf 909828291610361904) (lf 15369789603) (lf 15369789603))) (node (node (lf 1269899) (lf 3408255) (lf 1269899) (lf 1269899)) (node (lf 15906250925) (lf 954875278705459276) (lf 15906250925) (lf 15906250925)) (node (lf 16040730831) (lf 8560172037099036901396) (lf 16040730831) (lf 16040730831)) (node (lf 136904835916005) (lf 7969885260326791331908) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1543675923) (lf 100064886849590) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 7010456377123196321800) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967054547) (lf 8781559988681230073878) (lf 14967054547) (lf 14967054547)) (lf 8121147447)) (node (node (lf 120409073885339) (lf 1035953267681312868) (lf 120409073885339) (lf 120409073885339)) (node (lf 140750240481440) (lf 8560199052099731406856) (lf 140750240481440) (lf 140750240481440)) (node (lf 6241820749) (lf 7674728328156437577760) (lf 6241820749) (lf 6241820749)) (lf 3260687))) (node (node (node (lf 1597579) (lf 3391835) (lf 1597579) (lf 1597579)) (node (lf 1417349) (lf 8412634131997808754742) (lf 1417349) (lf 1417349)) (node (lf 13758980291) (lf 6493929535256949604372) (lf 13758980291) (lf 13758980291)) (node (lf 15638241477) (lf 7674755358550294872112) (lf 15638241477) (lf 15638241477))) (node (node (lf 7527046280383705464964) (lf 102263909990424) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702695) (lf 909801899371872264) (lf 11879702695) (lf 11879702695)) (node (lf 62128917192781) (lf 8191048005539336503318) (lf 62128917192781) (lf 62128917192781)) (node (lf 130857723052202) (lf 8191291226307494019142) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 46731190509587) (lf 1008908580441292858) (lf 46731190509587) (lf 46731190509587)) (node (lf 16711622839) (lf 828753600028393480) (lf 16711622839) (lf 16711622839)) (node (lf 1108007568621060246) (lf 828753601236353050) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 141303956185305)) (node (node (lf 85837127663780156267462668) (lf 1008892084880637976) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8338874188302428700867) (lf 7010429357724455305228) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510338139) (lf 7305676356389798494246) (lf 6510338139) (lf 6510338139)) (lf 3244315))) (node (node (node (lf 10000375941) (lf 3244399) (lf 10000375941) (lf 10000375941)) (node (lf 1035927981531652230) (lf 8412724206189379584058) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 130306155323595) (lf 7969687075554907602964) (lf 130306155323595) (lf 130306155323595)) (node (lf 135805324288167) (lf 936856486981271620) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1433739) (lf 819740903416971292) (lf 1433739) (lf 1433739)) (node (lf 11879686289) (lf 7969624018563054534664) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 8560036930209727168534) (lf 1728595) (lf 1728595)) (lf 1957999)) (node (node (lf 30238247673875) (lf 125353654517832) (lf 30238247673875) (lf 30238247673875)) (node (lf 102816283967642) (lf 7969786148149640167432) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101272277) (lf 7453340374375221149722) (lf 15101272277) (lf 15101272277)) (lf 210014640521278)) (node (node (lf 4228128799) (lf 125351037042712) (lf 4228128799) (lf 4228128799)) (node (lf 954875284410613892) (lf 8559964867118130970636) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 12986944728738600517664) (lf 8560145025396877279270) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3244331))) (node (node (node (lf 4899020805) (lf 3424633) (lf 4899020805) (lf 4899020805)) (node (lf 12550774955) (lf 1026940568519524424) (lf 12550774955) (lf 12550774955)) (node (lf 8707854107422429315212) (lf 8560036929110215540756) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7047274597) (lf 999913478834339920) (lf 7047274597) (lf 7047274597))) (node (node (lf 5435957257) (lf 837764098019508268) (lf 5435957257) (lf 5435957257)) (node (lf 1515669) (lf 8781316786604770230280) (lf 1515669) (lf 1515669)) (node (lf 102762974726248130400632900) (lf 8191210135125922136086) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 811091)) (node (node (lf 48929945346057) (lf 1008922874092453972) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819292319) (lf 7305793433487435923464) (lf 12819292319) (lf 12819292319)) (node (lf 122610245066907) (lf 7453232291282698944544) (lf 122610245066907) (lf 122610245066907)) (lf 3547567)) (node (node (lf 14966579351) (lf 954848888547246108) (lf 14966579351) (lf 14966579351)) (node (lf 1035941177349128326) (lf 6494001588452941152268) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 123709622460577) (lf 8560226090190170095654) (lf 123709622460577) (lf 123709622460577)) (lf 3277119)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342667) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6644097059) (lf 1026915280557473836) (lf 6644097059) (lf 6644097059)) (node (lf 57730333745161) (lf 7305793435686459179020) (lf 57730333745161) (lf 57730333745161)) (node (lf 1859779) (lf 7453340386469849055280) (lf 1859779) (lf 1859779))) (node (node (lf 42334217805837) (lf 9059893259) (lf 42334217805837) (lf 42334217805837)) (node (lf 1433647) (lf 8412724220483030745172) (lf 1433647) (lf 1433647)) (node (lf 14966972615) (lf 8560181044298291658772) (lf 14966972615) (lf 14966972615)) (node (lf 136355080093924) (lf 7969930296323065118788) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 5570256915) (lf 981884783653765174) (lf 5570256915) (lf 5570256915)) (node (lf 100617327796375) (lf 8559982879317617229832) (lf 100617327796375) (lf 100617327796375)) (node (lf 16577716441) (lf 8560289131788860375062) (lf 16577716441) (lf 16577716441)) (lf 16712130791)) (node (node (lf 8043618172539944263818) (lf 126452897808486) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 5033730115) (lf 8560226073697495678984) (lf 5033730115) (lf 5033730115)) (node (lf 14832853205) (lf 7969885240535582031904) (lf 14832853205) (lf 14832853205)) (lf 3195157))) (node (node (node (lf 7158066364012550996100) (lf 3342687) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 9150593966940080570422) (lf 1368103) (lf 1368103)) (node (lf 8043708269824413548682) (lf 7453160227091591118868) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61029942616135) (lf 8781560002974881234992) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 385041) (lf 116557292929048) (lf 385041) (lf 385041)) (node (lf 12819226795) (lf 909831586185822270) (lf 12819226795) (lf 12819226795)) (node (lf 101553310987325458780586000) (lf 828750302432985110) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584194661) (lf 8560289158177139441734) (lf 7584194661) (lf 7584194661))) (node (node (lf 83418980732527781374738436) (lf 112155286896647) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34638576050203) (lf 7674593206973476683784) (lf 34638576050203) (lf 34638576050203)) (node (lf 1777753) (lf 828755800259641370) (lf 1777753) (lf 1777753)) (lf 1153058410315186360)) (node (node (lf 88521223348365) (lf 1116978477548142616) (lf 88521223348365) (lf 88521223348365)) (node (lf 55530505183301) (lf 7674512144379207122956) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101321435) (lf 7305703377987562766374) (lf 15101321435) (lf 15101321435)) (lf 3440925))) (node (node (node (lf 13221666949) (lf 3408241) (lf 13221666949) (lf 13221666949)) (node (lf 7046750217) (lf 1008918473160097864) (lf 7046750217) (lf 7046750217)) (node (lf 112713566560397) (lf 828750302298767380) (lf 112713566560397) (lf 112713566560397)) (node (lf 135805726941351) (lf 1071964475802632260) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1695879) (lf 954848891969896476) (lf 1695879) (lf 1695879)) (node (lf 1499315) (lf 5903624711100845686792) (lf 1499315) (lf 1499315)) (node (lf 1745107) (lf 7453277321781414592534) (lf 1745107) (lf 1745107)) (lf 13503521126143398363182)) (node (node (lf 10256632912558071889926) (lf 9329049672) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 4094009373) (lf 891813890416492552) (lf 4094009373) (lf 4094009373)) (node (lf 1794139) (lf 7674728324857902694426) (lf 1794139) (lf 1794139)) (lf 2105569)) (node (node (lf 6375596059) (lf 954875276826345496) (lf 6375596059) (lf 6375596059)) (node (lf 1026937276964839556) (lf 7010456379322219577356) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 123710025212113) (lf 7969876236634862157862) (lf 123710025212113) (lf 123710025212113)) (lf 3457325))) (node (node (node (lf 4899151881) (lf 3539321) (lf 4899151881) (lf 4899151881)) (node (lf 1417261) (lf 1026943867054456904) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 7969786154746709934100) (lf 5436465223) (lf 5436465223)) (node (lf 8121032807) (lf 7305793463174249873470) (lf 8121032807) (lf 8121032807))) (node (node (lf 9731940489) (lf 94567328710700) (lf 9731940489) (lf 9731940489)) (node (lf 30239992635415) (lf 6493929528659879837704) (lf 30239992635415) (lf 30239992635415)) (node (lf 102762974726248130400518164) (lf 7969876227838769135638) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 2023635)) (node (node (lf 48930482233353) (lf 1117009264881107028) (lf 48930482233353) (lf 48930482233353)) (node (lf 12819308705) (lf 8191237149027105013768) (lf 12819308705) (lf 12819308705)) (node (lf 999920078253867162) (lf 7305703374689027883040) (lf 999920078253867162) (lf 999920078253867162)) (lf 3227913)) (node (node (lf 53328528777241) (lf 1035913683047874588) (lf 53328528777241) (lf 53328528777241)) (node (lf 40136939708425) (lf 8560036924712169029644) (lf 40136939708425) (lf 40136939708425)) (node (lf 8302034753247350751392) (lf 7453277332776530870314) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3178821)))) (node (node (node (node (lf 1335429) (lf 3178833) (lf 1335429) (lf 1335429)) (node (lf 1859747) (lf 954863182198407222) (lf 1859747) (lf 1859747)) (node (lf 1663051) (lf 7674737324360576057356) (lf 1663051) (lf 1663051)) (node (lf 107598678076773038304280644) (lf 7674728336952530599984) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 95118293082253) (lf 123154362793995) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449485359) (lf 9150621008329054142554) (lf 7449485359) (lf 7449485359)) (node (lf 44535523156041) (lf 8560226080294565445652) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040960171) (lf 8560262135479863541828) (lf 16040960171) (lf 16040960171))) (node (node (lf 14161191059) (lf 1026920779927552054) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 7231844327605877866504) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577667223) (lf 828750302701420570) (lf 16577667223) (lf 16577667223)) (lf 16577781943)) (node (node (lf 18143888236565) (lf 136348502524016) (lf 18143888236565) (lf 18143888236565)) (node (lf 13356277955) (lf 8560289124092278980616) (lf 13356277955) (lf 13356277955)) (node (lf 15101305037) (lf 7969903254934091546656) (lf 15101305037) (lf 15101305037)) (lf 3162391))) (node (node (node (lf 4630585349) (lf 3473761) (lf 4630585349) (lf 4630585349)) (node (lf 6912663591) (lf 981886979388538938) (lf 6912663591) (lf 6912663591)) (node (lf 42336231399437) (lf 8559964871516177481748) (lf 42336231399437) (lf 42336231399437)) (node (lf 108203214782563847118798886) (lf 882809992917844030) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 647215) (lf 123154362794008) (lf 647215) (lf 647215)) (node (lf 16040583343) (lf 5903588682303826657288) (lf 16040583343) (lf 16040583343)) (node (lf 123709085573325) (lf 7969714098252183502870) (lf 123709085573325) (lf 123709085573325)) (node (lf 7315693613) (lf 8191327257303536304202) (lf 7315693613) (lf 7315693613))) (node (node (lf 10537312403) (lf 116557292929096) (lf 10537312403) (lf 10537312403)) (node (lf 11584825526706189451290) (lf 7305676339897124077576) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 66526426865737) (lf 7305703371390492999706) (lf 66526426865737) (lf 66526426865737)) (lf 1711431637323710524)) (node (node (lf 720662262378037388) (lf 100060390408216) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 97926681079912863791333380) (lf 8781316788803793485836) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14967070879) (lf 882806693175001126) (lf 14967070879) (lf 14967070879)) (lf 3244321))) (node (node (node (lf 188423) (lf 3506545) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 1117004865827602504) (lf 1400875) (lf 1400875)) (node (lf 121510062301325) (lf 7453205263087864905748) (lf 121510062301325) (lf 121510062301325)) (node (lf 9076870068535266394278) (lf 999907981276201030) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7600842271574581133446) (lf 1008892087766876188) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550856883) (lf 7010429355525432049672) (lf 12550856883) (lf 12550856883)) (node (lf 1794259) (lf 882806692101259286) (lf 1794259) (lf 1794259)) (lf 62129856913489)) (node (node (lf 12282159251) (lf 981896878281670732) (lf 12282159251) (lf 12282159251)) (node (lf 4228341815) (lf 999900281473581064) (lf 4228341815) (lf 4228341815)) (node (lf 52232909840411) (lf 7969903251635556663322) (lf 52232909840411) (lf 52232909840411)) (lf 3227907)) (node (node (lf 10805829787) (lf 1117009263874179096) (lf 10805829787) (lf 10805829787)) (node (lf 56630151028807) (lf 7969687071156861091852) (lf 56630151028807) (lf 56630151028807)) (node (lf 123710025179297) (lf 7674737338654227218470) (lf 123710025179297) (lf 123710025179297)) (lf 3522871))) (node (node (node (lf 79174032212100) (lf 3391869) (lf 79174032212100) (lf 79174032212100)) (node (lf 11068532865973856059404) (lf 1035953265466703944) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 6375989323) (lf 909828289731313684) (lf 6375989323) (lf 6375989323)) (node (lf 7584161893) (lf 7674737351848366751806) (lf 7584161893) (lf 7584161893))) (node (node (lf 10805715081) (lf 1008900883591462956) (lf 10805715081) (lf 10805715081)) (node (lf 11437512784544503578662) (lf 7453160220494521352200) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 121510599237781) (lf 7674737329858134196246) (lf 121510599237781) (lf 121510599237781)) (lf 1728691)) (node (node (lf 50031738740763) (lf 119856096477274) (lf 50031738740763) (lf 50031738740763)) (node (lf 17248542881) (lf 7674737322161552801800) (lf 17248542881) (lf 17248542881)) (node (lf 1810525) (lf 891813892027105312) (lf 1810525) (lf 1810525)) (lf 3195149)) (node (node (lf 10625756950164884652048) (lf 9150620974244193681436) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 57730333745223) (lf 7305703363693911605260) (lf 57730333745223) (lf 57730333745223)) (node (lf 9445746396616225063072) (lf 972878685991010346) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3227975))))))
set_option maxRecDepth 524288 in
private def p31076 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40aa825c439098d41267f78200a08f0e6421350458e063b72821c1090ffd41063fe880f90f6203a3ffc091055a037a3c4c0c10f121e3443c88690ee61ffc03c800707c140fe77a81c2a07b01a415780dea06b07540439034a077032c81cc0dd05a140de060878d10d21ffc31d83e6a06b044c17c8f8ca06709ac0088180a063186c11a502f80760272815c47500ba0e64815502d80ba40ae1fe83e2a05317bc26547938f260302813c27705a140962808554a04701740b58154a043031c80fc0d905a1404e06380cd202540761798248a0371ddc4104ff182d63fc280cc7890181405e0a3850a90c7220443186f2a02b0cdc1b2479f80ba01e43b988790f3e0552809c45d0159404602e803f081e01e27b5c0d901a63daa807c5c90979403602e816b02b11fbe42887eea0170a341684f7381823dcc10050098226074c044833705f206047fc90079f261eba3aec01701821d743ad5005906a1f4a800c1d5010e40023fcc8690ff1400e08c8f76900b1fcc402500186ca06047ffc7f1106a1eca7d2cfa501813ff63c580c08ecb0cdc060876503011dd601e805d01d6067c03c877502693e2610c8f889ff71ddc3c04ff98226054a132c33704c93f760348fdc9fef02241324ff59fb6096c3e488729fb71c0c7ed4ff3911e1f8e44087e29fe3017407581cd03f2054c7f7cf930f7d3fb642887d09fd7019402480fe9fa701947e94fe984ce3f9e04c8fe58fa620d43c24fe3811a03ec1468fac8ed31da44114fe1855e09227efc73f10da220443f47c990ba1f22394c70309a2150c2c187288edb1db44144fdd855e3daa7edc70b0e4d3f6614681c69faf223c417c881105d3f567c987ce90df21c443747918f220302412c88110493f4e0808f969fa3153c2834fcf84160e3a7e6c66d1dc93f2e16a835f06793dc607c8f708f2f00c400e82348eeb1e5c43d87749f93123c06f4fc7893617027d1c0f71f453dde03381ed1eed3f1617781c08f8b0cac1b946d580c21e3c3e280c10daa09127e1c2671f8303043ae87cc8f9721e43e54fbf8d36197a7dec04b1e6d3eee2ed85309f73084c31d82448f8721a43e1477790d21dda7dbc05f02a901ee07b807a9f6b05ac0fc4f8d80be3e323f0c88d0fc13ece06d83728eff21ec3bf4ee78de61cfc77388609f63222c3a74faf8e063d6c445c73f1dce222a7d6c05101553eae43d87cc9f53082c1c84fa783960684060809b1f4b1e2443c877c9f47023402380aa9f4320143b4c0c10ed21e4a7cfc78d01813e7643487fe9f370e641f34f9980963c027cbc04900f53e56049848901bd3e467c880c09f1f3e3c0604f9390d21e8a7c8c7a310d21e327c7c78f1e4a054a7c6c0c10f1a1d863b087a302b53dc604681b71ee13e2e43c879e9f07017c7c14f89857601a418582489f0f21443d84f8583a6054a409c87b0f591fee43c87fa8ecb1eb43aec87b0f1500260c187ad0f621d743b2878b1026030400484229ee73dcc3dd4197811e065a7c1c1131f0303043c687610f4605527bfc11902c51e963d288510f893df63cf88790ee53dee0fc8f79826a1ef43e3c87b0f2d1d9e3b387c69eef0c340b14f7581f60b420cdc08f0242066a7b9c8790f113dc602780aa9edf03241b94f6d80d20aec7b5c2190491224e03482bb0432092a42dc8930dce1dae3b5885a9ed31c2c3a68ed90e493d9e026807c81ff03fc03d4f65811e066a76ec70b1db91f7e2d185048edf1dbc3ef4f638aa21ce27b0c223044a1c02050c5a701411ca627888290e521db63b688749ebf16340fb85ce9ebb1c3433a87248ee321ac3b8888b1eb71c2c3a74f5985ae0bc27abc71b0eaa0cbc39c4f559e2e00da7a9c21b00a208d27a8c4d70aa23d2a7a7c7130e9d3d3626b85a51e97051c28347db911a1f6a7a4c7030e5121962cc8746904f219437947b78f6e21c4413482d911a20b27a3c20b0bfd028610480a103853d1615b82749e87168c36483c708cd20f636285990862119a266c5cd10de21c441e44c38986032c2664f418c661d142824f3f803a00cc1e74f3d843a3cee10d834e9e73149c290812a9e6f01940404f358e86167c10781e3071517ce1d385f29e673ccc5c983fb17013cce7958b9707fe2dfa798c7530d353cbe06380cb0b811fa643c87e89e5b032c06d820e9e5710441fc8b849e5301ac38e83ee9e4f2004792c8510f493c8e1f78f218c8619343804f1f81a2035c01b4f1d8d6e3c6e38286231e331cfc424887111053c5e10e821f0e0114b638e852d00d612441f74f158e661552789c49b01bd3c462cf846c9e1f1bd437d852e9e1b03fc7804f0b8232052a784c6cd0e8d3c1e2f18f05891a132a781c065020201fa780c06500fd3bfe15986dc8be7024c24884368a6714cc37b852c8bd717cc2f587469dfb17842eb87468bb3079410787570bb21d1a77dc52f0a5a1c7477c4ef181260e847784ef989163bde035839f07dd3bd60f285e31de712342e0407d80ca040c03e4ef18896122421b4eef89c2138c776c233045a00da775c70f0a921ca2774c5a70e8d3b9e446887c9dcb1c0c39386211dc721b4423c881108d1f5e39f87d710ba2212770c6cd1dbf167c3a34edd8e4e3b6e3a68ed990d63b5e446888a9dab04a40ca4ed38df61bdc331865d057a0922768c7030e1e1ca2767c4db09ba00da221c6b90b16110a392c7030e49) (ReplayFast.packedGroup 6 0x221439f47e791061cfa379c8670de51d8e43086f286b31f9c1ac40178ec6005a3afc75f002d1d6e3ad80168eb31d6400b4f85866e075415183649ec7044c02f8f848fbf072c3ef4f5180d23f827a2c5a51ea13c1e38c8f629dab02447a247d3820e3c1a21bc093086d02ce04680b2815f0234057424980d20922128c06904a10936034824c849701a4125424f80d2093a13ac09104e90fbe03583ee82c7019c0b140ad811a02b2055c08d015502c604680b08333023c76a4195811e06520c9c08f0325055604781988103040c7cc404782aa02046e68e171a9e380c14d808704263f9c6c580f1008e304c13c81a104ce1f4c41a8785013200e401d8f3716cd011e70b8047211d3f9e70182131a9e021c70b829b1efe32147f38c1301ce09e402081a31fd13f9e060909081ff1b243a340c180ce03fa040c155010203047f38d411b7237dc600808703aa0a9c19b821304d61f4c41a87b3211a383c84990129fcf42a48558fe7212a084c129908b853a2c8c8458aca9fcf021c14e8db1166a35bc5fa833701da068401d82791fcd42a63d890a92157428c69950a99efe078414e806703aa0cdc8308163053a084c0868fff04a6419e57281a3159541860448bf518d609e408881a304d23fb40c04f7f83c21f360338f7e818305540608d411b7237dc04381d5066e0a9c109826b0fa620d43d98e0f0f9a404e6bc902f0fbf021c088819f03011f3603381e102c600740868ff88183020406087b1a12a36c23d6c617006d1e2e22e84c6818302040aa87b10f5a428c109806101120a74033833704d61f343e9887b106a1e2c3d990a920c204640b1825303de031c08c804f03aa0a740468b23171a03c483380c11712120c2d98b7d030a1474291819d029602b480987dea1530a7410981111ffe067c1298b22a0c3094c57247ad81120a740338b351a6635bc07681d5066e429c635811902c6031c0f78de9215221ec3d687cd04d63eb40089060a15301743c587bd0182120c2d88ddd040214740bb8de6a14f05c40cf90a580f607e23d8c08102aa1ec410981e1053a019c0b1801d021a3fe4851c2531629428623085eaa13f0e143a386c904693fe607c808d1ffe06747fc47b18102055459a8d3303c2019c0b1810d003a00c419b81d501f2022414e808d04b237ac84d819d03021ec442887d104d209dc05782350d92189c358509b81f202347fcc0ad01563fe41074edf8eae3b7a849c06703c2058a846c087021a04640c081a318e502060aa806700960202845c0e704f2068480a5081821a04647ff9033a06606840cf8bb4a0672fac0d18c5ea02b022419b826b0fa620d43c28fff000602627ffc08903aa0cdc845818080f702243e087bd10a221ec3e887ad2065011e023806700f53f9e7f382689ff31d5c77041559f7a05523f6c0391e6d03fe02380fe8f5f075403082f91ff105560aa90928f4718bc1e844a3810e42320aac4a31ffe36e46d88b351a66332c044833703aa044c3f690770f5e061c0c08155213a35ba0aac19d00ba022414e80f91f5a1f3c43487a3202a37a484d8154a02b1f3443d878b21013eb6044808d04d209dc7d647af82260754076833701120a743d787ad0f6221a443d88510f321ef43e8826b04d2001413b90151ade05ac0fc909d833e41fe1778c6aa02b014404680f91ee202ac635819d02ce04d23f6c11303aa03b419b8089053a41fc0c38181033a42646f487ed02d635bc07c909a8fdb075402e829d1ff21e8c43487ed2029426e0b787611bcd42662d98f8ca0ff017404487af0f6221a442887a30fa23fe4134816b02ce09dc6b78f7118d53ffe83f8ffea12f021c0ce81b70302044461b4fffa12e3ffa817c2ef18e532b62f887468ec307942ef820e8947424c65685570ec241fc6dc8db1166a34cc5fa829d01120cdc02e80ed03aa00ec13c82690f9a1f4c43d88350f161f643c280c1205e02640d08d6f210237a414e82cb09463bd46f2508181da017414e85b301811d868409093010e075484b8db91b622cd46658bf5053a0cdc02e811304f21d84134509783aa021c03082a7212e37dc66b83370426044c13587618ec21f3a84bc2a700c207540439095066e084c13587cf10d21e8c1298aff0226056a84ac2531681424e6e690919c2e423e1298b66995b32b4840cd331fff2c541298d40995b32b404381d52102075404382a71ffe37dc66b83370426044c846c18721173fb41354fff854e094c7ff5089854e170423990349fff07540438b4115fe0cdc80a81131ffe061a843c5c1210b137c2bd50838d8e0a52656d0831a660be46565083810e075483f90819b7236c46658bf5053a0cdc0898279030e09a47f6cfed0f6141fe17c8cd704a62bfa3f8c8350fe141f63a1838aa0f7383c83cc25316b141de6e1907585f2338a40bc7f3102d41ce3be87ab90f21eaa838c10f02ca054a837c08f03d64162836c105055e0b42835c1e101bd41a610c82349f833f04135506781ea11e4060478f8f1e0302786c0471e194196023806500f5418e0258f0ca0c306740c0505f80963c0a82ec0471e0540260309008a0b7042424580dea0b3042480ec48d01bd3e967d2809c8f3721443cd478d80ba030402e878d10d21e8c80e8152a0af0ff425cc6e1097141562ef8530a0a70d7c4e1505181123e32827c7fb0ee5413602e808b1f42)) (q (ReplayFast.packedGroup 6 0x40ba70ecf8b1f6d193620483fd082638747138e310c5e1ccc34b90230c86193427c82e90e013ee679280169bd703e47dc47c58c5e1ec6399869a82e741943d89065008e424403082130f8a094c12a8b15171e1f7c83d82ef02e506f607e81bd08be02b20b9c0f1162a072c028829901122b946f5817302ca2e2c57f8f770062049409185190a3e14743808b8d16fa189c24190ab046937ae14c8b1515ca067c078805101fa41846f58266a16b1f8443350b38c6a1a626f5c277015602bc22f81c08f8b42441099065008e37ac06480c701f2094c58a8b230f8a42c61778ae48f8b072c14c819f02223fb419987c4a15f0e7c1e74deba122084c030829901124194046804704a6095458a8b89171e01443ef81cb01ea37ac40687910f7640141338277015602bc0ce81ff0b86172c2e48b8b171a1ccc2aa8f4309ae145c856cf17046942ae13b8fc29fdf3fbc7db50a99f6e3e2c3ca5091859634ca846c2bf0db937ae239847908ee11ec5c68b7d172207c40358dea9ef33de40fd508b9f6e401c0c15061839641843e847df8596084c14c804721161f7c5f58d8104f2039c13390050f0a0bbc84647df84a6084c3ef82992156099c8028785212203d407390a901022b2a848d063212142ae13c9063159542a68318b88a117094c845907b86ee3c3483d50a785b20d3a850c2ef18153fb60c08fed04d5415e82b8162a13b0bbc5ac509b88ee365284cc39507c5425623080aea11b2fac819908d18bd42465659067211a2b92847c6031dc942360208098a117419459150718d8a1d1a82bc12305e13e9e3648ee89bd70afc06f42cb808e0b2c6b78fbd166a370c6f5817120ad37ae7de8b3504b237ac07882991f4d411e31783d29f4f370c83f90711f4d40d63ca81349f4f00f40888dc300ba072c044903519963ddc019812502461dd48238de70a321ccc28e8de9211a3e9c6ee504780ba411c84584731019422e2008f231bb9411e01e87730f2a1eec8458078a06b00f40888dc303961dd48238de70e6640d4846c7950f7604dc0fd84e90b861552823c03d0222072c82387950f76422e09b853903f541c684e8dc2a0c31f040fc505b905a16b42b1505798d605ac8018ccaa09b0e7c1e85047822640d67c5885ca05b104c20a83fd1bce37ac6ee85010c5e408e1cf83d2a03312940fd4fe981323f941334fa7890620327cdc6b91dcd385e083820e874b0e941d187009ac701441498465015d0b2e02383771b85011e02382f31f360b2c70b8d411bee1fae151833703aa084c7d3826a8fbf3fac177907a8fb3068c19342cb9f360b2c7de909485973fa47cd829b0fbe018402382f30112084c3f587cf1f5640143e187d9048a094c31a90191a9e349c5ee8b1501ca073c13c82cb0f221b4c2398d630dba03247cc50199f36084c3ef82531fd23ef48458b668fd7099c3f5827917b93fa67cd8fe9202b094c8318b40a027041c262500f903a21fa800c2ef18e13fa67cd87df008e0bcc7ff821305361fac3e887ef04a63e147f44fffa0c6428a7f4d06316cd1fae1358267066e09e460947df9f36011c3f58e171a8237dc1518337042609ac3e88f871c1e3fa46bc87df205d3d8e0b58f629fd30bcc6fb82131c2e0a8c6a080511fd207847d68c7302223fe27f4c1d51bee0cdc151821304d61f3c7c98cd71fcf044c0ad47eba0ca3e6c3f590949fc31ccc34c4fb9899642842634fad809e06dc84d47eb9f364194023908f04260a6c1798253162a0cdc7c2826b1f561faa193c11111110c7e18f86f9064d3e6e6998dcd1b6236e419b82a303aa3e6c7dc90609f3734cc6e68db105460cdc6dc804705e6419459a80ed1f5a35bc7cd8c6b1f730bbc6e14fad9a66075419b8fad1f7206dc6354fb99a660cdc0ea8fad033a0a8c08890009f5b03e41518fad1f4f1f443f783648f1b01a43c64fa583ba42627cdc1cb214d002604580089f2f0a8c80a4f35810a3e9236ac2a90da93cce0728fa69e4701ac7914f2b81ea415a446c47d209914b6296852e91130a8c7ff426581120992443c479201d2216045904691070a9c81a488180c63ee243ec47f1f351dd6088877490f719a479948798b4e3cd2438c1cd20e101fe035807e90d301ac82d485d839a408a42ac4772059214e2098f2a80f3017403c4181810e060204ec0850139099e04482668307021c0c14187810e061a1f1c06307c502660428098884b022c21243e180c60f821f3c06307cd0f9603183e4830b021c0c2424580c209120adc05f02b5055e02f815682b3017c0ac415380be054a211c08b0845026e042809a888712bc22144f38e0e13ca27bc70709ed13d638384f489e31c1c278426b811209aa213c08b084d1c9e38187268e571c0c39544ef8e0e13ba134c08904d1188e38286228c3f1c1430f46218e0a1882426c0671f2d209e43888268fbb21c43ee484990e22122421c88110f9206644088188fab22043ea475f90d21d7a3ccc8690f31203643c90188eb321e43ac47f590f220323f2c7f50fc91ee63fa87b89083210c4204829908620a240ec8431039202e421880a906f2174426481b90ba206a404c85d10111d8e44687628fe71fcc42a48358fe620da411c7f310450d6641a835890a320d4429483390a220ca3e0c8510f811d6e43d875a8e7f222439f487f910e1cfa43ec87f0e7d219e43e873e90c3) (ReplayFast.packedGroup 6 0x11ec23b83931d1239f480cc64907dd3fa680d82a104260224030833704d61f3c3e88fab0eee3e1c3e08ffd022e38dc001811100f23fa41778d812032398a7f4cc5f2032326208bc11720650b2e02382cb03aa406c1c08e42859701245fa804705963fa47218c130702362c80a81a1205f00ec0888f7a9fd3011c5fa804905960a84109808900c20cdc13587cf0fa23eac80287771f0e1f047fe878508e63fa481781171c6e000c03c82ef1816360404d81fb087212ac2e184c51cc5045e1778117181540be8198e370006044403c8bb518be026c0fd84390956170c2628c989fd32fd41508213066e09ac3e887ef008e0b2c8178fc587021f663ec8c0a85970b2c7218deb9fc60a3402880af0b4e0e047e242cb8542084c0448061066e09ac3e787d11f563e4c7c387c10fde3ff43d790771bd63fa471b8185021a0cdc1658f850b660bcc6d0907983de058a6f5c06708e602340f080df05663f8c0ce8e37022206dc2398c9d08f637ac64c5077866e3f8c0ce909703f232f2835c72f0d35419e36286b08fb31f6463f505b9fc60a3402880af0b4e3f1280ac2ef190901260239015009140b61ba8d46a02b417c7cbc37516b13c368138266955f007478047cba1363672250c60b0c65045e0d08d8080932fd41508213011201840238049020203ec0828109162a2d9c5918acb20362e2419b81a100f63fb413587cb03f6000c7d5877d1ffa128404d4049808e012482f8b1480932fd415082130112018402380491e1a406c804905f155e2d9c591833711123e5c3e5807b04d6000c08b827b04fa1df40fd87d11f56026c2c58f871ffa219c82d8184a01302541508213034240cc5918d8b066e09ac3e78f930f5e213465e4f0d8542084c8318b67066e1f6480a826a9c670acc1684db1812a0a8410981a30b5a2d9c8338b91866e09ac83c87d08b5b16b47f58c848b5b0a84109833704d61f443f78381205e31fa024cbf50542084c0448061008e0124786901b1b622d9c5658b23066e4024046807b04d62bfc0fd87d11f56019c7c38ffd030a11cc2d68b8d03de149c06f8b7d056612145c84db197ea084c7198db09e1b01245fa82a10426011c7868b67066e22241358111202b1f4483c8ae49e1b01245fa82131e1a36c66098889201204445e5884d176922be72182131112044463f4049808e2fd415082130112018402488af203636c45b38acb066e02346e9826b05221f3c7d58f931ffa1ebc2398aff00ce037c0f78b8d090e37dc5c84db18542084c82e9015182522be0248bf50542084c0448061115e2d9c565833703aa023413587cf1f563e4c7fe87af08e62bfc033906a915f2fd41508213011201840328f0d18260cdc0ea826b0f9e3eac7c98ffd0f5e11cc5e581e101be0d344574049833a011c1598db100922b2c8168dd2809341dc81980491e0141de159819d1f4640b614886aea03707540e58d8aa02b40cc19b884d04d62f2c761c7cf1bcb3e4c3d74dd3833a3e8c0558b23009e067c5724db1808e0b341c08c0b1f462d625fac047202a38d459a8ec317ea038c6d88d331b9a0a8c19b90771ba60b2c6b74dd39c6a2cd46d88dcd05463b0c5fa80e320ee00ec69987cb0ee601e43be809b203631ac6e98de50872075402e8087008e40b4239878f20f31fbc817502d820a131a6e9c055081240b46e950779a663b0c5fa8047034235bc830c3811b8540be1c08f8505e63dfc83b4ec3808e3b0c80ac3751b853b0e80a8db11a6637347618d331b62373480a8dc320fe406e08887cb206940560238fe9833a3f8a1bec37d0e8d3c4e2d187469d87000c00288888f970cdc15187ab0f9638dc008826a9c6f0cdc0ea81809c6b417c0234e33a0ba011a718c36b01bd387614786b10dfa0bc2707c2b103e241625a5c1f1169537de36e8db98c221ac2165c1cb2149011e02382cb1c1d35e60fd809b1a831dfc3de42cb808e0b2c6fd4cd7874a0f4a600c49b21192d2e15f8f128fbf182c358479f8f321e021edc7c7026d0b2e0238d470596084c14d83db04f2011c3ef81a11c3a1fb401c8f3716b1193680d84b687b7011c60582cb008e419483c41739d86121c75f4047808e05cc3268db91a8237dc60083771af23ef45a5902f0542084c0d0803b0f3e03940e5808700c2044412b8e35206a3e2c3ac880d10ba335c23983930f3e1dd47bb83db024a048c7918e2698e73e4c7db47ed8076038c7f4464d82e6011c165864d0fda428c14d8d3917ba084c6398e33189931ce07881a5008231ca3f6c2530fda3ef45a04e2f8882026a3f6ce2f1c6e00e43f68f371c611fb671b81650fda42c271bc213053638745658e3717963ddc7ffc01d1e6d38de14d82131c3a05945da8e3380923cda717c29b042638cc3f68e2e9c6738747de8aca9c632b2c57f804120062b92717c0f1159609e40d0906104cd387607881a118e709e47f4464d859619347ff8d268c9b0b2c3ef90151ae50b2e69982cb1b6105ce023808d20ca05cc6dc8d411bee2d2c03082a1010e0ddc6bc81cb01d61e7c3268e2f01fa38c470e8cd700ce07b48018c730222067c81a880d08e6037c15f8e37090e121471985271c4d38760e581130f3e0bbc639819f1c3a40d23cfc17102d631cc8018cd68c9b03ac0e5879f19ae400c63982571c6a014432687748f3f044c12b8e3500a219343cf8e31807a))) (q (q (ReplayFast.packedGroup 6 0x362a18ad01b0fda0c5419ac17702d634242ed848d02121704843859909910c5610982a1066e32f4089816f0946367c2ab85db21110b2e165831503da1d9218ac2cb030a0a84109806101121f3c3b281192006058c7338d811cc62ad44448315063a144c0e884790b92147438087911f3e20343c78e590c0240147ce881f10660ff41f2863d07c209ac2da8887096e0e6c19c83350ab23e6a3e7c2cb030a1f3c55bd0030a3222266c081771cc91f3e16587658b5a05ac1ba8ce285970614150821300c2022480d82cb01b2031c3e781ef0eca3a0474284790fa31e448028f0c8ecb084c030807b0eca05dc3e8851d104f209c23c84831d45209e75d84771d4d1f4675c84791d7d1f3e0c282cb2036084c03087ed03e601ec3e887cb84260a8419b826b0f9e3e4c65e811305f2056a165d01b0542084c030808905820b2c08c816305e61c843e587eb1d02362c55b8e8502ee11e42e48e431d061e44406878f0612144c28e8767200a207c41987011cfa091413585b50c020ff4440863d0c720ce42ae8827097a12dc42c86b90dcd1f2e80d85190a4e1f2c03d8d8b02ee3a0a3e5c7cb02ee3ae423b8ea48597406c150821300c202243f6833700f62224165811302d60be42518fa51b41222610987ed2036018403d88890fa305dc0b58d091a0e11dc3e848899b3a32f423b816f1b2a14546cf47ed9b1605ac67647d18a2a33f20c2c2a1042601840c247659b3a11e46d04185962a2b2c1ba901b11121d9419b807b0fde09ac06c81ef0fa23e1c57f84730212406c64d87ed0b6606146fb86c70d8a06740589032962b31fc0b88d808ecb2b2c80d8889066e01ec3f781ef0eca2bfe0888171094616cc6d047658eca3262444cc8502e2362a3f7c067066e01ec13584730fa21fbc7c282f302c600ac00e810d2102222407d819d01be0b340554acb959632f40b88c369597059c0b58c5e8fb3011c7448047022e1f64150821306f60e045c88e42909b02340e247ed990a327464d81d5090e01ea3ecc37b0702084c72187d90702390c10982a1066e09ac3e887ef03aa0d94179907518fe07840b18111003a3fe23b2c47919350b2e68384791a1506f608b8213008e06f471a8b15213a0b2a2e3c5a50e8d0c9e17c8f8485970b2c7cb832683fb044c17c8fa5094506f60de8feb213906f6023838116b2011c1c08d47008e045c1c0906506f6355208bc049008e34cc71a8b3500ba06f46b780eb02e205dc0b58dc318d6379c66590030a3237346f48117090614746ee41bb87560ea438041179ade072c03d8011037606747f18116837b418402341bb81120a8c3b2407b81120a8c19b8fc08093011c02480e100f607f45a080eb01de038c6b98e0517f63f8c02881bd037507f603d8049008e418c6b980e520ba2fea03dc049008e01ec07181fd202a2f720fec04900f6038c0758bf5008e07f45f590a10b8e0dec60945c784263f120fec04900f603ac02381fd0fda0a347b841fd809201ec02385c703f91fb66a78d808b8f03ac3f645ad86ea36020fecbf50426012405a80b7008e353c7218c7f066e04447f1819d1fd906ee0dd83870e8d030624583ee80f70124023807b162a41745ee80e520c6349a03dc049008e030403d41bd85224252060c0c106ea0dec60580e51b0103068328f9680f7012402380c10b5a01ec7e98acb01ca2c8a03dc5ad037a03045fa8049017202d405b804720ba2c8c1098b67066e09ac3e887ef0f9e3e74444801300f62bfc08c8f8505e608fc0b181ef171a0f9c5be851d1716171c0fe45ad8182011c1c08feb16b106f6060812d17ea012407080470b5a40240de8fd3159506f60238bf50092030409685ad037a2d6405b80e1025a16b4804819d109a31c20dec0e11ba60a440278fd3164603cc5c481bd115f0e0c3a345ad8b5a0e045ac40c197ea084c02480b7008e030419388af20ba34e40888889182603946c54d3998be03945da48af97ea011c02480b7018234e44574d559c86084c3ec4d398702011a193cb67064e2b92060c0c12066417416540c1833a36c41c08c71181603045ac4c71842631c457fc21316ce2bfc19b87af1faa09aa638cc0b1f4609dc13387cf1c86379467142cb95ca067c5914049808e012416583751bf50b2e0248dfb0092380c165804705de34e40ea8d391a9e2fec63881a3070240bc6b94d4f81f637aa3decc730f010b2e023804920be2d02024cbf5008e012416587bd20591fb61ba837b1b011ef615082130112018424f825706ea302c734803b0f7a032c08281091b02398c0d08ffb0fda393413b80590c5e08d401a8d4f1e6610e41e84d4f88f611dc73590191cb11ef6158837b1b02068481387ec893f03ec158900a8597011c1658d4f093e073c7448d26893f0124165804717ea40545ee803b04ae35846a38e891a4e127c08487bd1aba104c2048d5f0f8a3552626c62f0d35127e6938d4717ba00ec24f87bd80f21de43e0903503f1127e6a382ef1a4e2f7401d82a10112018462681a503f21ef43dd877f101a026c2398439093e131c6ae5035834a3fa280ac0fb1d12416c6a34fe985de3132744c3811a8d3a1e1af826a859701245fa80470596032c07d81050212406c7f48c131b163a0410982a100c2390c12b8e871d1240527fdc03b0812110403c8ffb01353a260d0803b0112044481a880d0eb2) (ReplayFast.packedGroup 6 0x2c3e493890506be2c3a559cab305f230a465281a517812c3e061808d0036024404788cb21060dd41c08ca91e0234840b58b0e8c8319043804ab3811a023c68d8c43034a2f4219fc091011e0cfc55990b4988b0234048808f17a634740d28c44a0ff0d7c48b507b9bee1aba445c88b0e9940be03d896298b3024c47e81fd12012f9603d823497af02340478be517ad21de387887697cb40bc62c81a317c92f5e5eb8d2090ef0c047a4876f8ede21da3acc2130eb141de0be90b50679416e04980910d7e416a83ac4cb08d93ebe2d5835f1f5d41862d78564a0bb024c0479084a0b701ec48f504f92d614ec4bd4e47922a14ec48d4dff8122023c6a58dff066e391a81ac6cf0d5d40ce01580cd02c540c606780c305a1311e6a784ee97d71c0c5f54bd7988e06945eb502f833e06845d7502d83462fb2813c2b50442092a808d01120373df40a95019855e4022114c053015d089e11382290e01405641d85cea017022414c8790a0130864125500388fa0e641f39041084d400624083990c760f9a7fdc63b07c93fe62cc8d9c9fdb022c23f880c9fd70a9c0ee8f9e9fd3039c0788abe9fcb07a41a281929fab1c443a64fd3820a3f460f180de9ae7167c6b94fc5820a079406f4fc18916131a3fbc2ad1f8102763fb877d088202741df827720613f061418fa5843609d27d1c6b71b613e6e33d86231dc61c9a7cbc4e10a4a0eac3804ebb80ce3aea64dc4df19353d2e2d0854f09ae3d2a7c8c2b701be023c1a74f8187760ed44a64f718dce3c9e3b588728fbf1f7c1f04f0d977205bc5d04ed98d661b1421b4ec58d8a131a75fc253174d3aee03585329d73041c07c8bb69d570ff41f244238abe108a751c27901323f947fb4e898f06026a742c0ef08ea399215bc091056e037a741c5f31d031b143564e7d9de22ed2735c2bb0491399e08781131745399602f8f809cb3016401b4e43859e1b3405182949c6b121431b83e29b2b12446ca4c3d987630f428a8c349c0b07347c881589c07153c1e74dfb852237ae07d80ae9bd30d7c7688ed90e9d379e2d380a9038d379615883729b87370c1c84dd389363bfa6e6ced70e95370e70785fe9b63180c3104da58b3a1d1a6d0c59d16cd367e2ce85049b3b137c2bb47b78f6e06ba6cac3a707dd362e19887398e321ce26c0c6c70e8d35ce22a874687af1d5483843cd879a00841eb4d6f8eaa1d1a6b0c76b0dd1357e07e80ae9abb014c22b8d5587420f3a6a7c82910fd351e2cb84d90a0d34e621881fc9a672094423861f0dde13ba693c4d71fa1343e26c850a9a170f1c2854d098e4214d2683c4d70a110e8e37d863300b20e8c1e74cfd89ae141a677c26f069d338e33d87269997182c3554cbd8eae082c1c64caf8b3210c42ba4c9d9076173264dc18f0aed32163858f4898ff21bc27886ed1e9131c60a2850a8c1f183c306803698d714ec27884ef025a0ec40e3847103ea12742e94c5f89b215d25acc58316b130de4378ed098271b0c3a34c038d6a1d1a5fac26f0d592fae7ef8724979709bc5c8c2d906912e364378f4896cf1d5c3a34b5989a2159a5a0c08b09022032050c5a70142037c04681c2966b16642bd41f983f2350404c4b2380a602b258acb2303a62c52591cb231952076c6a84b2383b207540ee8cae962b075c0ea8cee95ff03bc07180ed18052b2e0f2810720392ade02f887d1e4e056a55ac04100be039452688711f161df2526c1a50131222614e8364910f184435547ef853a1e443f883648fdb16840e347eb807e0fdc1f187dfa09e01e23ecc7d11c56103470d47d187ee100471047cf8b2a167c0ca801d015916f62de84df0ae91f2e0f3812103251e16366846e8ecb15bc0cc45fd8196184484645f78dbe18dc36b45ad8bfa1d0c2fb4335824e0b640c9431583ce058a165c1d905f2054a0fec4df0b2a16dc2ba41f38236077c0d88192830b08d416d82f0813b03a40218441013901ee36187de8093064c0cb81290ae9011e023804900f6417c5a081851ae605c48008dfa837b0b4406e84c6830b0e046fd407b809201ec03881bc822f17b43a3407b809206f43ec807b1a4e351c0b88fe880f71f640de81170542084c03080890092011c0c282cb021201ec15881f30eca400c7338d81111214740e88e5909061f420f9cab703e20cd42d6407b808e012408b81bd0fb20b2c0c282a104260184044901b062a07f406c80db03e61f2c0bb807b1d063a143c28791200a099c13b817382120b4203dc2cb030a07f406c80db03e61f2c0bb901b0426018419b807b02e614743e787eb090e120c75547eb9d4e121476247cf8212036c06c8df706731b1c16841739d7e22240b984831d4a148c2be83388f97406c10980611b16368419b807b090636046ca85230afa14746d084871b4a0ce61c1834d0b6216cc6fb8a4d0e8a17e20fed01b042601840fe811902c60bcc19c81770f9601ec1778e428f971fac7418e850f0b14742418e7c83fb406c08482a1042601843f6833700f609ac23990050f0a07f40b58d0b090e120c6878cfd056621a404684c7179610e401d81a1013507f619b82a10426022465e81fd1b410c563ec901b008e012408b81bd05960424246831503de1fb43e5817702d634243d6c5db0995128e30c87ac862b406c150821300c20c5428c833902ee1fbc7414339a0360a8410980610fde)) (q (ReplayFast.packedGroup 6 0x5ee017801b0126024403d88a507aa232c046802b011e025c5ea817d02f615ec37f814b05e105ee04b859106a61c0c421886d10fe2074049809100f640cc0468083011e25fc4be83bb1da22fe45e3844918322f642a18261022611d4258817b1cc9230616a870f06a61c0c049808d0122023c35786b10d9e1bec300857b11821b0404b8bd510ce05f483f8ed70e992296049809100f60234017801b11491586049808d005e006c04888d90ac2235403d88a58d8a31122b0c3530b1e024c048807b11c20eec473867b1e39011e453802311961bcc452859f0b2a15fc3a282d50e1e0d4c38180470126024445c88d911b6134435886011dcd011e16a83530e1e1c0c0678093011a0244016808f00f61ac4300861104a2011c46086c1012e1f9c7738bd5109215844b5897f12fa19ec1dd861e918334844ae8ee709a2257a452c57f0e8a0b5438783530e06024c048896f114a16644bd84d100f61ac44c286010d7e3b9a452c8cb11be258404b896f01260234017801b012201ec4c283d50776301a379d091205e25bc48d82d50e1e1c0c4608543114a1d142bf85a70b3625844bd84d10126024403d86b1130a18041dd86f3119b20a427748a5a05e25bc460891b0e1e023404781c5025a4174394897a8047229c46588fd11ee229401148b98126024445c48a598520d4c38180930122424446d88a50b023bac436884311731afc45ac07b11c1008e46588f71206008c2bf85890b0241744b540238b860d4c01188b90a7622d245cc093012222e435f807b12e122d60fa83530e06024c04688cd1082174c24e8ed110da210c35a86c11a4202862d3846c8047170c1a980d1019e0334011808d011e06fc050812d116a1b0463f88b89207232c47b88d90b1214ec4814ab381a2033c04980910e8241ea481c3530e06024c048807b11c21afc61b48f78b860d4c381905b119e424472389150b1221fc414884111561624046808f11ee07d40e181bf0b36240a47bc589012602342e985cf0b562acc2d3859b1222245c26888f709dd2ace2c48093011a023c0e28579120704b468e891691fb232c47e8903122a30a448b817d033a170c06680c3011e2c3c455490391fa16342e188a706a61c0c46589030d7e1cfc42187e510da2acc7688bc3209e05f47e54bc38126023c26f8faf0af92ace46588a711fa1c0c2c6835312061afc421886d1dd61cfc3f282d518520d7c19e817d1179240e049809100f6170c06880cd011e25c4614897d0b8205f42d78d4c91fb163445383530e06024c048853b1fbe23f43878f4910da21ac4218ed70d6a1afc3578c5312031b3c3a648fda0b631fc09888aa91f7024c04889990c221acc367835f0e9923e6421886d0e5523361a9870310ea21fc768905a914f232c47688a711f62acc466859106aa0b5438788fd12021d5c5e1870f05aa23ec1aa859111fa23e44819096978724042c883550b3e300c62c48fd8e06024c048853b1e9221b442186b5120623e447e8be310c523f6049808f099e134459a88fc95671c3c817890115661344654859b11f92ace29d8589012602340478f4910da21d44128841178613c427781f5025a174c0e285a711f223de220843b1815229e4658c2911fa229c2d2859d119a05f45f248a7985223f404788a7156623340be8be50a9e352c2a588f697cb233445380cd0186023c4808b0f841e07dc68f4ab3811a023c84348cba0660cc44658b0f15662f9284bc3550b22316662c817d0e062f5a654c093011e133c268857b11f931161e9846e97af1cfc3f28fca9207024c04889029787023404781c3037e166c0968c2b11f9240e35e807b12052ace6548bd7156608c448f86b7212e233c1aa8bc30b22161c48a8c29122d2f0e3858c44956732a45eb80cf005a09241c083750462425c363870f012602441778bc310da211c55988e10cf61adc3108be38c021ac25ebc0cf005a0924492837507020bbc046808f037e239c559cbe317ae0cdc5594ca9811a02448414bc38e4e19ec343894e961f32a4477893305de40cc19888cb120e425c468870f019e0234048802d011e0924344908110e61f24363829505820dd41c0825b17ae2acc17c8b0f033e068c5e14d818eae16746c0509785de0234048808f037e07141c090958e8a0a52848c08d011e42262d29087828e0712817c08d011e40ba498c09301221afc03d89309a4f16746934fdf8126024403d4edd8e060d7c76e4c5386be247a559c08d011e2acc5eb49218e1e1c344904c458e063f7a5f1c091188a2f8c0d081a318a52f8e622808d01222ea40cf8be29fbf3f7c840c6890e4d40be2d0820b038531fe2c48c7e990b1f9c4378c84986f30dc3f34c7f8e0614ec43f87e7105231fa45cc703117224544b78fdf1dd522d61a98703011a023c45a891112c23bac4378d210fce15fc2c481c5028e2572690c09301221afc8174d1d8a7a30ae26884f09853024c04785971a412c3e6148ba1034230aa465d033019a030c49a8b0f1a3a23ac0be8981210e16542cb898d12f24204465820f026214f40fb855518c1421e49a9033161e3474475817d20ba2602840c02b0036052a68ecd1d011a024404787451952241414a838105de06fa690c4d90af53476046808f05de0712654c27717cb024c00d8091005a2f92587c093003602440168b0f04ee2f92652c07b1329) (ReplayFast.packedGroup 6 0x1cbe48c823f130d19f633e8ebb01ae034c03580670b821c6426f85308e232d740b68af88cfb19f4388872e924f249c4958add00ce01940b28af89257019c49380651639249e493816b02e230c2493cc5702ce32da47bc2450f4a056a471cee911c51c4647b83310e2123de06b80d30b82155c2a880c500d6019c0148019041e1d540ce859b0e8e23ac19888f7190206dc0d886c307a6249c72d8ce5181a3524727803b01c6044c0e983f7030624fc7c38f811d11249e0328b5a91ef019c0328b5b1073059c672472f86621cba388c0d7018a132c47b467d8cfa14dc2a888bf116e1c442c485cd10723b5c3a586d1118d1cbe4758e6e8cfb249439787330a6e23143478f070cf9249619889218e32020a48fc16b02e230e248dc747122f16942d383ce922b01ac034840304ae377a488c8ef1185241e58c82551635241612b82591acd240e63c8adb04ae319216fc2df065123f6485823f12a121e606a80c50d9221e411882d090f31d1c43c839091f701a403382d7064923de033806519ca2d6c0b58d828cfb22c446388bf118619f445b48ef80d601a4304866291db01ac0328b5704a6383233ec5890cfa3272475c0d7018a132a473c77910020ff41f0800700f122260e78888918303a40eb81a30abe38bc83988c091c3166c0e3404d809a3cda3fcc7f91021237e78f83ee91b712641f748d98ca2402246acd7d04a635c2468c3a1086d230608881a3030515be2b78f648f073d841244181866e09e43c181810006004446047838f663e1c802878304ca001404c48cf8abe061a460c2991d4522f60e98fe6917303e40d980aa916b0a8412248ab83b2056a453c599085216f2452c1d30226067c0b2908a9133070c3f6811b1ec92166034824b005a037a416c4d70f731c8438047378b4217ea33ec6b70b1214e433e83b91a651bce218846e8cdb18cc02c8d548893218440d84488ac3162c807844289631b3405482948843014c05943d5812602446dc41af804608c40d788cb04c71c6434a8082835f008c0d782310d2506be0d780cf005a09244658263124a0cfc4cc426387aa24840d7802304c61c9c43688470126024403d86c70d62264430086b70c41098e0d780cf005a092401188cb0126024419f807b04c61adc48f426384c6024c046809100f61b1c48f829505821b9c7d1884910b1098e04980910d9e098a1eac1af019e00b412488cb133a249c19fc23f1b91098e36386ae835f232c33481af04c6020c19f86890ce6267219fc9990cee2682131c1af04c6266433b87191341098e0d7868b0ce6254a0d7c093012206bc38b82630d1219fc6524263812602444d0868300f6264a0d7c6690046232c04181af13421a0c1188992835f1a2446586690106008c33f8231132906b638b80838eaa1cda011c023035a24d449988cb120e1c3c84080830e0623bc498886d108624cc47780cf0186023404882d1058e2ff413d8df2810706bc497902f11a2161c2c88082835f16242c08083925630a44964023919606bc3ab8047035e40bc041802311962414475826304fb167c3ab907084c7024c0468091011e25a404b807b04c609f44c04263932a25a406780cd011a00bc00d8c2912f20f541b983bb06be30420d7c023035a232c0d7826318522604482808d011e0cfc84488ea867f25a4046808f012e09f60be8bd484c703440618093011a168c3629074835f008c0d6890506a6263404182d512f21c1c2c481af04c6268435d809301221b1435886010c223b9c38a899c84c7024c04784cf09a22cd44c041af81a2030c26488cb004606b44c689a112d225e4049802f00360244257807b132a0f541dd8e4e835b1d5446580cf019a030c1b982d1071504ce06880c3099504be01682488107008c4658927010604bc099891682f71bfc17841338eaa232c06780cd018641742cd8373041e0e32097c08d011e04bc4679089025e233c476891512360344061802f003622ac48781330b4e244426283cf09560ed472741338e0e160482d8353011a023c0e2812d1a9e3472097c91b0eaa0334061802b0036023c0ce817d1e0e2454455820f029607dc0988c408107008c49387551196011e2a987388047232c8198093114e008c3798047119e246c0bd808303fa245a041c9150b22416c44c83530e0602340418091011e05f439f88670f7220b45ac827d1222025c2108bd3178206bc0d68263026604bc7dc887084fb167c452417b8eae30a42ce891702fa02340478bd5012e41c44884047a066232c45380230de6011c614817b067e09f46d0897a84fb1c0c067808d012200b4047858702fa0b541a98d3717aa329c13e873f0fca0cf417c82491a5d0cfe45380232066232c379804702f60b541a98703011a023c35a87410962161c0be873f067e2f5465387e504f20cf469e835b05f20e348368d2e8963232c0118047185225ec45e854f185212c46ff854b128d12c606780cd06e50986168839082f730a446f8ab311b6369445c870f06a61c0c04980910d8a23542c2884310da1c9c45a88b906a61c0c2c288671dae1c3c33d866d11f5011e453802311961bcc023856106a6024c0468091011e05ec03d88a512e2257435f80970b262f540be896b1f5e15e20bdc8a70046232c37980470ac2164438783530e06024c048807b114a230435a884310da05ec4b38ce312c5)))) (q (q (q (ReplayFast.packedGroup 6 0xbe448c471b842e0fdc20083fd0e352aae06b80d3018a00940ca878b0fd9265e06b80c5098d1c6e693871b11fa323238dcd270b6e1c6c47e8c888e37019c01480190bc2176c2f18c8b1876318438d83cf02d611744b08bb9037e313c39ac1a11145085e032821700da1c642a9875315d21cd41f982fd15c1085e0328aeb0cca019410b83ff07e62bb457082fd113f22fc2a5898a85fb349c47e421780ca2ba42878517042e349c2ea85db0bba265a10bc06515ba262c4758ae710f211dc1fd82fd155642cc44f8217130d2aae03280f301ea2b5c1c08ada85fb019c0328ad303b2073456f837715ad085e0328add042e01a456c806715a62aac02d82f705fa2bbc1698640842f01940348ad9054e0a6c56f837515b5085610b82150ec50bf67cf8f9d07ce004c1ce839b1f1a0bf455e42f78c760aa47cf8f9d07ce004c1ce839b1f1a0bf417b8abd8e4a1d8c435499795ce12a443c871b0e8d199603285c3037219944cb8ab391d62b9a4cfc8011f3a3c947cf800b1f6d265e2e18996933b1a344cd499987ea2dca4cbc2ef01ae03140328665037226462658b5a922323247a48f5d0e561c2446286690d0224424c7c6750d02263a4c6c6fb0dea14c24c2c02500323ba40a549838c761b745cc497181aa031434d86cb05a1199633282ef12e124ae38e892a92f7132c76346658372035c062897b0cca100c4c0c4cb193d19960dc80d7018a01ac4c046618cca1bd4330497b8372035c062806b12f626062658c9092ff168c67e497b837201b41fb88eb189a32224b8c1b901ae03144b884cb190125c60dc897b0372035c062897100d606e406b80c50802132c72d497d92fa105c2008e6092fb39742018e7492f701b403585550a0223ac4b24971899639b24b2ce5b12670fdc72748fd8052006482341b980da01ac03284d303722d5c20989471cba23f48128c7c91fb134c032806b03722d5c0338ce102ce23f2472c62f051a08d23cfc1a50f3d12d625a8d2503462fa225ac1a5033e2f6a0dcc8e50812104c26984a5095612d4259806d00d6019c47e8971037224cc8128cf102d636320dcc0d3018a01ac03480670052006410781b103720e141bb89650e8e1b141e88cf11ba225e673b88831aa525963a386c912c925c647e88e50812105420984d300da034c062806b00ce25e44ba820f070a25ec0b38d011a0a33c42aa84f912e125ee26988e511fa019c209897912ea034c0628385041e1054036806b0952325464b8c930a1e15544b8c9710b4a18ac3a3497982e205ac61e497580d6019c65d816718b925c606980c50052006410785a5070a142c3a386c507a125be26b85a31a1525ae385874a92d310c4355495d85f20a9c70248e580da23942a28547119124c62b885c091cb01ac269806500d22ccc0338afd094a12d406980c511ca2c84107837716ca076417c82a711062c4c0d981b115922b8c042810f1f192396036806b09a601945c0855500ce2bf4259893102ca07dc571814711c9228636680a908e1134e25284b5096601b41fc83fb07fa0fc44cf872b10da21ac43a88251dae21044ae89750b1213dc27785cf0dda134c4508165118d2286450806900ce019402d8af50e9e1d2c0e782a7206d259e7d083e692bb257425983fb07f212ac4b2893109ae01b44cf872b10ea21047af88e50b46405c1e3869a92bb01b425983fb07f212ac4b283f107fa01945b08b9d0cfa2de48128aed12ba13f44988165065a0e14838495d80ca0fec1fc83fd12ba2e724b1c1d31f05258606980251dd206524aec06d0aa9254e2cb8746924f016c17c82a711363812492c92315ae2ae40d08ad49247248c55f81a31615248e0d2819f15791e7e04d879f026d247644b8e649227251c5ab489d913a246247dc06b00ca2d5c1fd8b6090f301ac0328aed07f62b8a33ec06b00ce019458383fb15f90cb6035806516560fec590406d80da19f449888b080db0cb4036472f80ca2d52254c06b09520ff42048c86895301ac0328ae307e22b820a7c06700ca249a04ec5811f6101b647d855111f62494399867d00ca00a400c88790e5e01b41e9814f129225b404e8982829f23ec33e87330e5e12a431a814f121622762598922829f00a400c83d300d6019c032805b04762be45aa8b57029e11dc1ca83f107ca227449f894d0ffa0ef43ad44a9805200641e9806b00ca244c48e84a9047e2d545ab83f112a112a6032890b013b0ee45aa406d8cfa249443c872f11f61ccc29b802900320f4c4a98949127e2534485889d01de19a406a80c500d6019c02d8019004e08fc11e823b00da094c4aa84a90d6e25741d9895f19c233441f282d10ff60a3404e8bc492bf05440a7875c92bb162466f8d3302d640524a9c06b128f0ff42048e4a90f323ec49287330cfa251c4a980690eaa00a400c8dbf07a621e41e7495381de034c062806b00d2019c204803f198a37040b5816708ee0e546b48c6707c2083c0db87fd033a2fc43bf8e2e928f01a40328b2e8e3700a400c862b07a50cbe38d832f010524d61fe83fb173d24ce035806707fa34040b58d96926322fc47ec4b3118d23ee3aa8d8a865b1c6c19688fa8e5f1a3c47e872f0966248c11f89968fd70e543f5492f8e3224aa496c06b00d201941fc8413166523f634788fc923b247411f898e925701ac03384d70a61244e4b9823f1225) (ReplayFast.packedGroup 6 0x14dc035806900ce1c7429a866309f61ccc332876d11911da60338cdf05de30ca332c537116e0bac5f2871d09e6133c38042f780b603ac0b588971192249c17b4117972a035c062802900322f8c08b83cf0a022fc43b483fd0806199464f476980ca00a400c83cf0a02035c062887915ce199670184c4822f199417780ff17c62e543b487b10b3e2fe443e8403022e327a43ec439090601a4032805b15ce2b64576844b0c722b9443e83990ffa203c2124bf985fa1ec25f8cb950f8a19925f4cba71567094c5d5498192e222ba3d8c76917c619945ca87b1080626044758733156631d44b888af09fa3c52559c06904a631b24c0c0d7018a26023d8c06515651da65f1806507fa0fec576862f0f6112ee3b484ba8f632f8c1fe866507f6019457687b117292f8e3328b9500d62f8c5f48c9100d6019457184150f8a325a5f4c2ef0cc91db63b6872a97cb01ac03386fb0dea14d25f1cb9511d6179c08b489f8e8e1cc42aa4665913e19945ca80d7018a132c08bc985022d2f6e2f788ea913f2e540358065113e140456e8c7d07fa320244fc065113e2f8c5ed8b5a97c7227c1fe88fd11f5227e0358e5b00ca01ac44f8b568ccb2e54035874309fa2f945f1866518f92f9603284fd0e86199456e4be3805200645ca84fd079e11641fe8bdb880623f47384bd588020fcc5aa4bd38eda13ba5e2c2531c511f4612987d09783094c66a48ed91da370217bc2f71ed10ffe1ff840b16dd2e5631e80fe961f01ac5ca8ad595aa10041fe8e6c95ab39742098e5a8c4b01ac032821710f618941fc8b969323264474784171d252646206840f1d691eb61fb840308023a7a10bc401042d18f62d58eba8c4b01ac032887b1739085e1fe84031d8d03fe10b863d01fe2c3c3ab87ad07fa0fdc20089910c4a2b5473683810bfd2b561fe83f7080226443ab8aab81ae03540628bd3098d26465e08e9d0bae3a5a312cb0f0f5a18f407f87570c4a10041fe8069125f37b41298e388f5b085c31e80ff161e1d5c03587ad125e104c555492f80d613dc7568409125e3a3a3d6c0ff00d626443d68216930b035c062898493232c3c206863d042e03fc4c885d70eae035c06a80c500d6131c56a8bc50fb22f4e78482d0978b01ac03482531ba12b5606280d7098e18f410b80ff161e26442eb875708b61d1a4c8c75701ae03140358eb3081a104c7488eaf15aa2642587c0ff042e2c3c1778b9497871dc47ed492f978219943a3862b125d199601480190cc92f0601480190a062e662cf83ce972b01ac0328b5716ba0fe45ad4b0f81ae031458784c696b32e141f98b78961f18f407f8ebb0bc2175c8384adf9dfa3aea497c92b125e1a4256ac0290032116428183ce93231d1c4c2c45b098d03fe31e80ff0bce17b4312c0d7018a41c426340ff81fe085c032862505de2d7a312c2170c7a03fc56a89850baa177431283f100ca00a400c8adf13222d5256fc0650e8e2b7c5bc873315d71b0c34d4adf8a022b4a312cad501fe019410b863d16b626145cb87330bba17543a382eb0a2e143c312498580ca00a400c83fb07ea2dcc5ca8501079e2b4c2ee898495ab03fc31e821700d60194014801916fe2e0c2ee8ad5080e26445b74ad580ca03fc0358b830a1e03fc032806b170a18f45c18ad5042d2b5e2c18c2a95ab01940358b570e6617742ea85170e8e0bac312c7010c4a1a6a07fc63d042e03fc2a783f708120ec406b80c500d6019c56a85db0bde179c2f68d031b3205ac45b87470772131c36488c295ab01ac1778964913f01ac1fe841511fa398207fc63d042e03fc2ee85db00d600a400c889f1322251c7274ad3805200641e986c9079d2af66c683fd1b1d2646280866587a619941e749879d3217bc6c846658d92261207fc06b01fe0bbc72f40ff87fa100c33285e70bda153c07f497b9cf60dd471140ff81ae031407f8ea11ca61ccc3a3871b898e1b2434d40ff805200641e980ff079d199674c8ec90a0223f231ec63d00da085c81286650e362b4c06b80c500ca227c5aa83f11321227e17782168c7b1c6c332897b113e0ff42018401157a01a431e88eb1bd9227e4bd866500da262c0328ad51256261c33a889f17392b564bd871b0cca01a40328669113e2ce431e8abd9256261a31ec06d131618f431d87251b9a21aa4bdc71b0cca01b44c580d7018a01944b6853f12f62af45ba83f109962e4a55ec0690cca01b44c5896d0a7e01944bd8b3900ce2c0c03583b111d621ec395886d10d6209476b84f3099e1bb42988721157a1d3a4bdc66500da262c4b6853f0e36035c06283fd08062b5447e897a95ab0fdc1fe80d7018a132c74b471b8e362b5216fc72105bd2b5610b806b00ca0bbc5ab489f8cca01b444f4aab85de396a496c2f91cfd1eb61778e5c8e6b01ac0348de1125a377a27bc4f70826105475a44f79d5a105c758421789ee085c035806515c61c6e3328ad289ef085c035806515c61c6c648841508261024032806b15c6019c61a8c951926177c62e816b192e31f439988c91a4e22dc2db88bb1fb6160c436882509ed1c6e032806b042e2b8c64a88eb0bb6324c2068c8700ca01ac5718067186a176c649816f0bc6317401480191a4e16dc1e78aab08ba312c0df87351765085e06b80c5042e0ff420184010e36328464f87ad19451c6e10b86650e362b4e03b88be957b)) (q (ReplayFast.packedGroup 6 0x2b42cf845d08a20b7c0fe819485bf01ac6a98be3081a356a0dac06b00ca010c0338b5715fa043c0da8b8105be2c840b281cd1f6e3e4c3df88b90f9e2dfc2f3899901ca25da4ccc5e70b860194035806715fa07340b281fb034a25de5f18ac88f9f170c032806b00ce2bf40e6810f02ca3edc7c987bf0f5220d406980c5004a006407981fb033a06940cf8ac9162602b405581950f9e1b342ab87470bba2e0c23c85b491730194035806715fa010c5ab82df1642073408781651f6e3e4c3df88eb16fe03cc4b681fb033a069445c8ac892db17240dc48b980ca01ac0628019015609dc45c887d167d22e6079806500d6019c57e81cd021e05947db8f930f7e1e847d580691666034c01280890542084c7328ff7094a0ccc0fd8193033e2c4a04dc1a5013521f60628019051202aa276c08904261d6a04dc0e501350b7e0358065036a2e040338afd021e13b416f88eb16fd0b7e032806b00ce2bf41bb8b6503b201a4599838116920a6c17c82df01ea21f47c68883010a2c4c0d98ac890fb1294253898889db01ac03281b51702019c57e810f04160b7e034806b00ca2ccc0338afd01a603140128761041e2e0c1c083770bde076c5a48b6516fe0a6c07a82f908f2220c7c68b1311360b7c0c941b580ca01ac06980c5005200640da84e90a7213b45b783cf10fa25b445c859f041d25b6032806b00ce2bf40b4853701a600944cc88bf162614cc2db819491732b4c5a645e58bca3aea43ec1b509d200a400c806b00ca13b45b783cf15a6019c57e8169021e169c43e8b4d025a071a43ec02900320f3c2d38ad300d201ac0328b3300ce2bf46ae845d01522df45bf808b08ea22bc5a4829b01ea39940e681d3164222e458941b580ca01ac0338afd02d214dc09680d3004a25b443e8ac912ee2c4c0ca81b519fa22da4bbc06500d6019c57e8169025a25b443e8ac9018a00644bb80ad015626645668b878d9a2d361c28746959b01ac032845f08c62dfc2028b6e93330194035806715fa05a4590819f114525de032806b00ce2bf40b48537025a22dc2d28cfc90fb0194035806715fa043c4bb8b1303a642a443e497780820194035806715fa043c0348b3301a600940ca8f65033a04dc3ca87991f161e041658fb716ca02d40e6834501322c8459f827907022d224b6c53700d6019c6a385330b5616dc03688c192da15144bb487d8082068c09b47b1805200642ce8b988f3f01144604787834a35e208bc04101ca1e7a021c0d7018a010c26581168d3f1554279c5a30673135c28541178672045c035806509e62d5c5aa83f116b513ce08b83390f6112ee0358065163e2c941f88b20895301ac03280ff16de2dfc2038b8481ff249c5bc83f1172d010e19c8117172a03fc069806b00ce019402d85c309e61e1c43e899909522dbc5908afd15c617bc65681db16fe3eb423c8ac9010a010c074844107022d2414d84bb1e6a1b8413c8b870d3e2cfa254c99900ca12a458f85ef195a249c2a98aeb16f112a603284a90bde0fd459587330bda26644c1c7470b5613fa254c39507e2120c06b80d501a6019402d84a912f22c940ed8fad159a0e045a68bf1100a0f9c31a898297e3021414d80e70f2521f63c38339022e2e54035806516ae2d5458e83f10bde2d6a3c3c4f30672045c5ca80ff00d601940e8887d16ae2d5424183f1072a2d6c2f38b630f0e2f8c56247878f0e035c062806500b6009404280e500861e4c15382a1098e2d4c59e8439013606740d08b0d9fca2c325b1c06500d62d5c24180d701aa20141f386350c761b745b14be38bda1d1c572c0d7018a1184263499780d601a438e866290fb2e5408b833901fe16ac0fa899910fa1d042fd86c5132d266601280190bce16742d0814b095125e6033806515f60fc4580492787f6266243ec11706722e543a385ed0f630bbc254c06509522b9a27fc7410e8a1c6c2fd44d580ce019457d83f107ea2c0426a8b0689e70ce408b8b9500d601a40328b33165e2cc41f883f5166e2cec26ac5e70bda1ccc3d84339972a01ac03484f309aa102420783391b8231a46ef8de30e6623ac27f85ed0f631c6c3a34339972a0ce43d8887d118f17b42f3874690fb23ac3d8c4d5081213cc0358e5b05de324227fc025003213fc0a585a10aa91da638e853486730ce426a8409022e035c062806b1d8a259219cc4d5081e13cc3b480d5018a01ac12983391c591da65ca84d5081213cc39989710ed21c6e06b80c50e351da60358bc489ab13cc08b8b9501fe01ac7258c870ed23a3420a8e930e661ec426a8d8d0bd217c43a3806b00d237444b8887984a6386a26ac06b1d1a11e40338cf102d613523d8c06b1d1a11e4077806719e21ec455e85c902d622fa3d8c06b00d237440338cf101a603141078377036225e23b4c0d7018a132c035811709e601a46e882570ed11db634388c68ed3045c279806b00ce33c45ca85ef1b1a05ac24e8e4b0a6e3a4c20c873310122324439872a89e701dc27944fb85363cca279c40307fa0fdc07f8117172a035c062806b0ed213cc4b284cb09061352279c0ff172a045c1fb83fd08061da424180d7018a13542658c89022e0fdc1fe840301ae031407f8b9509061da426a84cb1d3616ac27d8fe089ab076c29b85c30aa6153c46488b70e5621b441284f309aa1344332cfb70b6a20d43d444fb97ca) (ReplayFast.packedGroup 6 0x23f4032806715f2043c09680d3018a13a409b819d1a4e083a44dc02900321e8a3e7c06500ce2be40348b2f053603d448e44d38f1608e403281b50efa2d6c1fd8b0f00d2019c5af85df09a601b44c587cf12320c7c1ad8bc28f9f01b44c5806500ce2be40348b2f05f22f0a3dec78b047201940da877d16b60fec587804300ce2be40878069165e0b2c0dc8b5f0bbe134c0368bc313151e2e11c80650efa2d6c0da84770086019c57c805b163a225c0e680f312da1e2c7c988711ee60194034823d165d1e2e032806715f207340348b2f00b600943df8f9f03f60a9c150819d033e2d4c5868b3c8efb019411c8069165e06d43be8bd516aa2d741ca878b0f5223ac2ed8b6316bd1e2e0da80650efa08e45ea8b5d17b6019411c804300ce2be40878b1d039a3eda3bec0d7018a1e2c26542418082021408781cd013603943c0877d1f261d7c406824102a51e2e3c584390086019411c8735158a01040338af9021e1f3c58e81cd0f7a026a3e7c5ef11d91e2e021812d01ae03140148019098a349c1e7473581ae03143c5423980ea08e227fc0290032118c4cc4239836a100c1fe806b00d200640138239161e25946e28e7104a6384447e862f09fa08d4147906b0e8d08e60da83f70802035c06a80c500d208e47288dbf04a6382c168828f118e132a11cc0d7018a00a400c8985047218bc1e884590e8e3cc42654239836a100c06b80c5047239a416fc44b098d08e60da8403008601a46e482531c26019c674810f00d625f401e805b011611f41cc82390f422f6c6c38871039a1f3c11e8f9e8473019c67480691b92016c3ad823b04723e3c0e681d91b0e0dec72441b983b63eda0dac4ff036a010c033806b19c2059c08782df0e6a2f6c72d80ef0372177c72f81db08f2226c45c837b1c1922e60358914837313fc45c84ff036a010c033806b19c2059c08782df0e6a2f6c72d80ef0372397c0ed847906f6226e033806b19c201a46e0805b063e390415382f911363e3a0dcc4ff00d60b7c0338ce10e6a2f6c72d80691b8216ac0dc8ac9159a0d6c17c831f12312b360358e0d06f63902564c1b500d613fc48ac06904a6370239ac1b500d613fc16f891715a913fe16f81b500d60e0427f89150e6a38ac20984a71c511cd648a84ff05be1cd40da4975805200642258ef11a8e0f3a39ac4a704a61cd2253c985094d245627f81b505be2f6c3e28914925b034c0628019041e02b42f4846516cd24561c0806b00d224546f182531c59245620a891489ff0b7c0da806b09fe26445ed887c89ff0b7c0da8043025a034c062806b125a13fc4ba8f15041e0ce62d2833892eb06d403582df125a13fc2f485f10e8e0064013862d0d8e08d2496cbdb122f23ac476c5e31d751c6e198871a90fb21f4204840f1d6121f674684151d2513fe27f8413081a3a3227fce8f08123ab2253c0d7018a17ac26542df836a010c03582df1afe129c6bb812d12ea01ac0338cbb00d235b4195837511520be46c444a7836a0b7c035806904a635b216fc1b500d601a403382df094e13fc43e81cd1782332243ec1b500d601a443e81b5008605c4075803d00d601a40338409082a25b40fd87bf0f32245c1298cc91ba223b46f1491780d6019c70d8e2d19aa23b647e810f09d204da45cc06b00d223b227fc1b5008601ac09680c5117224b448b84ff128e16843f68d6316cd245e496896d036a105420984091172129c021817101d600f448b810f039a3de24b6c5c312d9245e0358067005200646788d011a0a1ccc48b8980925b129c16f81b5008601ac03480671cb6377c67f810f06ea24b47f848b9894e06d402181711145129e16f81b5008601ac0ce81a5094e307c7f1806b00d221f65e28dde894f010c0d2819d036a01ac062806900ce00642048413082a129c6708cc9179233c46808d05015a118c39989811781129e012819d01a6010c0da8409082a22e40ca81a505be05c403580c500d2006408781cd094e1cd46e08bf31ba2378c056845710fa01ac0348ddd01162b2439989811b6e36bc14c8e84894f010c069819d004a06d420484151172065420981a500d6129c6048c17184630843998ac91302094c5ff4ac9805200642cc899989fa0f3a43cc59908d9129e0da80431fc6129c0628019015a1024035845710f1129e56480c5003202b405586cd01a600940ca859903260ccc209806b0e8e2b344cc8479094a11d42538ea71d4a17744c44acd8116094c7134ac980d6009414d82a7054238547f28df49333031400c80ab04ee0734087817101d601ac02d8ffd1f1e3eac129823b10fa3fdc6fa48b9833e067403580c500d2006425a8d311a8a354c056846308ca22bc1298d3e8fb325b446e44ff85be06d4021817100d6396c4b688be85bf0b7c0e6806700d6074468181b5008605c409688eb1dfa175c27f8ae5038e228a16fc0d7018a0b7c26547cf9f26043c438823b0ebd0b7e0da80430f9e1efc45c817100d601a403382df1992043c63942df85be05c409680d7018a094c4bb88a3098e0354062806b1bce117416887d892ef179c5f148b9836a010c0b8812d0fda13fc45147cf8b8606d4021817101d607ec27fc0d3033a00940358043036a0b7c25a81950b2a069460487cf130a305c206840f1842308c2ed873309fd1f3e77e87470bda3aea16fc19f033a034c06280250032))) (q (q (ReplayFast.packedGroup 6 0xf409c42f78bc2010c0b2814f0a6e0ca44888875108221cc40488c90e06170c2aa84f9039a0cb41d881b501ae0314035806900ce1314459858b0b9a16ac2418be50a6a265c39088c50cea107417b8dee865317842e1804302ca07d40a7813700d6019c01480190e5a1cc403685ab0aa214d41e78ad309be25843a3845909fe090c19445e1808605940a788bf0aa6010c0b288bf039a0ec40a78537021e06d40148019119217741e988b71f6e1ea441a85e50bc23d2424185b507b721b42c184d107b51796384870d11de23122f0c14f008605944648897039a0cb41d88537021e06d403580691e9221cc43588091dae1d3c3a586cf090a0aac3308e65118a03ac31b841c8bbb1894021432d80860cb44b681650bc10cb60da83fb07fa053c0218137025a17942ee862b065a1ccc2aa889b12de1a6a315c0d3018a01940148019041e0e1438d83cf07a213f43a3862b0d9602bc568471b8032009c2d387650e8d17762f281b507f60ff40a7813700ca1ec42ee85f10efa1c6c568477d8e661d1c397c62b0d351c6e105892c8bbb0ff40148019065a1e8c03283fd157e115c1968733093a1a6c7a185dc8bcb06d40a781370bca1cbc27e80290032009c38d83850e8e18c41e887658d9a427a38dc3fd065a1ccc38d849d1e861d92397c14f036a04dc2f284fd0c7a1cbc1e387470e620e143b2c3fd0d360cb2397c63d029e06d409b85e509fa0ff43a383850e37006401483d10c5e0cb231ec0290032115436183d08c4b04b469345e591fa0ff45698029012a179400c83cf08a6227c19685f11ae51796569802900320f3c24e80d3018a179478885a70aaa083c399832c8bcb00a400c83cf15a611b22f0c0f3039a043c7f782008bbb23f419645d78ae206521bfc1cd06fd07e607281f889db035c062873312e2132c2f388ae89a70734087904903720b2c4bd4243836a100c1fe814f0086043c12184fd09fe21740148019079e10e401e87a10efe026c47e8c24848715fc0da840307fa0fdc0a78537026e010c06980251d361ccc12185a70b32168c0ca8d57114a067c47488d70e5613445e943db904a13ba121c1b507ee0ff40348dd5039a03ac2bf8043007a043c06b805b00520f6c2cd84371d2a022c23e839910ba39943d087a90eb6201412183e687b7053c09b81b507ee0ff42018e9b0e6601a46ea80eb0a6e010c062805b003202b460d8085034a2374474872b10ea21042e6848312ba094c73c83751c3d0bf62af88a4847317743a3414f847206d40a783fd08020fdc17e8e970f6204dc3ab85ff07b60e0471c43db80d2094c6f642fd8472053c0da863d07b6175c2f083f7080201a417e8239029e18f41ed89851df9129e0d2819f17bd0f6e0da840107ee3a744c287b116cd0bf66eb8aab0fa108e606b80c50996010c0a781b507fa0fdc200812d0c4a3a5c47e806700d614cc06b80d305f907ee2c683db0f41053e0da8043025a01940a783f907e607ec5b9823908a3035c069806b00ce00a400c853308a20f3c17ecd470b8108e60da814f07e60fe403281fb16e61894021812d05f907ee021814f02d206d411c81fa88a301ac033853312fe16ac03688c10a7214fc4c5423980d6019c29985ab0bc611420fdc16907e6043c096806b00ce019429985ab08a2178469385b7094e2c7c0e68fb70f421ea47c9877f100a1efc0fd8238894f00a400c8735130a0ca44b083ce88a322fc036854511910ca60968065124606fc451423987e6035c06a806900ca2cc411c88c50c761b745bd423981ae0314032863507ce131c00383990872026c5b88451158d07ee033806b0a660fcc069806900ca00a400c80b907be2314495871d116e14c429c853f0df607ec4648663033a067c347876507a62c420a7c043021e06d40968065029e08e459381cd065211dc1ef847d172623147db8b8b12561e844ba88b70efe2dd41da80451166026c2288ace8653053c03280430472225c5938069167204dc0da832905f22dac0e6806900ca2ce40878375169e0a6c1bfc0f11cc90ca644b81cd00ca01a459c810f01aa031402d88710f420ca47c780f301ca03c45c98acf169e1cd45ba8395008a13b45a1828505a10ca6034806516720a6c1538b4f06ea2daa11cc137036a245c0328b930086043c0a7847700d2019459c805b07020ddc5a78b6b053603d417c81d9112e3e3a0a7c065026e06d40218165164e053c5ba83f107ea2e4c5ce88eb0e3617aa0a7c065008605945938069167204dc09680d3018a00a400c84a71726053c107838506ee2dac17c891b00d2019c3a28ad30a0e227437b86ff0651053e3d88065008604b40b28b27029e33f4569414f8bca1d1a09bc04300ca04dc0a7823902ce05a45ae4239829e06d4033806515f21004673414f808604b409b814f00ca06d4033823915f20ff45ed88388473010c09b816704720194021812d026e053c0da872f07e22f6c5ad423980ca04dc0218167025a053c5ed8b5b003200a409b804302ce23ec31783d111fa13f401382390d9a08d211cc137008604b40a78cad00d2019409b804302ce2cbc096814f00ce1d1c1bf831f16a60be444e4137836a010c03380650032009c11c8af9021e1df45ad83f108ee23ec5aa84d303b61f3c5a3813700822394562413780ca08e4021877d16b606d41f88b550f7a1e843e3878b11f6) (ReplayFast.packedGroup 6 0x34a2254c109020a16b2232c3fd10f911463448673150d085e10b887a883b085c5cb88531739085e10b84f687bf1a2c3448a8287b704a42b7432d850618bc121c21b046908e626c857683f7185401b41b9869e0dca0dac64911b506a6249893083071b1430b842f0d55053e38e865c826f1bd437d8f6101ff0abc125405ba00e061a021c053015500a635e861e802f035c0628067008606d400b802900b610041fe8d11099600a400b81b50086019c02d840107ee33dc1fe8d110e6a2f3409680ff197e06940b887ed114503fe02d840100ce0ff468883f719ee26142f5405b80ce01940968b0307f20fcc5808afb130a2b7c228402980ce019400b8137036a053c014805b15e62f6c07f8b010f8a19f202dc0d7018a132c20183fd00ce03fc3e28d128053053c0338017026e06d40218069030600f41fb83fd080600a40dc805b11d633346898733130206a202dc43900ce01a402d87450e8616644b081fb08b211346638cfb178e32ac67984ed010a11f427d8cd283f7168c03380ff11fa344a0dcc029037213fc22f80fe8373035c06284cb07fa019c03480ff199a119445781a984a63362014c40307fa019c06b80c50052006426280ff0f46344a0c1c1f5029e005c0da8043025a035c062806700ca00a400c8183157606940d484c501fe2c041e787d909fa071a0d4c043002e019c0328183157606940fa814f025a035c06281a70fb2132c58041a78b4e071a0c1c065002e019c556814f0a6e04dc0da804311d603fc58084ff07f619f44b687331302262c57b81b9030623740d381a90e56262443686e3108506e644d867c8307019400b8067026e06d40a788eb160219f439980ff09fe260457b896d015223fc1638988829f005c0da8043029e060c1fb803d0bce176c2f685ef0b86019c06b80c50e8e25dc4c28cb919f22f1c075817103a2412c3c34183829e005c09b81b5118e261426a414f80ce019400b8137036a03fc0a78b010cfa1ccc39781b5002e03fc0a7806700ca2c0433e87b10e8e18bc798414f836a005c07f87b100ce04dc1fe84031a261ccc00b81b50806019c1fe8d13026e053c4c08cd8829f005c03381b507fa01a41298ccc81ff019c4bc83f707fa33d200bc1b500d6053c0c1801707ee0ff407f81fb04722af42ef898703b606e211cc1fb029e04dc0da801707ee0ff4201818301fe3a6c39980691baa073412981b91c3e3a644b885d5047107ee0a78137036a005c1fb83fd0806060c07f8e9b0e66010c0b3803d0a6e04b42aa891109ae21d42858841048607ea07fc14f17b6035c06280ff09950ca62d1850a81ff010c00b8167036a100c1fb8183029e04dc03485c30bb603fc0e680eb0372376412984d28373170c021801702ce06d420183f7029e14dc087812d090606e469387a90aa622dc41a88c90b6a0f6c39540ff80d235ac6c984ed04a635d200bc183029e010c09b81b500ca005c0b280ff065a0f7c24e85ef0bda176c2f3832887bf010c0da8137029e060c00b8165065a12ec2f485f10e8e06d4021801702ca060c2548137029e03fc57543dd836602b2194cb29163e0fd44c1832881ff019439980ff093a2f6c19483f5163d0cb609680d701a60314196855509ae142c2d285a3041e131425d40178306053c09b81b50086005c1ee832d0aa90f7609680d3018a0194012801909ae142c2d285a30b2e083c4518195015a248a196c0650e6623ac07f4017829e005c2a988c8802f060c3b6814f0a6e010c08781b5025a349c45b872b10da209400b83f108ee0bdc2e18065117616dc5bb81db0cc9005e0a785370eda1cac439880910d6010c0968d27116e1c0c44b810f036a01a4032805b083a0e5402283b509d60ee445988c30d921c2c00b88c7166d005e76b8215002e3c940dc82cb0e9d060e09b814f0f8a060a17bc58309a213ba0fdc537021e22fc2aa85d109d2174c0fd81b883070cb40a78137036a010c09680d7018a01a403282f70306059c19483dd0aa20f7c2678b19164a18e44cd898f078e349c26244cf80d201945ed8b370c7226721efc167021e019431a83df099e261431e8b25171211f41cc806900ca2cdc1bb83e716d220040ec82f91e4a056a1efc0d7018a01941ef838509962c92267c16707ba13f43a343dd80ca00a400c83d3079e2b4c26783dd0c12265a267c7310aaa0f7e2f685f116490f76034806506520f7431c8b3717b62c621eec9730262238a194c065172e2f6c5954183829e060c2a88137029e060c39682f7065a0ec429b806b00ce22dc2a988bf00da16242d58535099e13bc412883b0ba5060e44b82f7065a0ec40a785370086043c0da802900322324381818307a60f3c2aa85e51e9221cc4358809065223bc46283dd07be19d420e803d09f2076c0ec8bc289f3170c034805b1f6e1e843d488350eb613e45ed844b0bb635c46d58da3042a156c2da44f980d601a40338def1b4e08542ef84cf0a690ca64648183029e155456987b105ee0cb438e88c50cea231c3a385f11b4d060e17b832d029e14dc021810f00d6019c27e84f90bba22fc488886d10ea1f8c42085d10ba616ac0ed81b90e7a16342c085350f42228c45d87211026326c45481831f9622b217bc32d0762053c29b8043021e04b40b281cd0bc2170c19485551192244427488731f6e20243d087c705ee25bc4618681083a)) (q (ReplayFast.packedGroup 6 0xfd63798b7507ea2e725c1c2e1158d2df637b86f902552dee30683c50c650606073818095ef05c40b28af696ef1bf437a832296e3195c38048fd84161fb2476c8fd0b12163c52b453991da14e25b5c1df1ec92da601b818b11b90ebe27083ae924f1c844934ae584662b925afc1c7038604fc5af4b658b6e36725b1c3c509b6142a20ec71d08392d7e047803696af38fc72987491cad292e0498a4a869707c41a54b4d8b5636725a4c13f031a07122bbc18d0aed1ee626f87b8968f0ab415986ac96870ab413a4931818e24c259fc35b20892cf616c82f096070ddc26a4ad383d23d92525c3a1006d14fe5698a410a7e292a569c53b15a52ba65818c6115d205ac61d4b299f6e002c4064b27821e3eda581cb27160605c465f4b2782ca059c5934b0f9bae2dd41298e20904f11fc413492d86be28f21d6c3ad086d23b64768545161d218e5948ac7125915763f188630aba0cf259bc2bb04952cce24b83ee9663094c6f848f98e0623e2594c2d70f712c4e1a98fca9623155429943f587ea2e02587ca1f144614ec5154b0d8cee283a572ceed155a2b92575c71f05c21c02572c13f05e12b7e360828095ab0e7c5564ad38a8a28f2567c325024a1c0249aceb7126a3b22566c3fb082a2d5a564c50f0a2e3c5a563c72108392af609f8036955b0b6c16e803685c30b84556430986121c0255bc51f0a261c02556c2e3006d2a6670c8b6d04a6373a49fc2bd049523ae47589c90a92298a475c5430a7627322a3c70b127d14f629e88eb0a8e2a62519cb611c26094c6e440a18152028229cc5391465154e0318552823b047408f870092d725ac6da8257168d2aae2d38784949b11445428677151128de09185308aef139c2bb496b84aa096459747bd8f7a25aa518c3691c6106260c4834c93c71b1c4efc5a116cd027e04f82cf052926ee4dd853f0a8626e24ddca070a9626ea4cec71d0cbd14ae29890790a55266e00b88f29333063c2bd499188b617fa4c7cdf11c7a094c5ce498987762622312c5b70c49262e198838c93130ee452f498787760ee452a4985898212fc06f49838e3a1c040fdc61303f526060c7834a92fb0f04285497b80b20f444bcc03504691f1638587c4916722cc3104977a0d2197a4bac53719f923ee2c485af11f63f5c7a7497387760ee452e497187760ee452b48338f1e20cc2da484b9016212a4b6c16719b5242611f8dee8c7f08fc31f430580c20c144844965874a0f42414c3bb05ee20a43114961857a1e0a4acc5ab178524fe76d8f488a8f151c535493181b61312496c4e11dd924ae2a4891c924f1384380491d895e1a2416384ee906316bc2c4870b0a762e34418889111f63d6c0bc835b09a9246e25784ab14d1246602981c4922f086433149158e820e42488c49d0b561732266c4cd1e9124160e081c501f202ba47fc01f006a0f3a47eca530b16298a47dc4d120c114f629e88ea91df14ec29f8543139914f629e854114f914e651b8539145523b6518853f144523ae4f189d50a72277a214c48d0852119a474c08d0126030c06890749163005c45848e79d8e36a42e48eca91cb169426b901691c70ab47ba48dd86960d3404888d491af023c048834c91ab0b941738036909b023c42648d38f8e3ff2467c46f01fa132a466cf711fb5159e0bc8566888b12bc04b84449193165c26c85051a8e0e8402b83d0918b1c0c64248c38e3a1c02460c59709b2016402a850a917f1afc42148bb919a212a120c061048122e61dd8d32916f180c3868fcc90ff1c1c623481d80a202ca13fc7d704fd111e04b887f103a111a45ac051015922ce771872a915b05e46ce48a99e321882053c0a705291c5e38b8666914b05f44fa46818cf61a044fc48a38b460f2463848a183e617e244fc4b30ba5227600b895890731adc41c474f9fe61d3a44dc4e1006d22660bc81c4912f169c4368875104a2104635488d876218e2414c82910951ef63de8890910314ec29f8a7a90f71b443388f6890e3041c26548538cf61b9a41cc67b11f11f666a784f48fa300dc173841d89c61c0210bc21708391f3e1558f348f8b1dc47a447bd90de3f6a3d8c6d11fa91eb6421886d1fb51e8e02f8e048f1714e429d8a828f130ee47cd478790da1c923bfc01711a51df600b893e8eeb12cc374476d847e3fd23b2c5a11131060614e81808eb71c4c6f4475381de239a39bc90511a91cd60308fea8e63076c55b45f7890a17da397c47b1e551cb6077888c88cb1274232471b80c22fc2384c403124d1bce3d689908dc7075c46746cb8b321bca345c4851ff519f60848fc08ceb0ac47e9466b80822932132c2a304c9199623e88848c7b0a9444045ed82e21dd22a8c59b0bd9088e1118550865b016419641a983d606a22ebc1eb0bad026e020809a8c73169c450463781da3fa2315c66b1f4518962cd8c9a862b048418a407f820201fa30fc7031dd517c63618cca87b707ac1ed41378c8a04da023c753008d17b60c785788bcf126c2f2c2b901bd17861a2838e8bbb082c39b45d1843209222b7c66f0d7e36c22adc2af049d154e3c48001001e1f7a2a8c307049913fe10c824c89f7203400783e089f31adc30f44f79db21ab2277c6e91e4e1caa276c6ff064913ae7be807889ab0b641a540b181fa02c2269c49b03e21702267c213116912ee4d589a70a7e26da253c4a7205a) (q (ReplayFast.packedGroup 6 0x1c741284d0180620aec3298ccd04a133fe2938bba99f32ae467bc25917792ca67c48bac9043208440f8f9316510406032810101bd33d61998cf3833a064a678c1cf053a2032674c08905463e7a673c29b05422eac8218ba899c72eb41878ba6874b0e9472c4ce1975a0c3c5d04cdf8dba2efa639c29705320a6c14f8ba9174e31cc5df4cdb87e201345d84cd986ea2eb2601c48318062eea669d05f175521461c08bac909f33245d3821901ea213c7ce8851090a018c6698635204e40245d482bb20162ebc0ec8ba1049a33561878bac99a70ff424283e499a33104666c30b1759332e0408bb69993094c7de8ab8980711f423b8bb5176e024c60147f3998e2eb22fbc29f01ea11dc03183fb04b2095455c8bad174e418c7c48ba5175e073c6648e35001e1e4c3f985f699930a7c40188510bed331e6638ba5212604845d181d506ee2eba663c1cb062a2e8a65bc52713bb1d245dd48ef8c760e5424283e68c8f415429a46418c8e1902475c8eb16ea0ff474b48eb87e20fdc5c9453d8a7a151647588ef0a9615144ee4c999eb2320e02a814a98cb146c28887008a4b14842928f60963b361458e816f196d2fbe0758fb488a7114c4574ac38b4e119a560cac1193210fc5db4ac1888210ec5da446b9cca11ac00983e094670d3c0f4834892d725ac5198ac304aa2b02519c25704b22fba4b5cc0519062b42483c96b146515ae0f5856b032d1cde39b89071655240e4818c6515da094c6374cc5824e064a632cc6504aa2b62660c175124532fe1fe83f116f12e2633683cc955316bc29a84df1285230e26b88c2932712bc2e941ad9fbe06b2344c6c9132506b665f8689035913c6268813109e1129e2538aa89327168c1e38b888fb31af43ec46898d12264a65fc6830359319612b825918c932ee36383d498f71b347744be18df21bf432e499582ce31ea43ec669080621f20d6c9950cd20cbc65c88cb035a06ba4cacfdf13292a9e0d18be0934332e40d744b5896a2a9a4cac9a1132932e6048808f214d268633f89a0995b3654060846c99571b243194b358b26210a57bc03309ca2cd457b85748bc3178414a4ca9967a015438a48538d6e214a653c6b717d5329635b8f9a9947082c2fc4c9f88ba2c8a593c1d9164d112635e8448993b1a6c4ce488b8e260d7c1aa888a99371b1c30886ac8e2b09bc13982348c7f1c5431f4a37946e14aa64bc2bb0f050c4e38086671ec20aec189824897072e0c01b4b9589362e522a8c4310aa11dbe1af870f0cee2f943b78fda992b126c2498886869707ac1a54c9389be0eb25f2c23f17c9075e0e981cb03ae3302646c05d19192c960768b2499230a9415082991b752c9607880f51649323602f806315f92bce0e981cb15e507fe2e481fe991703bc0758d7a8ff3017407682990f1d0efe1cb84250ff20efa644c0511abd321e693859d0a9e015c2824c8586be0b5419d4c618b4a142a5ccc09105722e62627c1cb03a2073c6a84bd1834a067c5e84c4b8112021c69d4c438b461432083c5f5020e17e25f3c7070b22210a5eccbd90346067c5f34bd997b206946914aa7954e2eca551caa3174d2f7e0108f0095532ee462781a118c12a9e62e81a118952a8e62181a118a11a165518684954b06940d18d2c8dd32f7c3744aa38cee1a0c3448aa28d0b1a14553867315491a16337867f1551080e3428aa6813703940d2809b1a82080a097c12f01bd320e1298bf68e231c440bb816b19cd093e127824b06223d8213ac02f07a1089e113827498ff1b1c5b34c7d83d20d140244c79993e0ff464b4c758802100c6504c738442192c1254c719d6a09647154c6d844e3b52635c6450e0131a635d86b71419319e06380db098d315e00e8c5698b30b5419e4bf98ffe2e4257bc1eb03252b6e5fc8af715b5315e01983d0989b07346264c53839a311c626d04902a5311e0b28bac988b27cc2d789f09883088415a8248987b03640b14c3ba0d22fd616b832b00aa0bc23a5c6c317e91b4e2188b348b631b4c2d8874a98730af41274c3794622e443ff838a8e1b1c348474c358c260fac3314c338cf622a635b870517d61bac4544c2f828e3d62615c493086d19c636886711db930a621a857498470cac7ac4c2186aa210a60fc70306aa164c3d64c1980b2292a46ec06711ba048401b4c178d8a3ba2608c1df032512e607a84b89813194477b4c03820601940f8901c97ff11f41cc83e097fb076c0ad4bf982e205ac6174bf58c161ab211cc59704712fce3088bd48ac31ae42b04365854e0d925f8c35b0f89045608a810f09e12f9616a82fe97c70fdc74d4bdf9e4e1c9a5e5c16702ca2caa4afc35b17950c0e4af83029293005c4a44bdb908e18aa18fc32b063d233634482c70d7623325eac6c717e924fe32c893e979b05945e648278b56209a5a4c59b16912aae0548aaa9333166c4cc45dd8eae1772365c6c50d9519ae072866a96cb16545b245778b3615da4afc05f12bd2576030895c97a7017c7c747ef839e1fba4cfc2831c3911ae02f899e88d311ac3a28468979b073459347df881200fc03c475382d61d4c1fe8f2510ba004c00187de9793021c4b148bf8e0a22fa5e3c2cf059a037a5e2c5850fcd2f0602b8f3f02952e660838fc8972b0acc7e24b5d99062d740b38ce68ee31dc43954b8d8b5e3d3a5c5cb4705a12e26046809308dd) (ReplayFast.packedGroup 6 0x73c6a243718b6e3d921b0c851174909a60848f9884cf0acc7e44063872a12141f9863507c620143bd803f03de2e940318cd0842333245d54063807e0e5424283f30c6a0f8c402877b1f3a018c29b8211175603b403c8f0d1f120c3c5d78c41198e33a45d4421187e600fc6a281ef81d605dc03c417f82fe07740f2ccd9175d05fe24282a5011205fc0f2863b011d079604482a5090a018c0778793100a3aaa0bfc06301de1e4c40283fd0c6a0f9203fc2af05a209dc367813707b2124c03f8bb520561ff47d5880f03ca193c0f78ba9054a1994396826906660d840bf8baf17460f6c18941ef855e09dc2498bb520561ff47d581e5050e32520f2d02704962ea410881c9854a099a03fc63500fe023e80c8ba680ff18d431d8dd3177d012e0258021011e2ef403e802100fe2eac6399063174a03c41d38bb501160e7c5d88bb708d22b0423a85151772172c20284b7126e207c40681cd0a4e2e82047c04b074e0e7c5d8808f176e11a45608407138d023e025810317bd012e24b9063174a2ccc28a852717722e840258ba70cb219445df8bbd035a0724665847b011d07260098297053e07ba047c1cd00be03bc2e586df0822208425e404b892e149c5d08521166618d4032801301022edc0f280ef03922ef432186491e462efc1548bc911ee2e8c5d7804b011e0d0c7808aeb1edd07be0808baa83cb02045db847b177e06d45de81c984aa334a0b9c767099d004e6a081c902e62edc0778cdf1766004c5d380db0826102420a8bb917622ef477b85150c6a192428e8bbb177e2e8436a8371055223dc5e48baf03d22e8a0e4c173176e072423c8bbb19be2ecc0f28515177107960098ba702e62edc0e48479177607c45d781ef17420be40f28ba503d6399c07785cb02da31320e4c1c91a8113ae15388f68393355c5d28173176e03bc0098ba70392021c000800b1746079c0f48ba1175e05ac27582ca8393004c5d38d531aae2e940b98bb701de337c5d98013174e036c6ad8bbf0c923bdc5d881c9054e0a845d78ba903e2353c3538bbb0fbe2b042e4864c8393036c66f8bb31ab62efc3248ef7176205cc5db80ef00262e9c03081c91f3e1ddc3ef8bad1fc234f26adc173176e03bc66f8bb300262e9c03081c906e20aa47cf87770fbe01e45d8803900060e7c317902307a225fc732851d1741355e0098cd1974e418c55c8253175a0e045d540ef81de03cc6684d558d4e2ea26a9c257177934fe044808b17521a9c5da4cdf80262e9c6a98ba103da2ebc15381c903ce2e8c0438173176e07845d280f300c234fc55c83fd08ee3e7c7ce80db01b20f94345863519bd354e0b98bb71aa62e9423b80f30ea635026a9c173176e11dc0098ba720c6077c0f18ab917462ebc07788828dab120c36a8bb282e735040098ba702e62ebc5d6837515651b56243847f177e355c5da41739aa62ef40098ba70392036c06382a702e62e840f381ef03c22e8c5dd8ba5010e03ac36a8d5b0f7635526adc013174e01840e48fed101a2ed42438483177e2ecc6abc3a70369355610085c309951b560098ba706e234f45df8ab318ce036c06384cb1c661b34463417381b6031c0b98d3d02d640a45d2417380262e9c17c81c902b2004c5d382f90392036c06c87a71e4a1d9c1298bab175a05cc1c08283174a2ea407580890426133c36a86351dfe2efa6a9c0131aa3095c5d34d4f83c607b45d2816b1741353630886a70cbd352e07880ed19a32e948318ab8927f33345d7478d8ca2092a009c013174203645d6830f0ba1004e06c8f6b05e634fc55c801306e205ac03b8bbf174a077c0f282192012399c5dd893f0c6a2ecc5fe84830f5220141f24113890a2efa009c0d92012044c5de864b177e1e340898bbd0c962efc3288bb3090a2ae47b58bb3177e18d40e482f302b21ea440283e507ce01d4007801317a60aac1528cd1175d044e55c80d904b22eb45d585d1061e0c2c5d081131a8b0e045d24d41957234fe0638f989a7b2ee4786817703c22e921b8c37102d61e365d081ed175e07bc4ee4371974a078c5d781e513b9044e55c80eb175e072406c80d3019a044c5df8d37175a08642e890190f1a0c4418382f30c6a194c5d9870108060dc45dd81eb1746399c7b190110f523c945d888050ef20e9403c84e7000e21541f18bb708fa39f269bcab91a6309645d54113957203ac5d78113174607ac4ee478d81b21964804437181d6072406380d90806120c2a9829d05462eac5d482e185060b42089c3711572044c5d9848504321e32089c21902260dc455c878d08f612045db8bb5074e072406c80d3035a2ae42e882f320222ec402c8ef914960b8432a8ac68f1b044c04381c901b21e321b8c2a505560a7c5d48baf06e22eaa697c2f304910dc67ee83710fed34a67808ab899a333445d44d25853a0aac5d58bbf0212123c81e4d2389262eea690cbad061e3f7268fc749177d34763a48bae91ef076402f82f9001a3e7c7c687c300220912006c00b001a23da688c297055e0ac45d38baf04260be412287a51179342e5df80dd019211ec2428487176e2ecc5dd83eb0c2213dc2db84ca9a0b20343dd87910fe20bcc18788891f0a2e841998ba302d62f4c5f7810d19e50c660e681cf17420c645d74cff82122edc23b847919fe2eca681c16b02c62e82680c2bb0062049c6808701158e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbe419b80710b6a061c24184770aae2eec5db8fc709c63eea092c0ff174e08440928005176603fc5d3863b002a2e841568d11175104960028bb301fe2e9c31d8015174204946a581210cba2eaa092c0ff174e084400a8ba101fe2e9c092865d975a0b8e17c8375175d09a68158bb4824b001432e8bb2824300145d9801517420434012802b0026038407780df176e12342448bbb0e622ed207fc031024a04846a580ff175504860bc812504d200c409085b484d300145d98015006212145df82bd04a20b8c0e5c4e3025504960188125057633341244125802a05e45be8031024a03bc6a58bb717563d4413482e306462ae41c080eb174904965d78125177a191432581cb000a2ecc5df865d890a16d600a8ba1010e074c1b0c10d016e3e320e5c00517662efc24280151742074c043805f016e0434019803105e6072c5d58d4b049231047fe80dd1752204c19b81870aae13da092c179000a2ecc00a80250056004c3348361057a049423984770b6a037a092c015000a05e43348361057a01345d081d3010e017c05b878f1e4a049445e436196fa2f8432e86fb025501f609381290ca5001600a8ba1000a01f45d38327975a0be45d7816d06ea2eaa0b6cfff05e901f67ff8ab900fa001417980310ca23d446988bbc82af00545d080250056004c0ab407d806601f41f741579c1e04245d7903d05f22e9a03ec00505e600545d080b7021a007401880dd019611cc24b8491091609445dd8bb5176e2e9c0ed808b01de0be45d78bad1cca3c041bb8ab9009705ac5d24005802a2e8405b810d000a11cc24b849109162eec5da8bb703b6022c0778f8c800b00740028bb7009601f455c404b80962eac01983ef04a62e9c3288cf6809700145db803307de0094015801306c2042443482670ffe342a002c03307de18d400a8ba1016e03bc33a8bbb0a2a2ee40258ab90dc6055c786841317561e9c79283270ece1de45d38079000a0912025d063009605b45d246e38cea2eec28a801502ae3c9478687790cb63afa33ac0ef00660fbc31a84e3002a2e8405b810d03b611e47c68087001a2e8c5d381270ca5196e6a587df04b22ec46048bbc864f00c40098361055e0c9a0abc0151742043428a8f0d02ad0d8600a8ba1021a00cc1b082af05620ab45d38baf17520fbc31a88ab0c831e942674361802a2e8405b810d00660094015801301be21a408080e1020a2edc55c8ba502d607340a98bd31e4a021c0008779174601e40938129082a3c8c5de4327897a2efc32c824a83970abc092c0311a5d048e7c6812185e60932038c7b30fe20c9a00ac01500e22efc15e8ba7003a03241598bab04a634a2038c1cb002a04845d18087024a048c05b864117560abc5d3867500e2417c55c8257177a0d847908bb286c32e9c03084851ffa0d46075836080e319d400a864117560abc5d3806102422e8c1588baf055a2ea419b812306a2072c04380b70cb63ff43718bb30c76417c55c807113891b8e00a8641175604841588baf02463ce44ee467582422e8c00a864117560ac45d782ad17520cdc1578ba7042602dc7d5826a8c8333245d38641157200c4091812504b22ef45d6830f049a193c6354641802a032455741cb802a03740908ba3004a00ac0e581d5174a2ebc831867505762fa455c4427861a331a00ac015175e109c5d3839b999233645d54015884e2e9c03081211746021c05b81d5002a01341cd84730932126c24a879317662eec5da88170abe22121cdc015084e2e9c092812300560e6c3208bbd073b004c12a82571756040455c439b8dba005217dcbab05eb094c55c404d804a00ac00980e101de037c2478bb6802b00940158013177e005407080ef01be2edc24689dc802b2efc0908ba303aa109c5d38061010e02dc55886e30cb61e447cf87671f3a32dc5d9863b11de1a2c1f38bb1002a0e741cd824505f60bd40268bad0ec62ae44358401080601dc3928bb9177a1ccc4f246e38e3a049409186110e01196e0918121090e12145dd8f391765109e66a84268ca7195432d87008b6b2edc08481031a6d0aae018824a816f02dc2da893f05c60aac1518bbf17521a9456345b5816e0a5c213c03104910c761fe8cdb157102fe3988ba08177194c5b840b7974e0a845d482a7175e0c741a280330056009400e88d505522efc01886a5016e2eec27187d10a5204aa05bcba705422ea41548bbf0d4e2ed41538baf063a0d145d1833305362eac01580b7004a19d45d286df176e02fc05d810d0b92157c37187b5106a16d218ecba705362eac009802b052e02dc1538baf004a037c1508ba900620b3c76a40b7804a2e9c36f8bb705422ea414d8bab054e2ebc1548bbf016e0a5c086801309362eec213837306f60bcc1718ba506ea1a942e48acf063a314c5d0442785522efc24a8bb509322ecc1cc849b17760a845d482a7175e02fc0868333068a2e8c2af86e30f6a205c21346df85522efc009848f19cd1a4e0ee8cc7061a2eba047c257011d08961128221006a0fbc24886b28c9b1a4c3428bbc897b11ec2428481176e2ecc5da809310d112de0ec816b096e12f43b98f8b201912f6077807907fa10542098bb3177a2ee409b8c64896f076402f80ef0002001c00181530f523e4c80c88050c6a21545d98659177e11ec1558f9e892701845d480890ee620345d683db975e) (ReplayFast.packedGroup 6 0x5b615682e082b70b4413b81c882b3348c5da41298252064a0abc47707e24262092c6350dad048e112878c817b004c24b80bd055e040442c40bd8a2a125c5d585270a4a2e84786865b0ee63e2c126824b05e60aec0ac81d9175d00965d6812317560a8c044812101d60bcc18780bd17422edc3d18109055e004c23984bd207a00945df412385460224090831901d60bcc034805d000a004c12c8bad177a0c3c6828219174211cc091815b00f204945d8805902ad056e2398069000a00e401f8bb102af292c6048bb508fa2eca091c77302461fa4094c333111104961fb840d0daa2ecc5dc85151775048e00280130ee61de43f487c11f0a2fbc6798ba2824305ac67041018202156a081d079177504060828ba502122edc07fcbad017b0bcc187830b060e2e8425b8bae816f121414f8d4b016e2ea404480bb01732ee42008f8909fe2ebc1878ba11e1a076423540b7a04e02ea05ac1090c22037424482d1110e0a1c359407182c6144c28f8308801f003c0818ab900e22eac5de848f1d7e032432586dc801f01c45d58bbd091e004c040800f174d020615e864b10b101c624781090566131c02d8bad021222bc36682d080b7131c2cf84ca809b352c1a88baa802b0424133400d9572003400a8bab00d62ecc23e8bb5175a0354062847305a20a3c4578efd089a1322006c025002600341599058804b0014016801b005e024c0d68bb5177a11f45d9864911bd00560348ebe801b2e9455c8bab001a05ac05c80bd08e6094c5d38015175e0094179804d0b86176c626820117721b7400187bf0cb2192c3bb8bb318ea07ba026c2f3174a2ae400680bd08e6004c2e0804d174640343d387f11f0a2ea435287b9060e2eb2012cab9001a174200acba51572094c5d3800d004a0054026c1a9176a11f45d986590a4a092a00ac013001a399c5d18015066633341b94025829a11cc00985db130a300432c8657176611f45da8c930a61005605e84d30aae016c42e400d857a3afa002c013005600940198005176601c45d1800d08e61214241847d08ee2efc5dd8bb5176e15c421b81a9130a0af41598ba71756003e04082f4801b01c45d18015174202dc08680250056004c0068bbb016a04045df8d3f0936037c0078bb71d7241bc0818ba517562ae40b5837e801f04045df804d174e00345dd80250056003c5d29063172a0bea007c0b5001a2eec0078005176600545d0801d0ea603fa080c00d177602d40078071174600145d98015174200740128101175641bc5db8121174a1d4c7818ab8824302d40068bbb02022eac00a8ba1009a2e9c00780b7000a2ecc31d88f70249040602680bb99922e9a05ac04d174e00145d98015174202dc05a80bb177e18ec47b8baf0562084205ac0dd009a2e9c0068bbb000a2ecc00a8ba1021a02d40778d4b176e2eac0ab82b3055a056c5df8ba90f4e18ec0b940bb809a2e9c00a8ba1016e043415f82b9175e2ea40ec82f920a101360908ba520c62ae405d8635002a2e8402f804d055e2eac6a580b7056a2ea404482bb175e07647cf8f9d00e22e8c0948127000a2ecc1f2871d08060402090c04d056a2ea404480b7055e2eac6a580151742017c15d8baf03b23e7c7c9810d003a217407f40bb809a0ad45d48089016e0abc5d58d4b002a2e8415d8baf03b204340188122809b00345dd8071174604a40938015174202dc0868031001e01345df80bb1a7e09441798f8d03b234045d7404d809a00145d9801517420434018812115720ff4155863507ca2004792824905e622ac49f412180e22e8c0948005176600cc00e8025005600c4124824b15d619145de905f0bee2eaa080c7010c8a2ef2026c00d1776003c00a8ba1004a00ac0098bb7159612345d280df039a040c55c816b001a2eec0388ba3000a2ecc00a8ba1016e0434732855301160fdc5da8bb10ae23bc2007c0250056004c07080ef01be12345db400d806200345d3804d057634bc0068ba7009a0aec00a8ba103b600145d98071174604a409380b7021a00c45fe87a9100a04047c680890116003c5d48bb507ce18d412886a906361c02080c031024101360068ba7006201340808d4b17560abc090c1210c6a092a080cbaf021a00545d0804d03b602dc7c68d3f1a3d01360068ba705e6005400285ab00e22e8c09480310ed20932006c01517420c9c0b68bab000a2ecc0268bbf0c76040400a8ba103b602dc0868121001a3e32080c0151742043415682b117522ebc17c864117f901360b68bab002a2e840ed80b7021a0acc0268d3f1f1a040417c8187974a04961bd8bae820305b45d582b3009a00545d081db016e04347328f8d05c6311a07fcf37157101c60928baf02022eac03880ff174e00145d98337024a2ebc0158101175601c40128013002a05e4019801d030e0bcc1b988d50395061e04380151742074c0808bab1a960d82092c101030e2eaa080c125177e00545d08087000a2ecc05b80250056004c159804d063a037c080810502122ae45d28bb702d611dc4b1431d824a2efc00a8ba103a6021c0028bb300be02dc2398495091e1e4c5da8bb7100a0e6418e83e0866f300c17a418780e2352c07f8ba7002a2e84441800517660094015801308e611dc06f8bb702060bd2038cd4b024a2efc07f8ba7002a05e45be8ba103a600145d9810d00260afc15c8baf1752)) (q (ReplayFast.packedGroup 6 0x2e9c186851d175e2ecc0e782a707fa13ea012c04b174e00940318015000e003c0828ba501c23ef455c805d175a0c345d781cf054e20340448ba9009a1fda031c00719fe003a026c04b174e009417980150fd2001c0078105174a0ccc1b38baf039e0d92025ccd5004b003c0038fbd1572012c5d381010e3a0092025c007001e04145d2804b1766149c5dd81d102122edc23c851d1772172c7de8ab9082612a400a80e100ba288c4a5823d1019012e00a87fb000e003c0828ba502122edc0708fbd157200141fe84770d162ffc5df8bb50d4e2ea4150855303a2040a012c0150ff6001c0078109176e03247de8ab9020218d43c18523176633fc7554015800e003c7de8ab9002a2e9c080871d004a2ee42898f611ea200546714025800e3ef455c800f002a2e9c080871d0ee604145d28109176e038406280c3000a05dc3ef8bb11fba086418b83a4802b20ac3b98007001e04145d28109176e03847de8ab904ae2ef45d680151772104c0bb85cb03de1f7c2a68039176213a4196862f1752408c1508bb308ee154c21383da802b0014009873300e2189c308864c801f2eac05d8005002633540b14007800e02ec0038fbd1572003c14b82bd177e00545db847b0dc200945d9884f024a3ef455c80071a96003c14b82bd177e0ad45d48015176e00945d985f7177a11ec0448bad1fc202e2012c015176e003c15e8bbf01ba3ef455c8025181219445d88d95009a2ed2012c0071f7a33e200ac0071f7a2ae467b80151766194406083ab09fe249c1118bac802b003c012804b019e01a40028bad043213fc1888014804b012c27f8fbd1572012c00782bd177e0ad45d482bb175e03740038025174a2eb405b87330bde1a7c262404b801e0af45df82b51752022415d8baf052e03740678069000e193c322824700c62ed416f8bb1072a012a031cbbf175202241cc804b8c6a12146a58fbd157201740028013175a00545d883f700c60f8c5dc8f9d00e23e7c0ec8ba0802b0ba41d2400f80d2001c6a58fbd157201740098015176e3e545da808b00962ecc23e839904b2003c5d68bbf20123e242e8830f053e18d45d78ba103b2259a025c015176e01a4009848b01be00bc0d68bbd0ca2030200ac0071f7a2ae467b80071f7a2ae400a8bb308ee402431a864b177e0a7c370884f0dad005632881230ca2004c24c8858800f2eac00a8bbd000e012c5d386512031012e03f8bb71756001c0358013017e012c23d8475177e2ed4159809301bd012e09b80bf02e62ea415080891f7a2ae45d6807f176e03bc5d5800700d6012c02e80131f3e1f0c26782f3016a2efc15980df11960dd446b40b59756012c0b98ba9054201fc5db80ef1f7a2ae402e813701123e7c3e184cf0f22401410980b5056209ac1af8bae826f2eb45d5837507b502fe0b98ba904260a847de8ab9175a01fc5db80ef1756001c02e80dd08e6125c24c8bbb177e02d434981db174102d60448791200a056a03fcbab002600545de8007091602d403f8ba6816b0abc328885880ff0054003848b0102003c5df801300d61ffc5d482a500b619f421c804b04260b4415880bf175e113c22d8bb5176212041cb8425102220543e190051d0e133a003c04b002a2ecc03f8007001e2efc263805b016a10e42428fbd157202fc227845b176a2ec41fb842520820f8a05ac399072a2ed416f8bb08103131c02d84cb0d9a2d9a003c07f1766012c0098bb7000e2ed40408ba901221ffc81e8ba700ce2e847de8ab9016a1cb415381e4816b07340ec818681032ecc0258fbd15722edc0038bb52056200c3b38081174e0a8426780b50e5a0bcc3f98ba08103097c003807f002a2ef4009813701021aca003cbb700fe004c049903d174e2ecc0258007177e0acc06f80671742355405ac4771f7a2ae4077805d175a0dd45d783db05f233a43e184ce800f11dc7de8ab907fa03bc025805d000a004c1548bad07020dd45d28baf039e05b45d4849319d23e743e183e30c7a001c1798d0300f101fe5d9903908e6012c00a8fbd157201fc5d38851174a03ac0e48bb702b22efc24d8495016a2eec5da8f9d01161cd40f241599f7a2ae41548bad05060dd45d483db02fe1cb40ac41c99f7a2ae44288ba501d611cc06e80d701a20174009800f20b2122436f8bbf17762ed40e8808b1f3e3e7480040b59f7a2ae4007849504d22eda03fc015177a40643258bbf00fe02d45db407f802a2ef47de8ab900fe2eec0bf8ba9188221440d4c0ff174902fe4578bac809b1274240803f08122b041df861b0d29012e0258ba70c6a00545de804d1c660b445df82ad0c762ecc34a8d9500f5013600a804b174e0b3431a8bbd0d2a01345d9863b177e0a0c77f849500f5013631a8013009a125c05f8499177d02fe5dd8cd91a39013603580df005e0fba025c6352031005600a8635009500567de8ab9002a01a46a84015835a3ef455c80050026005412b8ba7175a40f47ee821906223e242398307009a0e945d880bf17661fac0908d44817f2ebc5df849713b9023e7b0824a802b06b400982b301be0054025cfbd011e2ae200ac013035a00545db8fbd157212545da8499176640ac402877b09362eec20a80ef03522e9c32b80bf1a4201e45d08bad0702012a05fcfbd15720014001803f17623f7410c83a505e60c5c05f41a99f7a095c55c41739756) (ReplayFast.packedGroup 6 0x7666408fbd03b22d6a0eec17102b500466408f3716b600440ecc171017a056e0b181e11b05004679b8b5b007a004409e8139033a043c0888ce50f963522008c2771e6e2d6c01e87990f02056c6c18011181a038c04c819d034630446a4401184ee3cdc0088b5a82b71e643c082771e6e2d6c3358c0d00230a241468dfd1c2201bc03b825904a639c46e28f6d02b609347228e730ca2396c20084851cda00440ee81d91cde1464672401181da017414c832903ca1e6c008813887cb0424265404388da010c23343e38862000a1f0c699062d0f762c38a6c84eb006c13a43db8cee27da1dfcb3313190eb6043855f08fe20ca1d4c1a303010e6677a8398873710f41cd439d89ae367a1cdc4751e690e6626b8efb1b3d0d962a783651a4d0e5e6318bcb19850dfe26f837f0ae90e568328f6710f10dfe26f8d9d0f9614b21b2cb650b6e22821b0c67b0d0e290c1aa89f486b300c42bd4351824e0552135c6bd04d50d1e2c184f0866f0fec65f432d885a2bda194c0890ff106060ea8180844b042411242678eae099a193c6cd10c90a1614288e286470a247a9431d8b4625f218dc0ed19150c6638e8c34836f165c62f404f836e013a18bc6c30941079e26b8c868337079c0cd431181fa327a182c05f06090c3e2c68444861b1b0448e424182ca0902185c0f10fdd0c2635e8828860f1aec49542fb8b3210a217ac39f0752142a179c6ab0d6212642f242e381f20f72170c0551ea90b7e02983a108ae0f42166c6f709d902e605c88eb08020fe41f98b72817302e4166840d080a2dfa166ce8d08262dba05cc0b91d1d0aee4898e5a856b17342b1849d083e2b0a157c58b13250aae2e98d61107d0aa61ac8790854b0d7c43d40a78d9a0d1c05388d48547116445742a18eae16846e18cbc853f3dc4393427f8b423d1a135c58f117109a638187ac84cf1684651426586ae1aec3f3425185aa41da05cc0b91d59091e26c88c12159041e08384c70be9091633989f6844b123c265422386ae025c2c987d7050108862cd818f12090846382870714c907be35886ab05721b720f2c0891f85074e29881190a55023e19183250576023a0e5c2b105a2031c6f241c989b6137477641ad895e28120d4c6010dd624043564187804a1bec369417f92e629a41db8a8e82eb216c3a841738e8e1b0c3638027804e006411a416f8eaa262a0adc64b187105660358ad48063064c0aa81eb0ae9007e00f80310295055e23f842282a7015402881c4826f084c7618264823f047c44d41298b7216b4092c48b0a65013e07c804f0159048e362896882431adc3c441138a762faa081c6b9183d00a61dd802882030f2419440ff85ae218a077c2d706560e2c1c6906d064102fe2c889f0817b3394640816716b502ee5ae80bb186205d457c40bb82de05a456e40b991d610245c040b782123c1205ac711163902861ab86c1088d01fe1ab86c1012e164c13f40719be20be468a40638dee051c026cc610762188a025c6c704de1ac2012c43120cd005601b8ecf07823182009c7430e82119c23780fd0155003e36680a0801b0afc7e8400b98463f72003c6dd092a1ac2002c0eb0ea5000e3628886800300040018ba705360a9c0f28baa8007000c5d28001000e030c7de8ab900262ca45d7829d1a4a2eac5db80ff1fb9000e00381051756000414e8baf05360012000c0030002002c5d98007019603240618013021212f45db8bbf001a2e9c1ce8bbd0c923bfa001c001000608445d3400d80162ecc7de8ab908f211ec5dd8bbf0cb202f2005c00f1742001c7de8477090a120c5db8eb9177e00345dd40038432001c0648fbd1572092c0018bab04b22ef446c864b02262eca001c0070192004c08484bd176e2efc23b8659176500060008003000b2ca45d34003873600060078ba1000e03840658fbd157201745d781d9000a2eac0848105176e2e940b58001174e0be412b8003177900060028bab00023f72002c0011f7a2ae4129800504322e9a002c00701923ef455c825304922e9a000cbaf000e03140028015174e0094044808b17522ed4110800118322ec2000c02500160004179800f1742076400380e11f7a2ae40258bab021204145db8ba5081205ac80d8078809700940438ba301162ed40448ba900160bcc0078ba103b2001c7de8ab9000a004c0258eb9174a05ac0a98ff10f4e06743f881288097012c3fd800701923ef455c8259177a409c46c806280973ef455c8409000e032c40f8259177a409c5d6864b0c8a1c7c1838bbf0e0212e42b9843907590096179800f1742076400380e101923ef455c805d101a3e7c3dd8f9d1f260134012804b17562ec412c8bbd11b24024031cbb30c6a055a026c00f1742076400380e11f7a2ae402e800500262edc75c8109174a2eac7b187ef174633d45f7404b800e03140618005175a0c1c1888219074900960038fbd157204140d4401585e6003c5d08baf03b2001c07080cb1f7a2ae402e801504ae094c5de8bab02122edc001c025101a3e7c5e987730f86000c00887df00f209145d883fd0c6a3bdc5d94025800e04245db800f174203847de8ab90112002c5d48153065a3c945d887790fbd00560078ba1000e3ef455c816b174a0414559400f800e03847de8ab900ba0014009800f021204145db8ba5002a1fec03180251a0605dc0908bad1772))) (q (q (ReplayFast.packedGroup 6 0x19c38c8aa880d31adc5f340658d923b7a013c7571f51006644e88b1002e01a448580190efa150c768886d10de209401389490eae2554032877f0b4205ca032c7570a861c0c1a385911286165413287470d8e23ca013c8b100321df42a1801700d2242c2e185890aaa3b4443a884100ce019475d85ab0b9e07d42008710803322c400b831f129210dc4cd82cd0a92035c06a80c50032255426582d1004e0c1c16389390b460f1c23880ab028e1a7c1f94437846222c400b894d0d060c7c034890b1292187c43688470e1e255434d86b71dca18ac300899712a10c7e3ab859d02e50b36361802680d322c4166806b00ce135c39085311a1214dc2d58bf100ce01a418f42cd80d2019c3be831f0a860d6c16687c4885b16ac13344298d7213ba213c8470c450b362d5832b05990d761bc8746847b0b5411e835d05fd10962d084238eae304a200c06700ca0bbc57443f98b2e343a1f9c06700ca2d3c4b68c7687cf1cdc0d2896a87bf0b644c042cd80d601a403382cd1a1105ee0a3817b18c10efe38a8b9086a3048c37d8cae83bf063c1a88cef03be26621a8c6ff1e76075a02bc05712310d0e05485a70aae16ac39e85630aca107c0bc903f001d066626c819886530ca45cb8be31d610cde37e86f90dfe198c4b08be0830b01640c2433586a60d544f342278d561ac415c8226865b03741b9432988ca0cdc5c242cb8b4a1432002c827171e3af47548da3000a343214ccd931ab2067c647420384061a0c1ef868d1501080e14c820315110a6633f83de851312446494279862e1c52042c08501162f72136cd7d180a06846a142598e4214c44c686ff04250876044808501162fea074c0e901e62fb210dc58f07761122109c9271705075e27384e5006d073667d8d13179e32c461f8d170f3e34320a6c14d039a075c0ed8d2a83cb33ac3328cec83c3118c591404b809612545ea41df886a23520eecaf31616073457841d98d8e186413686ac837f26545a9419b84de420a0c0c0910bcd056e0f48343198904de06380db099504d641e8911195d049e337868313fd01e603c83ef1b2a1abc3a285bc82230efc78740f983a2076c66140f780be018466740e78b26163c4f740e389be14ba056c6850d2239d203cc617086a1aca008ce07184a09e471d400b990201e459e800b0f96352408880871eb20bc481982dd002238447f187f71fba30346fe8dc50426018405680d3a042058a056c04105ba019c13b822f155a0e4c3af87810cd6056a008c2f105ba002c7ac80111c8a02660f6816280230bc416e8f59190201e459e800b0f96352400880f7181a068c0c08dfd187a3e92008c2f105ba3d6403c8b3d00161f2c6a48c81045e00440b180c703c23c046c185ed16b5002e03c8b3d19ca02b4005808d01f202647088f5905e2014407b88b50dfa087413b82890526034c6fe8d4920ca2d6c05e80e3026e371412482bd0d59026600580791fc5002e6408c0d008202b4672810f00f22cf4005827705e20b746088d490346049c70880e70131049e0568079167a002c17882dd182235247ac827719ca0a0c7ee81bf1bfa37141bd81371c89002e6408c0d008202b4672810f00f2049c708800b1b8a06fc1bd8e4505961e843e38135034635240ef819a837f417c05e4127815a01e459e82c1024e086c7d28ed50192036410787570715066e19a82f0824f303464080ad00f22cf46fe819b03463524608812705e1066e13c80e719020104672810f013302643c08799026a418c05e40f780f2014407b80aa815b32046728d8302ca01e459e8f5905e2066c606808d00a203dc7f180ad1c22034c0788d49033e41945ad803d03b2038e12980e31c89066e0e68165021e01040d2815781ca3dea03ccb3d190206740cd82f11b060b740ab8ce502ca01e460681b3008203940ec8e4480f3419403c415780f2066c59e9065015f055c0df40798336360c7ac819d19022d6c01e817101d602bc72281d900f233920ecc1cf021e3dea057c19b1b0632045ad817105e20b7459e80af036706fc0e3859b15a5066e83181b2815f03dc24f8e111eb23db46e282f105ba2cf4028808d03360e443a087430eaa070456981e906e6035455680af0462095434d8e70815f01440c280af078610b456140f7819203ec07b8e1116b63d6417886ff0df21e0c1298dc481a733141a880d30b320cb455641b396b606cc7ac8079862a01e20d9c0bd03370bc416e8f59033a3204102816319ca043c0ec8d490366303402081350f2a3e2c8318b5b03362c9c72241d983b2418c5ad41d99902043c7ac819d007a04d43ca8f8b0f56066c72287af1c6e37146208dfc83370dec708825301c73db46e2407985e20b747ac8c8103ba3d6459e903300ce32046a48111010e00f402e82f105ba08740ce81350f2a01e407180ed181a3844028800b0fee00dc6e28dfd07261d6203ccc81007a06746a48111026a1e6c3bc8f5920660bc403c8011033639b40ec8e4f07ee147472d41d9843a01640ac82351cb618bc2018e70833710340f280591c9d055e470819a802308bc0088f3716b5004600b82f1045e3d6459e9033155a0e4c16e81d9045600442748231190200f412c8e5b07ee393c52583cd1cc610e400787cb1a92056c6408111033e41e409a8e6f0f2a1fd40ab425983ca147473641e58802103472d81591c9d) (ReplayFast.packedGroup 6 0x5420b4ca43148e1adc1344151817e08440a8870f04ca0b545f5872b06be21b43f18c590aea1adc534816914e509965218ca7148d076e06b81db04bb0c1c1b0835513f1076e06b81db04760d544f7823d8a8612ea11dca3d0437150c4e141db81ae04b438781db06be0cd41aa877113de27d462284370eae3b844f641db81ae04b4387872510da209451e89eb147e0d1c4e1412d94360d544f440d78406084406b812d14d62a0c5448a2b149229d438986b705aa0d7c268858310ce3ec43b18ed70fc216bc300874d067629f4367825f04161d5c35686c5043504b606b812d0a6e14f413385ab042a08ec5e1416983b61dc20a8ca29144a15ec454412d842205443878725025a05a41af870f0e4a21b43f1821118b208f45348a610eb6156441c423d85aa1c3c392886d0fc60cec12f82111dba1d6c367847503b629cc3388a710c223a020edc72510da209417b85830aba18741344169947a291c1328a3e825b21b4417882514ca29bc2c184d115ae0bdc47c8475025a0ec41f9847682a308445148a250af620e2070c20b205e0a8413340d78e7a03845358a831456292453a871306be0d4c16a84d11426076c4478891104a20bc06b87dd060205441a1898909ea05a44ea41db971a278c53e40d794d61344541873d0e7620944178d3315ae0ec406b812d07e503867ed886d10d621d476b88410b6a03840ed82150477414c2a1892c842b287c2a189be83b717041af882f0e7a1cec51e8a3f1a6609ac26883b11476169c3628b67148216bc15a40e181c225640a8c53704ce14f208ac42d178503867ed886b1dae16d43ed886d104a1cf439d85c10e1e172c1a982d5060a21dc17f82370d3605445308a09128a34cc08a875b17ca08f411d904507620ef41d9898703b629c436784870eba169c3668639155619840708b670922132a0a8c3531fb621ac76b8151140e2e344f18a6282a308447ed886d10d61c3c3ed82d505fe21dc1828353104a1cf439d8d3304d604542688ad707620ef41d98215025a09740a8817e84bb21ac76b886d105e169c1f98b8d0d8a17320a8c70f1fb621ac3ed88730f92112449d816702a21d6c12e823d0ebe16cc1648f9e87e7169c1f945cd96ce282a2e5ca3d147e09ac5c68a3b14821b143ab8ee88b8320bc412873d0e76287c50d8a210af234cc1a984d115ae169c1d88a01025a0fca2daca43144a29bc1af8353171a28344f18a768aeb229453740bf817e15d44f74251842229ac5418a891456292453a89fb017e1adc128458594521374454457b943e160c510447590de21b410881df108611d45308bc514a515e650f8a29088e287223bc47718d22a022bac5910b0e29822b9c6d90db6037a224c1df042227244e989cf13aa271c23a84488ae322dc538412793ee049c386456f944616045104567876232922b2c4d709f5158e4fd89a70a9227ca2a9c5870b2629522a8c58513d915364f4858d1445141e4f5858d148113764f485871441136e4f58587147d11f623e85930b1a295a23ec9f30b1627b219cc50b09ba136c117822b006d077e0ef847d14b1014e0e380531bf5013e104804f04520ce2035c5a51a8e141c26e806a887f10fc298c531087a10ec60345319c9a1104605443f981a398c21f8e4e80d701ac0e240578b4a351c283850d09ba136c1e8805700a601aa297c72b10da211c16c80631166180426b87008a0b051c59e42278e0a22dc41c8a5b0b0a29c20a2c5a50a6e135c67e8505028a41340e9418d8da610c4362818d018a089a02bc05707a114b653c858114e1149e34d82031ce907b60f685348a4b0ba40c24307860e2922291c7970329144e4fd89f913da111c41c418193ee15bc4f34017802e060212cc01704b1084e00b821285c3005c17042f3802e0bca0e4c01703910a8600b82a0814f005c053411f802e047a0fdc01703f513ee00b8982874b005c1d244f9802e3062006c0170019005600b801489e3005c30744ef802e2fe2276c017173104be00b812e89cf005c5e344e5802e30da267c01716d1132600b8a4a898b005c5af44bd802e2b9207fc01701fd12e600b8a30896f005c55644a9802e261215bc017056d128e00b8f908943005c5a5449f802e383a24dc01720dd126600b8eec892f005c77740df802e037a01bc017006d124e00b8ed28437297c35e80d70b420844249887f025a14dc3f685ff012a127410d44938422297c06b87d8890303145ea447d8d7a1adc52e447b89860f34222ca8914be035c2228a7c88ef1afc35b8a108893111c22444758b06163c52a44718b22163c4f6446b8d8a10c42cc88cf107911962c8858913e50c7e054886d112e211c18f44498fce2fac42486eb0e1e00a450e44478cf61cf41dd84370dd61bb445d84f8888b12bc74b443784d61e1a200c78b14ed0fce0548aab038a107c2b343d78b060d1c09887b6817f160c05f43458b4e0f5a18fc6ef0c410c1e521867b148d0b361a98355142631ec4fd4273945219ec51542658b0620e2110c91b14c5077e35c86bd1501075e1728273069105ce65785510df605ca0c7c017118213640c7814703be1b4c11041738b3210c40128c7d0af1035e53589891505035600b81d7185200da062c017094501b620f844280d72dac0e34067868a065a00cc01702862af200bc019066200640238017003201b42d5894900d6)) (q (ReplayFast.packedGroup 6 0x5e412f81c5038208e4105852d0c22035c35686c5009d01a6012804d016a02fc8488147145209cc35b812d0e5623e443688470faa018c034835b0142280404a8a230ade162c26c8a1d11460632050c025009a02d405f8a290e1642440a385a5014101a65148f4b144615bc2c58068825b051c2d28974817f080c512835f1fb62f0c436886b0b563d2c3f18ed714ee3f2c5c68179047229ba05ac04d004a290c52383070d6e02d405f89c30a9209a4520857f09b6048e3ab8364817f27ac50d870f04ca164c26d85071a7228ea05aca1b0e1e290c52386b7060e24a40268025028e041c29b82650e5621b442387d500c6048c50180b506b6025452085810b16135c51f8a3b18c20f240c6409591fa015c04a82c1050102d605f80b5147d048e0a385a5148e24a452180a18ace0ce2026c04d0142048c19a835513f227d434086711dba27dc36780d68247009402689eb13860d5c50181230a9236045204123809a0c1c0128fdb10ea21044f583571406270c5238d8114823d7c0fb85af0b560abc51f84d7195e28ea06bcc9b0c2201b634d806b9882267202bc7571f9d013601280a10e1e1cec0a3806d01ae0d4c02685370596015c03583b101523294508404d86be0134508869b04063da43b786cf150a1c743088151193501361af81470cf60a943958f6910da21ac36788471dae018c096804d1412048c53841519882197a096cb8d1e96282c53c8123993618446208fbe81af0094050806d0e1e1cec5238307020e14dc06b404d89b2013205ac14709b231841d8872b10da20643b881510b5628ec0db841f088602d2083c1470ace0b2a06bc1470e5621b442384d7009902fe395886b1dae2e3405acf4b148101b684881470b4a2a04521835306be283419c83b10ce233f47a5853714ee3b442a3875b10da1b3c2d585af0fc6206453782a100da06da050c73b004a28944878a1b04e604b41a985a51402051c19c83b112ea1cac213886c80d321ec7b486cf02d1009610880bf016a00945358a83151228ac52486b70e260d7c06b87e51f9632140bc825f00d227ec2c8888b0d9e1b445438611030e1acc64d898914be107c0508a1280d329ac35b871306be035c3f2859b00d1035e44a873f0e9a1ec42c786cf150e0f8c52f406986be1c4c7e5817900d216245b28a7c80d31adc5a68fb0804b080c06b80b5017e084401285370e16048c0348a65143e29a41af86b7020e1f9444a873f0e9a1ec407386cf14ce0f8c529410793de3f2c642817904be041c073818714a5041e642825f1f9605e41af8a691f62222c43085ab0d9e1b4440d8a670c221acc0c38c9b08661ab420f8a53140e1d043a2830f020e298a034c0bf01ae02d401281230a6e08440ec81db043601a4440421b86be1c2c35b821b0fca225439f874d0f6211c42c886cf07c627da10dc53b1f9605e410d859104d1086e5b289f283b714dc034853883b314dc05f80690801048e29b853f00d316545b285b703fa0dfc3e583a70a65009610881230e5621b43f181d900d2287c53489ef190a1adc1528c2104be299c0738611004a294a034c72b10da1f8c385843700d23f2c642817904be076c0c38a5c83b70d7c7b486cf0e5621b435b82a511f22f9c4fb83e308e107663f18a65144a27d47e58c8517ce05e412f818703bd01a6514806913d1048e5218a3d148e27ac35b859111f1035e10180bf03b2035c05f80b50246076c5348a290e161cac21b886d14ba1f8c7e58c8502f2097c0c341db8b361cac436886b0fc63b5c0ed821b143d076e395886b1dae21b43f186b711f21c2c2cd84370b12076c10dc35f1f963d3c0bc8b4c83b7288c69c8a1c824729945408a2504a20d7c15286bb1ed229fc47c86cf0b1e18440918a5882d3289c1f18a1c81af02d405f8a43147a291c183821b14361c4c35b8beb086e162451d8d39148102d605a80d714920d544fd40d7816a097405a812d017e035c1aa835313de27e44fa823d06be1c4c39582a5086e3da43b8886d13da1b3c2d587e30b320a8206bc73d0e76290c51e8a4713d608ec22383570e5628ec501886d10ea0c9c69988410eae0ec40b440b5817e035c52481d9040602d20ecc53d0a6e16dc13340b586a6284c515835f0b3631fc0ec89d50aaa11ec0548b4901521b342cd84310d96003c1ca813702c6421405d81b10169076634d85551d1611ec1bc82cc81af080c05f81db01ae14dc10a835f022a14f206bc3530b361cac43687e304a2035c4a08a1f14d2281c16a835f054a3da43b881d914cd035e395886d0e160d4c39e873b086e34cc1d880d7056a284452e8c7b0d9a1d5c18f8a7a856b0d7c3b885ab1ed21b3c395886d0e1610dc3f183530b360a94150c35106be0b545028a5b1936097c456834081af15e406b8a0084a31cac43687e30b36253c5408a25141a0b541af82a51ed21dc453f81d98d9e16ac64d81d90aee097c06a8341014a050c44c41db948628f410d8a1b0e1e1cf439d872b086e21b443a8a3b1a6621041d88d3902d3290409ac73d107a04d423586fb091e048a0a8cf6910f61b3c1f18a4481af02a436540bf81ae02fc5158a4913f60d7c1aa8250817f080c0ed80d7017e08440a8816905420ad417b8a6914c227bc35b817d17ad0bde2a189d306be02fc35b88670fc231644e5817d09750ad65328543139d0a8606b81db042a) (ReplayFast.packedGroup 6 0x310418a80f71be2345402682f90b62243418540639fb621b4423802908ee048c012806b04d2018c23e80b111d9018e014847700d609a40128fdb0246018c0388095014e23240fe40a78a9e01c204ac5530aa227c2038c47101ce294a031c477197221b442380a701ae1b3c29b869b00e2018c0a3818f11fa089c028861112ed01c6312847480d7009416c8fdb10e61dac436802908ee048c39e807100d61a6c04a80d50da202fc071c6111185035637288cd01a9025626187030a8a155476380d5012a144c4f740d5835a282a05fc9f706ae283a035cfdb10da211c01484770246009403580b180c60514297406b804a048c014847700e21a6c0ce84c3066615142aa80bf1d8e39d405886cf0da21b840b48e3d0c220dd40358b9081631c2c14f90450f7a233407a829d06c611e447a88f10551027e1108a5280e3009465c802908ee048c38580e302061b3c368869b00e2027c0968149028202cc06282ef1952303c8348e0104f62674507409f8a9e01c60128123005211dc7ed886d013e038c081869b0da21b3c39e82d901aa01c44dd8095134e150c4f7407181620d6c5c884d518820c5403840b19cea2f0c74585ab06ea0ddc71e8da90b5a0b1c05889e70356309a081c75719721c2c14f904505820d6c5c884d5071e09c4103820d0a46037c21981fc81c70b6423b869b014e1b3c36880d71e96035629b81690c22035206bc20b0b421d5c38581150bfe0d6c24e805705821ba206acc65029d029e385829f208a0b04071409f8e7a21b4500809513d23d2c05f4029813e00a44fc8fdb10da1c0c01280a701aa09bc72186c705b22e44519835b06d2128c822842b206903560ef8b3514b9029e012802902461cec08188b7150900a604f8fdb10da048c01287030d6e00a4421857f10e61dac36380d701aa029c4fb8b670b1a29e206ac6c70afe2d9c23e402982461adc04f8fdb10d63b5c439876b10da211c01286c704de035c0be80291c86029c34889f714f2035416c8b911e2628cc4e8820f06f207dc6c340a784de390c3638bf319761b3c36c86db1bee214c25c842f05820d24053834c81ab09bc72186c70e7a29e453382d9172220c429d8d3314660da42518a7107620bec0b94029804a09bc091809f1fb621cc3b5802917e632ec08386cf0e86214c82287bd05820d6c2d5819b06920d3445a805105ca0b9c06380d5032900a601281231fb621b4423886b1dae027c06b817d0052130c13786b70e161a4452d8a7905b22e4411784af19de28cc1b48f3713a20c543748e71172e344c0cc8253049e0bbc0b38c6e82fb1d5c77086c716ce1674014410784de2fcc3678853208a0b041ad819b069a0e3c02882e281af2f6c436402984de1b1c0818b9106b61ec40d48a670052296a04fc02502fa00940918fdb10da027c38186b71086061c2bf870b01ae23b4083852e81af1b1c47480d6830f15fc63f409f804a027c0bec95701ad027e04f81230e1605f4083c537020d05f601281230e7614bc04fc123004a05f439d88b7013e2a120becfdb10d63b5c439876b10da048c012817d0a7a00940918fdb10da21cc3b58187013f32ec04f4187830e0b040c441878e761c2c42986e90da212740c341898e7609bc25888b702d105f639d870b205e1684105875702fa015c16088530dd21b4424e85ff0a6e027c0c3c73d0e76299c0b4888d1a6505f6817835b06d60da45e187b1022a16ac29b85dd0952027c0b4ca67088e296a091c2030245027e363826f17e6027c36c86db0972062406f4123804a3f6c43987c91502048c50682c7119a096c36786d1046e29fc3088c9c82a318044614123824629fc081c26f02062fca091c86b1dae257c3d840d781ae09bc081c6cf167e2e42071c35b00ad035e16c822f19de062c24040bf842a15e205ac1e31ede083a050c54f07390276232858d14c502561ab88be80d316dc071404f8b3e17fa026ca63139a29b40b28728804b00940268a83151228ac52487050d6e013c4fd835502d229d42cb806910ce16340918a7c80d30d7c76b87e11e9e16ac0348c58809f00940268a49009e2a2451581470b4a2a0c35b870506be1c4c04e8a7509b231841d88f4b14fa028404a908481431c1420f85610862297a04ec7131e9629f42d7809c812b05e40db8fcb0b561d3a034c1790471013e2d28a2b15062a2435b835f0e26256c1a98a13028e0ce410183b1009e1d343d886cf01ae2a1a027c427111d01361018069009e02d4026802506be02fc05089f91fb62f0c43685ab0fc631640bc817d0129028635b81030a6e028426c85971a8e05041ac84311191028635b81030a6e1c3c050875702a204b20b4c17d0b0e2f5a0a8c59d0a6e2f0c2d585f90bea3dfc1cc412d8b3a159c28641038e1e1c943b88beb10da16ac2bf87e318b205e42ac823913e2154c2c686c516ce29b205fca8113ea0d7c7ed8bc3020621b42d58a5909ae1f8c657857518b102865e182690b8a0f746224069809e01340128a29144a09cc35b89bf00d21524511859d0eae0d9426e826880d328a435b870b13d216145f585970b2615345b386c51439013e1018069004a051c2d280b5009a25d4027835f0e561dc4436886b0b561f8c76b8f4b1f9629ec0bc8b8d012b08e4539404f8e1e02fc0a385a50d6e1c945f5886d0fc60d7c43d8f690ee23f2c64286cf0b56)))) (q (q (q (ReplayFast.packedGroup 6 0x1b1c0ce80c51a0e0ce41fc874305fa14741f7812b0196036c7968197116a178201cc617043e1bd4342869709fe1e5c4bd8247046a341c01c805109860bf428e85f30a2a0fbc06d8f2d032a07340a6890312d61cdc0b2810f154a055a025c33105d2038c3428697065613fc26b82ef0e020d0c13b822b045e1b1c261804b004a0d94632851705fa24d462b84f909fa1ac401881ef06ba0c8c796851f162a240c4b5873700822a9407a807703f10d96284904d042d012e1178bd5077e012c846434381c613fc4bd8d0718ca0bf63428697098605440098a2b0686242454340f5962e2e3c17e8b0680bf2c545a88b17171e2db45cb8b07173e03d414e805f07590d8e16a8363081a10145cb436396f2104c74d41258fa604942634361972e247c6d340a78df2063c1f584d3014d0d6628a8150868f0b541a343559b262de40b58cfa86a3169c5c38de6869b271c4e989d5139a0c344dc43478026130c22242d585aa0d1c203840917390d1e5c9840f1d8d0d0e5448a5f095e29f2166c5a50b4e0f32124c2cd04f609221a0cbcb160d0cee689840919f50cce58382f916750afe35982bf03710cb60098a131506297c4fd870500fd0c2e18589e1095a2762194ccb900450c9e449901907150c7e13082e2863b0f1402643138986085a026c4b700990c3e34d8906861712ac25989da860f0854012430580262752181c9b5136e26a4256842886031d5438b83131ea20e2a17fc203131d0bee00386ac8337066c51742f7820a2e2a090c9b5136226dc4d289ab0e1e0482173c2e71dfe001c30b8f1e85cf1ab4357809301890b960a8802485c70cc43aa839085ab3a7c74b841516e90b367a88e6b071d0a36574828c859717ac70b42c993a227544e1876f137d0b1602a8f170e020b84306823481cb03947b942bb847e296a13fc27f07110ad64bc83d285533f747b6838a854b3f747b6907c85430f3c261829f873e085a146c4a7161e269c4d583b513510a0611c83730192016a13dc0c904f509fe11c81371ede132a13dc0d9041d09ce1588c6706e504ce261813303d109c624583e484df041480f820e84d313e41d0822d07a5099e1bd81ca82a30544194426584ca102420a8c1c84cb30942078c1a84c302d41c5425d8de62d6212cc32b1972232a0afc6fb0dee057a0dec1090379085610a8259082a101c5aa425996c2102472a414f829e096211dc2bb047624cc5ad41e78a020f040f340dd81ba032c796826084b32d8473883fd1cc1094637e86130c2a013602682f0849f01dc57c423d87ca21c41c8423b928e0fc45aa423981ba3eca11bc2f100aa3c2a113c6550649088e19684ca84433cb4438421b89fe241a10ace7116b6103c72741cb8722072c1c641ff8c8a2cda0fbd0930a6507a6093849883cf0404178418d831a0bc20efc6091185076e1f581d98aaa14aa0b9c55502e505ee0bd9091078a12f20e8c22b003106b67b68c411721003e31c84c9001d06160a3818502f5040637f8100817f182405f40138e46004a04ac6f5012903ce07981ac830f42440c341c98eae09fa033c1e900cd049e3068126810b021c04241c5897213ba0e1ccb909c903c60788cf0835b07440ff41ab91ae23720d4cea11d6e0fdc5cf418f8e3a1bf40c784b6833b08bc4b2419b877228b20ccc4d71a4e079c0a084fa832332e416c8b3d028215920c7c3eb0ccd063637f831d02030b6c0268101096d062e6b28ca11b5217b45ce41898416168447e811b0385061e0a381c918c106061468dea82bb0b9c271815d032204aa0becaa317a22a9c68d41738dfe28da00cc019096e0bc20b4c2f10f2e320a0afc9170925051604b814482a321f43848b6f080e2dfa0a7cacd16b6100c72d41458262000209ac6c910c904b61da8a92824f0f0c655411d823a052a091c05100aa071a055c0cb015504561c685f9093e17fa089c68d0e46114433b8a84822319dc52d4107896a100c1fd892315cd040e4f386c113d903fe45a829481cf19dc34689d081af129c4d340d58932183407f40bf8c1a0442058c035004208d2053c4d70a6901360a4804c813b00640e340958df6195429a406d83ce01b2038c70b0b0216bc266406d87a20e72035cc99003e057c12c40638d82088a026c141006d01162c585891519004e10180128053138427d40139fb621d4420886d005211dc09180250026011453482d90e1622dc772815115090116022854313a50116385843714ba1b1476f8a7b0b12044c4188d3314e60ec409a4013804a3f6c4358ed7005211dc091870b00c61b14026804500da09a4009807102921c2c121806a80e3159c62140138d8a3c4c65c82d909ae01c40a481410a0213ec00981270862161c2b84071967a04041bc8243172101b616c80e310e620dc4368847030202fc1ab86d10c0618fc500406b9dca2e441ad81a8808b018c3628edf0d3615542a28e7505de018c3628edf0a8a155409180291fb621b4026806b10e61dac23b82690d3621ac3ed88470e16188c6508fbd008a22dc7728b9d017e180437886050c0e01c4367806d0d5901c6385829f0f7a1b9446682c9058a094c23c8a0111ea0c0c4dc406b88ca02744f7404d804a018c3628edf1fb621ac76b802908ee048c2d38ee90d3601340a3852f0a6e25fa026c70b066615542a28e75115e0de41c28e3d1d162e4426a83df1b52) (ReplayFast.packedGroup 6 0x8ac14a8037021a01f418a851903563fe40128009188201dc038400996da2e7c58b8b5115da2e3c49181d508fe157c31b829d001101f612c833100960e3c3ab803905de01cc34f80590aaa0f0419582e9048e1d043a183110896017c1158037021a0a54620827709d2080c21c807d0226045e481896b022e1cda089c113072d043e0b2830480fb2db45838aed15a22cac1998ab480bf04dc24e85550a6e080c3cb9069046a090c0b18ac9069206dc024805f02ca01c60ab807080e70cc4025838f04061d5c123803905de0ba412c832b12fe14f40598b9d194236a40b88121033e06946b28c27062a0144191898f06923dac10c84ff0326010403e898c8097091c01c82ef05d20964198832b06f23db40258d270b3e3b7c770820301661e5c7bb810f00e617ec28a851715920e940a8407381ee170c26084bf08c2176c22784b9039a07f40aa805f00e6044c6d58d711afa368c69680f905360eb2089c17102d630fa02fc05f173d043e101859f1a4e17fc2fc845b08c216ec2db819506722ba40e6404b86f200e4198804b020f155407ac6c51e25017e57680f51655012e198803905de25fc29e832b1eda091c17f403980be091c01c804b040e08341778d2704b20cac08385e90845041e30586c3062e19b42ec82f31e7e07da042c217215e01e61b182d5082e102c2088b7280cf0fd437983ff04b9017e17780391a4e0f34123804b041a22d410385c305d20cc41958067040602cc0a883630bbe17a46328b670d8e080c1e6879721260214058815106ee1844350869d0d4613fc1f78079043a11cc0ca8b1500be099457f890300ee043c0908e650346324469d40b3804a06b4098406785de00e469383cd048e012c10688b5040e0ddc198832b0bde0b2c1018125098e424c18a848b0f2e2c0c145802504ba38f46b28e091d1632841d48c2680970bbc01c875705d20964198832b071e3db40258233045a08c415c81dd00cd021619d8b0680cf02cc1ad8d270b86182c36183170cda0e8c79f83cf03fa17c403d8f77073e1b3c03382b703de300423981290a6e02140ab826c810b0214072c113020e0682042c085191a24d407c81a912d61cdc0ab80e513460b0c181400180022f2c5e742b7918e3bf477d41dd84b20ba40258233045a0ae40ee42818576287213cc4bb0a82152c4fe426d8a8e27ea0e6cd27056d053648181650681012e06b82ef0072349c1e6832b0eae0e3c7b682e904b20cc4025822b045e1b1c5b382030262042c0a688c702a231946ca83ab11b60fbc3578279047105361b1810b0d8e319c77e814d062a33bc140414d82523c3c2998d9503dd042e30880408097035c17780391a4e0f341958757071e3db4174825906621e5c058881d1eee080c085828d0262012c0a885151b2a0fbc0fe80db032a07340a6812102fa09b41298924829b0d841aa8bcb08122bb2098c3050026240c535813113f5012e05882e9065600e43ab838f1eda035c198825905de1e5c40e8f7702160a3406085db18ce349c0a68489091e07f40ca804a829b131c064814c8353240c39b816501e9053610183cd035203e436e814d056f04840abc3e7120505361e6873702ca0532025c3cd0096055c090428d8e3a18446328662821704a414685ff0b5a042c3a285950b7630ac25082b70d5d0a3609482031a4e0f34633834307de14cc4c685b71856065415f828d04be097419643438252131c0648c670406349c1e6871d00d20dcc0ca834f04be0cb41468339867212ec14cc299081a249219cc54b0a82059449289fc861b08b415cc60900810a26261815e834319e44ff40d786621a6a025c4b5124a0fdc5ec800100960684624403985d20964198832b0072155429e80d71e5a404c123815f046608b430586c30cda01040f7415f879a0d1a06bc331007214f42aa82ef05d20cac123815f046608c430586c3062e19b405986ab0d623cfc15c8fa50512035c26a831515d20d3206bcf771fca2ba406b42898aaa0a820afc3cd02be13fc342898e82bf1c74308870102be080c261852105123b0474f88e71d8e0b5421d8a56848f0ba412c83310d3608cc116860b0d32010620e8029006d00e617480e30072182c3618247062e01041c28f2d12a604ea020c2e901c600e4361824716f60c4c12c8499021a135c3058701046208cc059832b09fe13a41778331061a0ce429b85170a3e130c1a6816500810ce66a38cfd0e860e3c19c83150a52240c4b58737068606940b889a68687248c2b18c4517350ce65be853300ce134c35643139b2a236c2f8430d80720964361824716f6126408684d705d2182c3808231046602cc071830d0a3e0c4a186c32b09fe13a41778331067214dc28b84c30082240c4b5873700ee06944da8117134626bc18689b6827723440f74041920625ac39b81a5008204ec3ca87991f161efc5e68b0501e62c0219ccd47042e14cc4988ef2848f0ba407181dd86621a620b3c48308f22dfa0b2c16502ce05c46598253196905960b28c5504a631420b2cadb02d6094c6164071935e26dc03889ac82af01dc0ee814d16362cb458f8b191642055c55f414d95b6091c0b28b0515fa2bd457d8b091576120c0a6424780022b645778ae115c6055e242814d91de201438d404b98b60fdc62e403986560ba407184ff09ae0bbc12c833100961bd430b8039045e)) (q (ReplayFast.packedGroup 6 0x36a47458b9d184e37c476080e9039e017401d82a7073500f6001800105de01644bf82b480731154229400588b60a8a001c247062e0004123800906ea0e0c1c083310656000c77086cd04063c4c2aa853d1d3e36a45ce80eb00ba00fc0028079004a0a0c5c84005870236a41ba8e8b039e0b3c13b8439010200f41128473184e1f3c766400380120e0c0018001066203d413e855480070004123800906ea0cc41958fe31fba1e5c001807908d200945c884d5062a175c002853280071e5c004832b0212012c00480010072042417780b10f2e0cac7f182e9048e0dd41c082590662017c24580c11e5205b45c8806100060092030c3310405000e68384390006170c034815500c232845748c27013636a2001c2250005017e08480670a6600941a5848d0389012e80f8162807b118422f88ae8073113c22688ae800b365438e8d4c8003017c118803900c601f402f8537048e00241ba838105820964198832b08420ba47ee8233045a18c431482b9115e319455b84fd1e7e15541e7866d118e16542ea8393000200140aa80e5149900165c884d504be05e4002803d07b627ea01ec04b0e06044403f8b0c800b00f400280e70cf2279201ec68d03410016346867914322a5454e8a9f06ae025c1eb4001807a24d441380050116000403789b3136e1db44d2406f810e31e40378075034a30545fb895d179d021e5768b2b034a2b42000c3610002044c21e8aed16762cac1208b0680fb14045e04063848e0c5c02fc03900120e0c02f83cd09fa1d1c147897a80bf00e4123800906ea0cc4195805f05d23f74031828f05062e4401281510a3606ec1468d9511b61aba031c00906563f7417482470072017c058806302a240ec14683ee80c7002419582c10662018a038c3ab03dd018e0098a8313f6297c509870500c5017e01c807109861b1c4634039848e00241ba838104b20cc4195805f00fa021c17482ef1fc63f74119822d046218c431482b9115e15fc055821701b60d2416480b30072349c5c4807a81b71fdc0b684d5019604ec2b681ee81670c542b58532807300e42b1892502fa33040bb825718c502ae1cf8089a0760fba043c05f001208c40de407d80be01ce123831680e306f4004405f848e00241ba833106560ba4177805f079a25ec02c84d71a4e0a0c261834906ca009202fc009048e0dd4198832b00be01e40128b9104be0a0c1964061853209e202fc24700120dd4198832b02123f040338025172213541568315093614ca01ec03d13ee27a43b689fa807b00f4395804b94be29ac4ea8145142500f643688730faa1f2412d803d05020d5c04b8ade807b283c11f8a008073135425389eb020627ec19a88c48023190c6324009848e00e417782e904b20cc41958009070a0044119822d12de049c03282b91e5a14f42aa824907de088410b8031949a263a008c009070a00e41958011043209f412440118662002401c801104fa0e1408340118662080c0048385048e00e417782e9065625fc0598031007a3b7c7708797002201e4024c059056900468498377040e116c2f1844f03fa0654008840d1bb6094c712403d9e5a088403c821700b2335c1cf8f2880630bbc4bf833104062e7413e853c80232e7471e8e8b1be23b047658d151aca03b423f88828013091c01c82ef05d20964198832b001208cc11682310d9225bc09380650572155429e84ff131e00445268403006231c465680ab07dd00c60088a4d082a24bc22c831680232d3c12a8b388013091c01c82ef05d20964198832b00960e3c3a087430eae080c039869f0aaa01641e084e909ae0024008822b006e043401883150a3a147c28c81ab0e02009449a806108da209c1918c4b00be174427f82970c6a012402e831b18f201bc01e8171189e234c09c4049962e01242af8b8e80bf24d402f805d063631e401e806f02e2313c09c8f7b0f2a067c4068d43053634d2037cda707fa366a030c4570d520a5202fcb6d16a22bb45cb8b2b16762c5c0b38061010e067c07887bb01e500c612c833100960e3c3ab803905de01cc34f80590aaa0f04008822b006e043400484d709d2080c3a0824708720ba4195812b00623dac2e88c4109fe06b415e8653032e0a5c14a8635004a32342ab82df0092044c18d806f18f204e43ca879d1046017c6be8da71b361cbc6d6405f8fea3e2c42e81e51a1a34640e78b4080932e148018b8e8063135c174825900b200e41e0822b006e0bbc095810d09d20cc41c782030e861d04123832b01ee00c408781130636017c19182df01460d2402481eb032e229c06f829712061cdc54c806f00e204e40e780890f2a1e647c5880d0f7e2c9c10084a51a25012602480d901b641ea02fc113021a10e408b403196da2c1c5a88aed172e2cac1998b25179626fc4e084b318990046004804b071e1d5c19880730aaa135c274803905de1a7c02c82030e86091c21c82e906561e5c834823504862b2410f8f170692319428f8025191a24d407c805f02260c6c4818737153201bc00882df0062209c0388ce90f323e4c09e8b27033e32c2038cdf904a636ca008c737120625ac0ab809b03f21724008405f96da2c1c5a88aed168a2cac59d8167164a2f2c044895c8013012c1c78757066201cc2aa803905de1a7c1e080590a6e080c3a18741048e10e4174825906561274188844b00be) (ReplayFast.packedGroup 6 0x2d6c220819a80a709bc0e5404980121d54000871901063c1c02482e3071609ec0f1820f06e62cf402a811d0296189c2fe879717e61a52024c71901061d54783804905b22cf402a811d0296189c08d8cef0f2d01263aa87191e0e1ce402482cf051e08bc6b785a909be014c29a85d90b7e01766f2816e80a7137c18a90330a3208dc2be8435096d012638c80830eaa3c1c81880490d2a08cc24b86270c5a18bc3808d6f05ba12dc2d483af0ad2034c29a40498eaa0aa438c80831e0e1a3c0b486fd0092199a025c531050101267198105039500de00a8024801300dc00080490012012c59e82f10fee0b740298d9500f600c2029c7f70ab6014c11983e104d201ea025c0370012012400080550096052c018823100660222029c3cd05f9012e34c84c30aaa14f45e080b90083293473a40098092000438e804105e21bfc16e82db0011010601b804b0c120154176822d046240c4020404b80620126261800100a61a640248b3d05e206bc16e805d004a012c0028214809700040248b3d00a606bc34c82f105ba017403080248093014c01b814902820124118903109e20bb434c82312062135c24c83c51e8231940254049806e05240a080530092365402b828f0456237c1f4807080af40ec05883ee8093014c34c80371fba130c17e80490a0601f4141828f06fa085c5c8802480a7000401b8fdd00ae0bc416e8053066e017c118903100b9017e1788b3d0986009410a805904ea0562029c2f109ae1a6c11882330c5e40c428583f9031e1d0c0298e33020a0e3202bc001098605240a0819105da15940ef82750d360c1a01bc001006e013634c821a806f000402b82f105b60b7437c86ff009a00262aa853d0a5600241f5823104660ca401b4057809a000402b805e80c3130c0a7405f8d32007c126890680af1c7402685550a7a002430480550239014e25b82dd0132029a026c001009a3cb41c482391eda2cf402a8191009f1a64483404d8002013c17882db00ae08c411780530d36013410d83eb066d015e00082f105ba0ca402b869900ba02c41f7804880bb12645bd874516c5015e00082f105ba2cf42618057066e0fac0028499060d015e17882dd09ae1a6c31782330932142c1fc874320fa0a9405390930721013e17681410292000402782310d36014c2b2821a80a7024406180cd01fe083c48a404f8282052426b83290aca0b1434c86f500960fbc632839f1e8202c2025c699009212643618b7a809313fc4bd82fc807f1554035403d9efe2c4200ec71d03f6199a002c05902b1000e7bf90568003000c13e80030002169c12c8331065600147d38379070a00741e383c30796155429e84b705de069c0e0845d062a08b43178ae9099e0ae41648313042d007636485a7030e155417482ef046608b40e082b9062a0072002c003000200141c18c1680730a7c1e9401791ca00562aa8078800b000400182590662001400b8555204a135c45183510f2e090c00a821f0d8a00040018ee9070a069c22b86b0802f001400180011e9a0bbc1a88048800b0cc4001800104061a6c47285550a7a2e7471e86c505de0d442d38ee9070a048c8348b308007000400b84250002000c1c18017000a00f41988555007100f631885c6807309640008017000600147a68f3f11fe0ba411986310c5213e415c8231207607ba002c001002e109419882590002000c1c0801705de061c2aa8375000a00e43a281c7024637ea01cc2e9046608b40c082b9015e007634c80bf0c65001616c823303ae001200bc0030702000400b82cd079a22bc0a38052802f000c1ba8381000200e42d089df002e23f40e0829101f60a146fd81bd05a2177406c8b91003a0dc200bc33104b2000400180390d360e041c185a10076277c1ba832b027e050c1758dfb002e0b3c1438b91004a00f41ac85dc807b1684263848918ce16f43b24017837a17740628016807717fc2fc8109091a131a01cc00111ca0cc419580318aaa14f4004c69b0511000e0008003001200c431889de80630024001800104b20cc419582e905de08cc11682310c5e18c4314804109fe00c42aa85a516f6171c1ae8385099e071c11480c91f4a0bea018cf4d054214f401840178a1e145c380400980e6000a002c2b907c1000e0008003059a0f3462b814704b2001436385c7070a071c05282df018a0c8c358400592f6000e00083310656000c4728555041616843ab8057000a17ec28c85150a1e145c64b869b0406054418282ef029900161988001000623942aa88c7000a0004177829311f900161778c8911f9000e000833106563d3400181c90a7a035c0af400380023d3412c83310656130c10585a10eae015c2fc81f1091a1a6c00180670a42131c06480fd06e623f40c482d9028613ec7cb80c080070004105825906620cac01284b901fa080c182801311fa2a0c53587cd13120d52000c00906ea0e0c1c0825906620cac12380010006001401c803b1e8607a409386c900ca04d41e5822d0a7a0b7445785550572118c17782310156085c00b80b3094e062c12289f8802f2e440ae81ab0a663cbc00b85f0807700040048383066200ec01e8ee10d9a3c4c2aa403d80120004001803900b208d4121821f20cd00ee0048001000600e4002824706ea0e0c1c083310656013c01e82770d9a0b3c78482031e26078429e8fdd1d8e))) (q (q (ReplayFast.packedGroup 6 0xed4548402b82fe002c1db83b9096602f44eb401f8012000400f869b0d2a1c5c7198209004706cc0b7401f81060b92009c00900020612005c3b707722a2a004c0090eae00040058c2317ea004c1c8801f0e420b5c77082310046326411b84e30c8e019c0474023833a028200fc0090eae0004009838b00161c8416b8bf51846007c192821900462cdc30488c30239008e005872100020b5c004801f18760c9200fc72105ae2fd411b84d7014220b478b86290469004e005872105ae00243ab800100260dec103801f01de028477082310339004e00580090eae00041c6836f0026007e39082d717ea308c64c811d046e00ac19290190c12025401185b909cd004e2a7859d0142004c4c88746801700243ab8001008e002c11882a90d36241c0008009008e002c118869b0eae08bc7708283051e36841e6803f071a00ec59e801e80770bb401d403f96ce0004023837b0bd617a45c88085004900ee004875700020e341e680470d36052c08d834f003d002e00487570002011c194800b07160e441068207000600ec59e82f10dfe1be437e8647055208e4006803f0466063c027403f8eae08e415480b107de08340238239001a327201dc0010012002c3ab8329008e0bb402a82a900760194116830d0d32010c18e80a08077011c187400b8076000459e80090eae099c194803b00020bc416e86fd0df21bfc59e87f70012349c7f18fdd0eae011c1c68105040e3044168800316ca0acc32380051d0600fc0328233037a063c34c800b01760214164400b8d321d8400582150096018201fcc9d00ad00ee194800900020bb402a803b06f600fc0b48065061a011c34c804397820c5a01fc7570a9e167408a403ba0760bb419480090eae00041c68f7f020a081c0b682d103860acc0f98b650e96011c34d80b102d200942a78199073201b402b806a803f009413982148027153c2ce803a8013000400987550e323c1c041800918462fd416b801f023a08dc5bb81ff064900de02e82e2801300040098755007e08c400489a1092e1c640418627006e1c0201fc0010026098c004c00100261d547838009007e1b3402182f1003e08bc02640438012004c000803f045e1c643aa86fd007e1b34041868f1e0e0474024802f07a6010a024c2d9096e1d54217899f063d00fe38c80830d1e1d547838169006f0b6402982610395004e0098049046208ac00486cd0e420b5c5fa8c23000200dc66b8043023e00fc11b808e8087023402188e8807f1c84033803e809b0f5408540378026002416b8bf51846168c4168141006d01260098bf518460024000872105ae0134011823700920472026c4d702823c5c16286890469010e04980c301a2016c23440378d8a23a4062402385ae05a2009c001006e004c02640159b2a122c77c823d09961d043a180fd08dd004e00480370046010c009800107da0fac0398b3d05e20b7400284990d36009403a8014804702440468cb900464254031406f8d3601ba03ac87104fd00de021801300120004138807b00ea2cf41788fe305ba001423483a7093200da03ac0090026010c138807b00e636547f1805500ea11a203dc01b011a024c65c802308d208c48114075873e408c1f78231207501ce009800100aa0bb4039822b021501ce176871d00e500de34d803680e705a41768497058a1c0408c80498aaa02fa021c0130092010c27f8699000201cc11885550a7a010410b8071120d010634c804080e7004c02480430d320004037c20300dd01c681d83e480df155429e8e748093006c01780c301a232e4011823101021a6c1e982e48087004c000804905e2015400f804280931c740b940438e3a047c2aa81d28027002400085a30026018c024869900860bc400284f2808701246ca85a3029205040f4806f07de237c06080cb0456010c3a080dc80df168c1e080b107d201bc3c280a3010101be362846680930fac02440639972018c011404984a2040446140138012000402489a1031a0004004804913421a640a081e90002002402484ff0026050434c84d700d604dc0b1806f03ce3bec05b890680df1a642d189071fc60f9481d84890f0901ae10b81e702a1004e101869900262a1c19f8a2a8093168c26b871d1e2e012434d833705e2230c0a48251046a018e36688e8809325bc17681de801300040048c2317ea0b5c39080490eaa3c1c197811d046e0c9432283268093002439082d717ea308c00080490376018c0358b330aaa047411b8f0e80d700040048c2317ea0124031872100cf0b5c08e8237044d018e16b87210376135c0a08f1701c6237a024c00917ea308c00080490012018c611872105ae000426b8141011e3c5c0b0806700d33f7c06a40678d320004033827b041e092c082890680cf2fd461181410d321c8416b800100ce0d9c1b68893120e08d43fb828f05cd019e19090190711018e0048bf51846000402482d701c501260a5802b007d002600080090eaa1c6439c8f0701060124288851500c61a546ca82330c4e18b408e87011ade2cf416e85a90afa056c608816e80c71d5439c8719010600441f5864905b2018c05a838b0fee326c029406385b21d54171816f0396379411780cd096d01866e58dbd0e92371a02fc4c300c20c2c03b824f16a62cbc17c805e80c339cc7378ce516b639146e2848700ea13aa02fcb55158a) (ReplayFast.packedGroup 5 0x1d54490868f000a0e2c76a8239211a1d2a002c0090006001c3aa8fa70002248419484bd0c1a008401980050c5a060417b8022800b000c1948009000212f401a8b430c1a0084002400b8aaa14f40208699026607a40424007865200240008003097a00cc24b800b03d200cc0998021001200040bd853d0aaa001c042804080170ca40048001000612f424b817b0d32001e019871d03b50016361874b168e0bb418680068007007c19480090002000c178813f028e050c00280c5001614f42aa80010a4d002e0a1871905c61c040d88f3d023d0016004800100060bc40a18147003e00144908555004a002c13f88710fa6122c01e400b807201e2002c0090002000c1788143027e007c194869b0eaa1c6439c82e3040a082400282e10d2a0aa428885730039001627086170e01000e16d82d905ba1be437f8329001200040098003124214f42aa81d9004a0a2400285a7002e122c00a84cb10e20fac07e809c8007004c16d82d90dfa1be416986ff003e0ca400480010cd21a6c34a87550e720b8c1c5853703ea0814104800318da3db41118239001a063c180814307b200841a284f70d5a166c35a815302f2002c10888ed009600ac01d804f14b100ee01d862300aa21145028a3b143a1f84589403b8776281451d8053143900ae5208a77141625c41a98f1a801700ec005802b008a00fc021880710121f8c41f889f009100fe01f82c7096602f44de402b80560132005c00b142a0b1c550400b80160136311884b0085007e19480131fba0b040048001003e0bc409f8143046a090c15a8071043e01bc3aa87190e72248478b853718ca19a434a84df003a1b3c71982b3018e08240b7835b047611dc0dc8c1702f2013402881750dce16bc42b8a6114de09ac52a4051945229a447d8a72809b29b45318a770612295a023c53d0aaa02b200fc047002601c4176852505b608d402884691fba1be437e82dd05b2007c05887f7000200c404181b50d65011e37c82d905da01c429280090002011c04180170049011e7ee86f90dfa0b7416c82ed002601c429282db046a014400f83d901621fdc16982c100120004334869b036a1d5439c8e830a6e145428e859b11c235bc6ce81f506f605e40238345009a2d5a02ac6231a66211441d87e1055e28445148b13148d014e1a990b516250136025804d077629dc027ca81139e12bc05e404d947628744e3835f037e3372025c09f017a2722023c6b50d8a00ee01d8043100e202c42387e310be188c02387750093285c51c8b1314a1011e51a8a4f142a0d7c1a9833c8087106420d8077061500ee015803b008a00fc25982aa807f04b454d403b952e)) (q (ReplayFast.packedGroup 4 0x14f429340038012000c0008005804e277c147902f004e32f415880e105a2042407d85dd11fa0624287851705da0b12001c0030462000c0048001000a3d143aa8739124231ec26183cd000e02440468cb9035e004c005909504762134176801080170004002800900061d5463d84c31e8a0f340038cb92066004c00581af0c6a030c06680d1019e04bc046802f12421ce41bd800c8027024c046843f127900361e684c3047606d428a805e8017001c65c8005019a00da003c009000a3d14001875518f60f3400089210e32003c01a80330042138434a84fb03f60fac16c8301075e1254003820504120034273838a800f1c64171816f006e0b3c25081ec800b000c0048005003600bc06180d119724244040869b004a0f4c00b400580120004002850500dd001601280010012000c00780050d36002c003400f845608bc00c400b800200241028025000600d40198021001612c400784ed0305002e34d84c3006216940a382f5029d001e004800104fe005c02c81d1073e053a002c0030012002c3a18387000a001c01880a9045608bc262400b98f600c414785c6800f1a6c01a8f51063200240008047000b16940a38fd88007000c1948009000212f430680210066125c0bd800505b200a438087190015001600183290012000425e8035000e) (q (ReplayFast.packedGroup 2 0x8c466b800d0126030c0688aab0102002c1978cbb0d29002e29e869b002e002a006c00317ea0b5c0048001000e08ac00786170425001e0048003184604fc034800317ea001c01682348017256c4ab893d129e250447684471865001e0018bf505ae1c840048001185e308c09f82c520d21bec1928ab71eae) (ReplayFast.packedGroup 0 0x3ef40008009000a000c3908009000230bc16b8bf5000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31076 : (runProg 6 (evenMask 217) (s31076,get4 s31076 0) p31076).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h76 h82 h84 h90 h94 h96 h100 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s31076 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3647,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z783 u32 32),(R Z5210 u100 100),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1827,Z6986,Z1827,Z1827⟩,⟨Z2507,(R Z7650 u28 28),Z2507,Z2507⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3875,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R Z1102 u18 18),(R (R Z5695 u100 100) u120 120),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u7 Z1993 7),(R Z7132 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2680,Z7782,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z366 71),Z4228,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1364 u28 28),Z6759,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2177,Z7274,Z2177,Z2177⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z620,Z4644,Z620,Z620⟩,⟨(R u96 Z1649 96),Z6865,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u62 Z2351 62),(R Z7447 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3691,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z849 65),(R Z5446 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1876,Z7018,Z1876,Z1876⟩,⟨(R Z2582 u18 18),Z7708,(R Z2582 u18 18),(R Z2582 u18 18)⟩⟩,⟨⟨Z288,(R Z3963 u120 120),Z288,Z288⟩,⟨(R u7 Z1141 7),(R Z5840 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2032,Z7168,Z2032,Z2032⟩,⟨(R u117 Z2751 117),Z7815,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4352,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1389,Z6786,Z1389,Z1389⟩,⟨(R u107 Z2226 107),Z7298,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨Z654,(R Z4724 u120 120),Z654,Z654⟩,⟨(R u65 Z1692 65),Z6884,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2390 126),Z7476,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3762,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z928,(R Z5525 u100 100),Z928,Z928⟩,⟨Z1937,Z7053,Z1937,Z1937⟩,⟨Z2640,(R Z7734 u28 28),Z2640,Z2640⟩⟩,⟨⟨(R u7 Z317 7),(R Z4024 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1182,Z6718,Z1182,Z1182⟩,⟨Z2071,Z7199,Z2071,Z2071⟩,⟨(R u62 Z2792 62),Z7838,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4476 u100 100),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1473 u61 61),Z6823,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2257,Z7347,Z2257,Z2257⟩,(R u126 Z3201 126)⟩,⟨⟨(R Z701 u94 94),(R (R Z4810 u76 76) u120 120),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1743,Z6901,Z1743,Z1743⟩,⟨(R Z2451 u127 127),(R Z7590 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3472⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3833,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1025,(R Z5664 u100 100),Z1025,Z1025⟩,⟨Z1966,Z7078,Z1966,Z1966⟩,⟨Z2662,(R Z7752 u28 28),Z2662,Z2662⟩⟩,⟨⟨Z334,Z4100,Z334,Z334⟩,⟨(R u121 Z1276 121),Z6740,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7250 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z2888⟩,⟨⟨(R u107 Z538 107),Z4528,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u63 Z1569 63),(R Z6846 u28 28),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2313,Z7386,Z2313,Z2313⟩,Z3322⟩,⟨⟨(R u71 Z736 71),(R (R Z4886 u76 76) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1787 u43 43),Z6933,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2488,Z7614,Z2488,Z2488⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3656,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u96 Z798 96),(R Z5250 u100 100),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1831,(R Z6994 u28 28),Z1831,Z1831⟩,⟨(R u121 Z2535 121),Z7683,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3879,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u82 Z1108 82),(R (R Z5705 u100 100) u120 120),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u71 Z2007 71),Z7147,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u20 Z2684 20),Z7786,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4321 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1370,Z6763,Z1370,Z1370⟩,⟨(R Z2186 u122 122),Z7279,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3018⟩,⟨⟨Z628,(R Z4662 u120 120),Z628,Z628⟩,⟨(R u96 (R Z1653 u94 94) 96),Z6869,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u62 Z2360 62),Z7454,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3713,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z856 65),(R (R Z5451 u100 100) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1899,Z7037,Z1899,Z1899⟩,⟨(R u82 Z2596 82),Z7713,(R u82 Z2596 82),(R u82 Z2596 82)⟩⟩,⟨⟨Z293,(R Z3990 u76 76),Z293,Z293⟩,⟨(R u7 Z1148 7),(R Z5866 u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2038,Z7179,Z2038,Z2038⟩,⟨(R u117 Z2764 117),Z7821,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4376 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1393,Z6790,Z1393,Z1393⟩,⟨(R u107 Z2234 107),Z7303,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨Z665,(R Z4740 u76 76),Z665,Z665⟩,⟨(R u65 Z1700 65),Z6889,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2396,Z7484,Z2396,Z2396⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3778,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z964 u84 84),(R Z5530 u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1950,Z7060,Z1950,Z1950⟩,⟨Z2645,(R Z7739 u28 28),Z2645,Z2645⟩⟩,⟨⟨(R u71 Z321 71),(R Z4042 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u20 Z1201 20),Z6724,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R Z2080 u120 120),Z7220,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z2815 126),Z7846,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4486 u100 100),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6832,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2261,(R Z7357 u28 28),Z2261,Z2261⟩,(R u63 Z3231 63)⟩,⟨⟨Z705,(R (R Z4839 u76 76) u100 100),Z705,Z705⟩,⟨Z1756,Z6910,Z1756,Z1756⟩,⟨Z2463,(R Z7595 u28 28),Z2463,Z2463⟩,Z3512⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3854,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1047 u53 53),(R (R Z5669 u100 100) u120 120),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1972,Z7100,Z1972,Z1972⟩,⟨Z2666,(R Z7757 u28 28),Z2666,Z2666⟩⟩,⟨⟨(R u7 Z338 7),Z4114,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z6744,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2136,(R Z7255 u28 28),Z2136,Z2136⟩,(R Z2904 u64 64)⟩,⟨⟨Z550,Z4548,Z550,Z550⟩,⟨(R u96 Z1581 96),Z6851,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2323,(R Z7413 u28 28),Z2323,Z2323⟩,Z3328⟩,⟨⟨(R u71 Z745 71),(R Z4954 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u107 Z1802 107),Z6939,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2493,Z7620,Z2493,Z2493⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3665,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z811,(R (R Z5255 u100 100) u120 120),Z811,Z811⟩,⟨Z1835,Z7001,Z1835,Z1835⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7692 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3883,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1118,Z5732,Z1118,Z1118⟩,⟨(R u71 Z2016 71),Z7153,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2713 u100 100) u120 120),Z7800,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R u1 Z392 1),Z4328,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1376,Z6771,Z1376,Z1376⟩,⟨(R u107 Z2217 107),Z7283,(R u107 Z2217 107),(R u107 Z2217 107)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z637,Z4676,Z637,Z637⟩,⟨(R u96 (R Z1658 u94 94) 96),Z6873,(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨(R u62 Z2367 62),Z7465,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3737,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 (R u82 Z908 82) 90),Z5466,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R u117 Z1905 117),(R Z7043 u28 28),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u82 Z2605 82),Z7719,(R u82 Z2605 82),(R u82 Z2605 82)⟩⟩,⟨⟨Z297,(R (R Z4002 u76 76) u100 100),Z297,Z297⟩,⟨(R u71 Z1163 71),Z6029,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2046,Z7186,Z2046,Z2046⟩,⟨(R (R u117 Z2770 117) u125 125),Z7825,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z453,Z4400,Z453,Z453⟩,⟨(R u96 (R u90 Z1433 90) 96),Z6810,(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨(R u107 Z2239 107),Z7325,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3116⟩,⟨⟨Z679,(R Z4745 u76 76),Z679,Z679⟩,⟨Z1712,Z6893,Z1712,Z1712⟩,⟨(R u63 Z2409 63),Z7572,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3446⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3823,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z969,(R Z5574 u120 120),Z969,Z969⟩,⟨Z1954,Z7069,Z1954,Z1954⟩,⟨Z2649,(R Z7744 u28 28),Z2649,Z2649⟩⟩,⟨⟨(R u71 Z326 71),Z4068,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6729,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u57 Z2089 57),(R Z7238 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u63 Z2830 63)⟩,⟨⟨Z499,(R Z4494 u100 100),Z499,Z499⟩,⟨(R Z1499 u125 125),Z6837,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u107 Z2271 107),Z7367,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z714 7),(R (R Z4844 u76 76) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1761 u100 100),Z6919,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2479 u64 64),Z7605,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3522⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3861,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u117 Z1064 117),(R Z5682 u100 100),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1976,Z7112,Z1976,Z1976⟩,⟨Z2671,(R Z7761 u28 28),Z2671,Z2671⟩⟩,⟨⟨(R u7 Z342 7),(R Z4205 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z6748,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2159,Z7265,Z2159,Z2159⟩,(R u57 Z2946 57)⟩,⟨⟨Z557,Z4568,Z557,Z557⟩,⟨Z1591,Z6857,Z1591,Z1591⟩,⟨Z2336,Z7421,Z2336,Z2336⟩,Z3341⟩,⟨⟨(R u71 Z751 71),(R Z4994 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1819,(R Z6961 u28 28),Z1819,Z1819⟩,⟨Z2499,Z7628,Z2499,Z2499⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3672,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u82 (R u65 Z840 65) 82),Z5305,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1839,Z7010,Z1839,Z1839⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7703,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z268,Z3914,Z268,Z268⟩,⟨(R u7 Z1132 7),Z5772,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2022 71),Z7158,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z7809,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u65 Z415 65),Z4342,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1384,Z6780,Z1384,Z1384⟩,⟨(R u107 Z2222 107),Z7292,(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨Z650,(R Z4700 u120 120),Z650,Z650⟩,⟨(R u1 Z1672 1),Z6877,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2382 126),Z7471,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3415⟩⟩,⟨⟨⟨Z35,Z3758,Z35,Z35⟩,⟨(R u20 Z918 20),(R Z5496 u120 120),(R u20 Z918 20),(R u20 Z918 20)⟩,⟨Z1924,Z7048,Z1924,Z1924⟩,⟨Z2623,Z7723,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z306 7),(R Z4012 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1171 71),Z6713,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2053,Z7194,Z2053,Z2053⟩,⟨(R u62 Z2786 62),Z7833,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4470 u100 100),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1464,Z6814,Z1464,Z1464⟩,⟨Z2253,Z7337,Z2253,Z2253⟩,(R Z3120 u122 122)⟩,⟨⟨Z691,(R (R Z4772 u76 76) u100 100),Z691,Z691⟩,⟨Z1726,Z6897,Z1726,Z1726⟩,⟨(R u107 Z2432 107),Z7582,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3458⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3828,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u20 Z989 20),(R Z5657 u100 100),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1961,Z7073,Z1961,Z1961⟩,⟨Z2658,(R Z7748 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z330 71),Z4084,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z6735,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u121 Z2115 121),Z7243,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u117 Z2863 117)⟩,⟨⟨(R Z518 u43 43),(R Z4506 u100 100),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R Z1521 u26 26) u32 32),(R Z6842 u28 28),(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨Z2299,Z7375,Z2299,Z2299⟩,Z3317⟩,⟨⟨(R u7 Z722 7),(R Z4852 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1765,Z6924,Z1765,Z1765⟩,⟨Z2484,Z7609,Z2484,Z2484⟩,Z3546⟩⟩,⟨⟨⟨Z163,Z3866,Z163,Z163⟩,⟨Z1079,(R Z5688 u100 100),Z1079,Z1079⟩,⟨(R u7 Z1986 7),Z7126,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u20 Z2676 20),Z7771,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u71 Z362 71),Z4212,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1358,(R Z6754 u28 28),Z1358,Z1358⟩,⟨Z2164,Z7269,Z2164,Z2164⟩,(R u121 Z2957 121)⟩,⟨⟨Z599,Z4584,Z599,Z599⟩,⟨(R u96 Z1639 96),Z6861,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R Z2345 u125 125),Z7438,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3355⟩,⟨⟨(R Z779 u32 32),(R (R Z4999 u100 100) u120 120),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1823,Z6974,Z1823,Z1823⟩,⟨Z2503,Z7641,Z2503,Z2503⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3649,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z784 u32 32),(R Z5223 u100 100),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1828,Z6987,Z1828,Z1828⟩,⟨(R u57 Z2509 57),Z7654,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z194,Z3876,Z194,Z194⟩,⟨(R u82 Z1103 82),(R Z5696 u100 100),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u7 Z1995 7),(R Z7133 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u20 Z2681 20),Z7783,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u71 Z367 71),Z4232,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1365 u28 28),Z6760,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2180,Z7275,Z2180,Z2180⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z621,Z4650,Z621,Z621⟩,⟨(R u96 Z1650 96),Z6866,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u62 Z2354 62),(R Z7448 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3696,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z851 65),(R Z5447 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1893,Z7020,Z1893,Z1893⟩,⟨(R Z2586 u18 18),Z7709,(R Z2586 u18 18),(R Z2586 u18 18)⟩⟩,⟨⟨Z289,(R Z3974 u76 76),Z289,Z289⟩,⟨(R u7 Z1143 7),(R Z5854 u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2033,Z7170,Z2033,Z2033⟩,⟨(R u117 Z2752 117),Z7818,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4358 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1390,Z6787,Z1390,Z1390⟩,⟨(R u107 Z2230 107),Z7299,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3071⟩,⟨⟨Z657,(R Z4734 u76 76),Z657,Z657⟩,⟨(R u65 Z1694 65),Z6885,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2391 126),Z7477,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3425⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z930,(R Z5526 u100 100),Z930,Z930⟩,⟨Z1945,Z7055,Z1945,Z1945⟩,⟨Z2642,(R Z7735 u28 28),Z2642,Z2642⟩⟩,⟨⟨(R u71 Z318 71),(R Z4026 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u20 Z1183 20),Z6720,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R (R Z2077 u100 100) u120 120),Z7200,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7839,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4482 u100 100),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1485,Z6825,Z1485,Z1485⟩,⟨Z2258,Z7351,Z2258,Z2258⟩,(R u126 Z3202 126)⟩,⟨⟨(R Z702 u94 94),(R (R Z4814 u76 76) u100 100),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1744,Z6902,Z1744,Z1744⟩,⟨Z2454,(R Z7591 u28 28),Z2454,Z2454⟩,Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3835,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1028,(R Z5665 u100 100),Z1028,Z1028⟩,⟨Z1968,Z7080,Z1968,Z1968⟩,⟨Z2663,(R Z7754 u28 28),Z2663,Z2663⟩⟩,⟨⟨(R u7 Z335 7),Z4102,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1277 121),Z6741,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7251 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z2894⟩,⟨⟨(R Z540 u76 76),Z4532,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u63 Z1572 63),(R Z6847 u28 28),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R Z2316 u61 61),Z7387,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3323⟩,⟨⟨(R u71 Z739 71),(R Z4887 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1788,Z6934,Z1788,Z1788⟩,⟨Z2489,Z7616,Z2489,Z2489⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3658,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u96 Z800 96),(R Z5251 u100 100),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1832,(R Z6995 u28 28),Z1832,Z1832⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7689 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3880,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u82 Z1109 82),Z5710,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u71 Z2010 71),Z7148,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u20 Z2685 20),Z7792,(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨Z386,(R Z4322 u100 100),Z386,Z386⟩,⟨Z1372,Z6764,Z1372,Z1372⟩,⟨(R Z2187 u122 122),Z7280,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z631,Z4666,Z631,Z631⟩,⟨(R u96 (R Z1654 u94 94) 96),Z6870,(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨(R u62 Z2362 62),Z7455,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3725,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 (R u82 Z895 82) 90),(R Z5452 u100 100),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R u117 Z1900 117),Z7038,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2598,Z7714,Z2598,Z2598⟩⟩,⟨⟨Z294,(R Z3992 u76 76),Z294,Z294⟩,⟨(R u7 Z1149 7),Z5957,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2041,Z7180,Z2041,Z2041⟩,⟨(R (R u117 Z2766 117) u125 125),Z7822,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z436,Z4384,Z436,Z436⟩,⟨(R u96 (R u90 Z1421 90) 96),Z6791,(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨(R u107 Z2236 107),Z7304,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨Z666,(R Z4741 u76 76),Z666,Z666⟩,⟨(R u65 Z1701 65),Z6890,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2401,Z7486,Z2401,Z2401⟩,Z3441⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3782,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z966 u84 84),Z5544,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1951,Z7061,Z1951,Z1951⟩,⟨Z2646,(R Z7741 u28 28),Z2646,Z2646⟩⟩,⟨⟨(R u71 Z322 71),(R Z4044 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1206 u32 32),Z6725,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R (R Z2081 u100 100) u120 120),Z7221,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u126 Z2816 126),Z7849,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4487 u100 100),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6833,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2262,(R Z7358 u28 28),Z2262,Z2262⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z707 7),(R (R Z4841 u76 76) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1757,Z6911,Z1757,Z1757⟩,⟨Z2472,(R Z7596 u28 28),Z2472,Z2472⟩,Z3517⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3858,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1049 u53 53),(R Z5670 u100 100),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1973,Z7101,Z1973,Z1973⟩,⟨Z2667,(R Z7758 u28 28),Z2667,Z2667⟩⟩,⟨⟨(R u7 Z339 7),Z4116,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u90 Z1317 90),Z6745,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2145,Z7258,Z2145,Z2145⟩,(R u57 Z2939 57)⟩,⟨⟨Z551,Z4560,Z551,Z551⟩,⟨(R u96 Z1582 96),Z6852,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2325,Z7415,Z2325,Z2325⟩,Z3335⟩,⟨⟨(R u71 Z746 71),(R Z4967 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u107 Z1805 107),Z6940,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2495,Z7621,Z2495,Z2495⟩,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3666,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z823 1),(R Z5256 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1836,Z7003,Z1836,Z1836⟩,⟨(R u121 Z2547 121),(R Z7695 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3884,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u82 Z1121 82),(R Z5740 u120 120),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u71 Z2018 71),Z7154,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7801,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4330,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1378,Z6772,Z1378,Z1378⟩,⟨(R u107 Z2219 107),Z7285,(R u107 Z2219 107),(R u107 Z2219 107)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z646,(R Z4684 u120 120),Z646,Z646⟩,⟨Z1659,Z6874,Z1659,Z1659⟩,⟨(R u62 Z2368 62),Z7466,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3754,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 (R u82 Z910 82) 90),Z5471,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R u117 Z1911 117),Z7045,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2607 u122 122),Z7720,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z298,(R Z4006 u76 76),Z298,Z298⟩,⟨(R u71 Z1165 71),Z6245,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2047,Z7189,Z2047,Z2047⟩,⟨(R (R u117 Z2771 117) u125 125),Z7827,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z458,(R Z4412 u120 120),Z458,Z458⟩,⟨Z1447,Z6811,Z1447,Z1447⟩,⟨(R u107 Z2240 107),Z7326,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3117⟩,⟨⟨Z680,(R Z4746 u76 76),Z680,Z680⟩,⟨Z1720,Z6894,Z1720,Z1720⟩,⟨(R u63 Z2415 63),Z7576,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3824,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z976 20),(R Z5653 u100 100),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1955,Z7070,Z1955,Z1955⟩,⟨Z2652,(R Z7745 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z327 71),(R Z4074 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1235,Z6731,Z1235,Z1235⟩,⟨(R u57 Z2091 57),Z7240,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u63 Z2833 63)⟩,⟨⟨Z514,(R Z4496 u100 100),Z514,Z514⟩,⟨(R u62 Z1509 62),(R Z6839 u28 28),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u107 Z2274 107),Z7370,(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4846 u76 76) u100 100) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1762 u100 100),Z6920,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2480 u64 64),Z7606,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3524⟩⟩,⟨⟨⟨Z159,Z3862,Z159,Z159⟩,⟨(R u117 Z1067 117),(R (R Z5684 u100 100) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1977,Z7122,Z1977,Z1977⟩,⟨(R u20 Z2673 20),(R Z7762 u28 28),(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4206 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1341,Z6749,Z1341,Z1341⟩,⟨Z2160,Z7266,Z2160,Z2160⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨Z559,Z4570,Z559,Z559⟩,⟨(R Z1605 u127 127),Z6858,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2339,Z7428,Z2339,Z2339⟩,Z3351⟩,⟨⟨Z754,(R Z4995 u100 100),Z754,Z754⟩,⟨Z1820,Z6964,Z1820,Z1820⟩,⟨Z2500,(R Z7633 u28 28),Z2500,Z2500⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3675,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u82 (R u65 Z843 65) 82),(R Z5419 u100 100),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1842,Z7011,Z1842,Z1842⟩,⟨Z2560,Z7705,Z2560,Z2560⟩⟩,⟨⟨Z269,Z3915,Z269,Z269⟩,⟨(R u7 Z1135 7),(R Z5776 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2023 71),Z7160,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z7810,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u65 Z418 65),Z4344,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1385,Z6782,Z1385,Z1385⟩,⟨(R u107 Z2223 107),Z7294,(R u107 Z2223 107),(R u107 Z2223 107)⟩,(R u121 Z3048 121)⟩,⟨⟨Z651,Z4702,Z651,Z651⟩,⟨(R u1 Z1674 1),Z6878,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 Z2384 126),Z7472,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3759,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z919 20),(R Z5521 u100 100),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1925,Z7049,Z1925,Z1925⟩,⟨Z2632,Z7725,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z314 7),(R Z4018 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1172 71),Z6714,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2054,Z7195,Z2054,Z2054⟩,⟨(R u62 Z2787 62),Z7834,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R Z465 u26 26),(R Z4471 u100 100),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R Z1469 u61 61),Z6816,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2254,Z7341,Z2254,Z2254⟩,(R u62 Z3192 62)⟩,⟨⟨Z693,(R Z4774 u76 76),Z693,Z693⟩,⟨Z1729,Z6898,Z1729,Z1729⟩,⟨(R u107 Z2434 107),Z7587,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3469⟩⟩,⟨⟨⟨Z88,Z3829,Z88,Z88⟩,⟨(R (R u20 (R Z992 u18 18) 20) u28 28),(R Z5658 u100 100),(R (R u20 (R Z992 u18 18) 20) u28 28),(R (R u20 (R Z992 u18 18) 20) u28 28)⟩,⟨Z1962,Z7074,Z1962,Z1962⟩,⟨Z2659,(R Z7749 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z331 71),Z4092,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z6737,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u121 Z2117 121),Z7244,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u117 Z2864 117)⟩,⟨⟨(R Z519 u43 43),(R Z4508 u100 100),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1553,(R Z6843 u28 28),Z1553,Z1553⟩,⟨Z2306,Z7379,Z2306,Z2306⟩,Z3319⟩,⟨⟨(R u7 Z723 7),(R (R Z4856 u76 76) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1766,Z6925,Z1766,Z1766⟩,⟨Z2485,Z7610,Z2485,Z2485⟩,Z3572⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3868,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1084,(R (R Z5690 u100 100) u120 120),Z1084,Z1084⟩,⟨(R u7 Z1987 7),(R Z7128 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2677,Z7773,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z363 71),Z4216,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1359,Z6756,Z1359,Z1359⟩,⟨Z2166,Z7270,Z2166,Z2166⟩,(R u121 Z2961 121)⟩,⟨⟨Z602,Z4624,Z602,Z602⟩,⟨(R u96 Z1640 96),Z6862,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2346 u125 125),Z7439,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3359⟩,⟨⟨Z780,(R Z5000 u100 100),Z780,Z780⟩,⟨Z1824,Z6976,Z1824,Z1824⟩,⟨Z2504,(R Z7646 u28 28),Z2504,Z2504⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3651,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u96 Z787 96),(R Z5247 u100 100),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1829,Z6990,Z1829,Z1829⟩,⟨(R u57 Z2515 57),Z7673,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3877,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,(R (R Z5699 u100 100) u120 120),Z1105,Z1105⟩,⟨(R u7 Z1996 7),Z7139,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u20 Z2682 20),Z7784,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u71 Z368 71),Z4248,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1367,Z6761,Z1367,Z1367⟩,⟨(R Z2183 u122 122),Z7276,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z623,Z4652,Z623,Z623⟩,⟨(R u96 Z1651 96),Z6867,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u62 Z2356 62),(R Z7449 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3708,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z853 65),(R Z5448 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1894 u53 53),Z7029,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2587,Z7710,Z2587,Z2587⟩⟩,⟨⟨Z290,(R Z3976 u76 76),Z290,Z290⟩,⟨(R u7 Z1145 7),Z5855,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2035,Z7173,Z2035,Z2035⟩,⟨(R u117 Z2758 117),Z7819,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4360 u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1391,Z6788,Z1391,Z1391⟩,⟨(R u107 Z2232 107),Z7300,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z3092 u64 64)⟩,⟨⟨Z663,(R Z4736 u76 76),Z663,Z663⟩,⟨(R u65 Z1695 65),Z6886,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2393 126),Z7478,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3775,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z943,(R Z5527 u100 100),Z943,Z943⟩,⟨Z1948,Z7056,Z1948,Z1948⟩,⟨Z2643,(R Z7736 u28 28),Z2643,Z2643⟩⟩,⟨⟨(R u71 Z319 71),(R Z4030 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u20 Z1189 20),(R Z6721 u28 28),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R Z2078 u100 100),(R Z7217 u28 28),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7841,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z484,(R Z4483 u100 100),Z484,Z484⟩,⟨Z1487,Z6827,Z1487,Z1487⟩,⟨Z2259,(R Z7355 u28 28),Z2259,Z2259⟩,(R u126 Z3207 126)⟩,⟨⟨(R Z703 u94 94),(R Z4821 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1746,(R Z6907 u28 28),Z1746,Z1746⟩,⟨Z2455,(R Z7592 u28 28),Z2455,Z2455⟩,Z3503⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3837,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1044,(R Z5666 u100 100),Z1044,Z1044⟩,⟨Z1969,Z7096,Z1969,Z1969⟩,⟨Z2664,(R Z7755 u28 28),Z2664,Z2664⟩⟩,⟨⟨(R u7 Z336 7),(R Z4110 u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1279 121),Z6742,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2126 121),(R Z7252 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z2899 u64 64)⟩,⟨⟨Z547,(R Z4542 u120 120),Z547,Z547⟩,⟨(R Z1574 u32 32),Z6849,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2318 u61 61),Z7393,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3324⟩,⟨⟨(R u71 Z740 71),(R Z4896 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1790 u43 43),Z6937,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2490,Z7618,Z2490,Z2490⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3661,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u96 Z804 96),(R Z5252 u100 100),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1833,(R Z6996 u28 28),Z1833,Z1833⟩,⟨(R u121 Z2541 121),(R Z7690 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3881,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u82 Z1114 82),Z5711,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u71 Z2012 71),Z7149,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u20 Z2686 20),Z7798,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨Z387,(R Z4323 u100 100),Z387,Z387⟩,⟨Z1373,(R Z6769 u28 28),Z1373,Z1373⟩,⟨(R Z2188 u122 122),Z7281,(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u57 Z3020 57)⟩,⟨⟨Z632,Z4668,Z632,Z632⟩,⟨(R u96 (R Z1655 u94 94) 96),Z6871,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R u62 Z2364 62),Z7461,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3733,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 (R u82 Z899 82) 90),Z5454,(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1902,Z7040,Z1902,Z1902⟩,⟨(R u82 Z2599 82),Z7716,(R u82 Z2599 82),(R u82 Z2599 82)⟩⟩,⟨⟨Z295,(R Z3994 u76 76),Z295,Z295⟩,⟨(R u71 Z1158 71),Z5961,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2042,Z7182,Z2042,Z2042⟩,⟨(R (R u117 Z2767 117) u125 125),Z7823,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z440,Z4392,Z440,Z440⟩,⟨(R u90 Z1424 90),Z6792,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u107 Z2237 107),Z7305,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3107⟩,⟨⟨Z676,(R Z4743 u76 76),Z676,Z676⟩,⟨(R u65 Z1703 65),(R Z6891 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2403,Z7488,Z2403,Z2403⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3789,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z967 u84 84),Z5559,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1952,Z7062,Z1952,Z1952⟩,⟨Z2647,(R Z7742 u28 28),Z2647,Z2647⟩⟩,⟨⟨(R u71 Z324 71),Z4056,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u96 Z1210 96),Z6726,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R Z2082 u100 100) u120 120),Z7222,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u126 Z2818 126),Z7851,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z493,(R Z4490 u100 100),Z493,Z493⟩,⟨(R (R Z1497 u94 94) u125 125),Z6834,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2264 u43 43),(R Z7359 u28 28),(R Z2264 u43 43),(R Z2264 u43 43)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z710 7),(R (R Z4842 u76 76) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1759 u100 100),Z6913,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2475 u64 64),Z7599,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3519⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3859,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u117 Z1056 117),(R Z5680 u100 100),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1974,Z7102,Z1974,Z1974⟩,⟨Z2668,(R Z7759 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z340 7),Z4196,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z6746,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2151,Z7259,Z2151,Z2151⟩,(R u57 Z2940 57)⟩,⟨⟨Z553,Z4562,Z553,Z553⟩,⟨(R u96 Z1584 96),Z6854,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2330,Z7416,Z2330,Z2330⟩,Z3337⟩,⟨⟨(R u71 Z748 71),(R Z4991 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u107 Z1808 107),Z6942,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2497,Z7623,Z2497,Z2497⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3668,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z825 1),Z5292,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1837,Z7007,Z1837,Z1837⟩,⟨(R u121 Z2548 121),Z7698,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z247,Z3886,Z247,Z247⟩,⟨(R Z1126 u94 94),Z5745,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2019 71),Z7155,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z7803,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u1 Z402 1),Z4332,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1379,Z6773,Z1379,Z1379⟩,⟨(R u107 Z2220 107),Z7288,(R u107 Z2220 107),(R u107 Z2220 107)⟩,(R u57 Z3033 57)⟩,⟨⟨Z647,Z4688,Z647,Z647⟩,⟨(R u1 Z1663 1),Z6875,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2377 126),Z7468,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3756,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u82 Z913 82) u84 84),Z5488,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R u117 Z1914 117),Z7046,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2613,Z7721,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z304 7),(R Z4008 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1167 71),(R Z6545 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2048,Z7191,Z2048,Z2048⟩,⟨Z2772,Z7828,Z2772,Z2772⟩⟩,⟨⟨(R Z461 u26 26),Z4416,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1455,Z6812,Z1455,Z1455⟩,⟨(R u107 Z2241 107),Z7330,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3118 u122 122)⟩,⟨⟨Z687,(R (R Z4748 u76 76) u120 120),Z687,Z687⟩,⟨Z1723,Z6895,Z1723,Z1723⟩,⟨(R Z2423 u43 43),(R Z7578 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3449⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3825,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u20 Z977 20),(R Z5655 u100 100),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1956,Z7071,Z1956,Z1956⟩,⟨Z2655,(R Z7746 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z328 71),Z4080,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1248 57),Z6732,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2093 57),Z7241,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u63 Z2842 63)⟩,⟨⟨(R Z515 u43 43),(R (R Z4502 u100 100) u120 120),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u62 Z1510 62),(R Z6840 u28 28),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2294 u76 76) u100 100),Z7371,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨(R u7 Z719 7),(R (R Z4847 u76 76) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1763,(R Z6922 u28 28),Z1763,Z1763⟩,⟨Z2481,Z7607,Z2481,Z2481⟩,Z3528⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3863,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1070,(R Z5685 u100 100),Z1070,Z1070⟩,⟨(R u7 Z1981 7),Z7123,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2674,(R Z7764 u28 28),Z2674,Z2674⟩⟩,⟨⟨(R u7 Z344 7),(R Z4207 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1352,Z6751,Z1352,Z1352⟩,⟨Z2161,Z7267,Z2161,Z2161⟩,(R u121 Z2955 121)⟩,⟨⟨Z561,(R Z4578 u120 120),Z561,Z561⟩,⟨(R u96 Z1637 96),Z6859,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2342 u125 125),Z7436,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3352⟩,⟨⟨Z758,(R Z4996 u100 100),Z758,Z758⟩,⟨Z1821,Z6965,Z1821,Z1821⟩,⟨Z2501,Z7636,Z2501,Z2501⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3677,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u82 (R u65 Z845 65) 82),(R Z5443 u100 100),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1844,Z7014,Z1844,Z1844⟩,⟨Z2566,Z7706,Z2566,Z2566⟩⟩,⟨⟨Z270,(R Z3927 u100 100),Z270,Z270⟩,⟨(R u7 Z1137 7),Z5781,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2030,Z7162,Z2030,Z2030⟩,⟨(R u117 Z2746 117),Z7812,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4346,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1386,(R Z6783 u28 28),Z1386,Z1386⟩,⟨(R u107 Z2224 107),Z7295,(R u107 Z2224 107),(R u107 Z2224 107)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨Z652,Z4704,Z652,Z652⟩,⟨(R u1 Z1675 1),Z6879,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 Z2386 126),Z7474,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3760,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z922 20),(R Z5522 u100 100),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1928,Z7050,Z1928,Z1928⟩,⟨Z2633,Z7728,Z2633,Z2633⟩⟩,⟨⟨(R u7 Z315 7),(R Z4020 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1174 71),Z6715,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2055,Z7196,Z2055,Z2055⟩,⟨(R u62 Z2789 62),Z7835,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R Z466 u26 26),(R Z4472 u100 100),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R Z1470 u61 61),(R Z6819 u28 28),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2255,(R Z7343 u28 28),Z2255,Z2255⟩,(R u62 Z3193 62)⟩,⟨⟨Z696,(R Z4778 u76 76),Z696,Z696⟩,⟨Z1732,Z6899,Z1732,Z1732⟩,⟨(R u107 Z2438 107),(R Z7588 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3470⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3830,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u20 (R Z996 u18 18) 20) u28 28),(R (R Z5660 u100 100) u120 120),(R (R u20 (R Z996 u18 18) 20) u28 28),(R (R u20 (R Z996 u18 18) 20) u28 28)⟩,⟨Z1963,Z7075,Z1963,Z1963⟩,⟨Z2660,(R Z7750 u28 28),Z2660,Z2660⟩⟩,⟨⟨(R u71 Z332 71),Z4094,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z6738 u28 28),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u121 Z2119 121),(R Z7248 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨(R u107 Z532 107),Z4516,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1564,(R Z6844 u28 28),Z1564,Z1564⟩,⟨Z2308,Z7383,Z2308,Z2308⟩,Z3320⟩,⟨⟨(R u7 Z725 7),(R Z4861 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1768,Z6926,Z1768,Z1768⟩,⟨Z2486,Z7612,Z2486,Z2486⟩,Z3575⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3873,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1086,(R Z5691 u100 100),Z1086,Z1086⟩,⟨(R u7 Z1990 7),(R Z7130 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2678,Z7776,Z2678,Z2678⟩⟩,⟨⟨(R u71 Z364 71),Z4224,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1361,Z6757,Z1361,Z1361⟩,⟨Z2173,Z7272,Z2173,Z2173⟩,(R u121 Z2962 121)⟩,⟨⟨Z609,Z4628,Z609,Z609⟩,⟨(R u96 Z1641 96),Z6863,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R Z2347 u125 125),Z7442,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3372⟩,⟨⟨(R Z781 u32 32),Z5019,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1825,(R Z6982 u28 28),Z1825,Z1825⟩,⟨Z2505,(R Z7647 u28 28),Z2505,Z2505⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3653,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u96 Z794 96),(R Z5248 u100 100),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1830,(R Z6993 u28 28),Z1830,Z1830⟩,⟨(R u57 Z2516 57),Z7680,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3878,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1106,(R Z5700 u100 100),Z1106,Z1106⟩,⟨(R u7 Z1997 7),Z7145,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2683,Z7785,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z369 71),Z4316,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1369,Z6762,Z1369,Z1369⟩,⟨(R Z2185 u122 122),Z7278,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z625,Z4654,Z625,Z625⟩,⟨(R u96 Z1652 96),Z6868,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u62 Z2358 62),(R Z7451 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3710,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z854 65),(R Z5449 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1897 u53 53),Z7032,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u82 Z2590 82),Z7712,(R u82 Z2590 82),(R u82 Z2590 82)⟩⟩,⟨⟨Z292,(R Z3984 u76 76),Z292,Z292⟩,⟨(R u7 Z1146 7),(R Z5860 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2036,(R Z7178 u28 28),Z2036,Z2036⟩,⟨(R u117 Z2761 117),Z7820,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4364,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1392,Z6789,Z1392,Z1392⟩,⟨(R u107 Z2233 107),Z7301,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨Z664,(R (R Z4739 u76 76) u100 100),Z664,Z664⟩,⟨(R u65 Z1698 65),Z6888,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2394 126),Z7481,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3776,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z956,(R (R Z5529 u100 100) u120 120),Z956,Z956⟩,⟨Z1949,Z7059,Z1949,Z1949⟩,⟨Z2644,(R Z7737 u28 28),Z2644,Z2644⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4038 u76 76) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u20 Z1195 20),Z6723,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R (R Z2079 u100 100) u120 120),Z7219,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7844,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4484 u100 100),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1490,(R Z6829 u28 28),Z1490,Z1490⟩,⟨Z2260,(R Z7356 u28 28),Z2260,Z2260⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R Z704 u94 94),(R (R Z4838 u76 76) u100 100),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1755,Z6909,Z1755,Z1755⟩,⟨Z2461,(R Z7594 u28 28),Z2461,Z2461⟩,Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3840,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1046 u53 53),(R Z5667 u100 100),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1971,(R Z7097 u28 28),Z1971,Z1971⟩,⟨Z2665,(R Z7756 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z337 7),(R Z4112 u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1280 121),Z6743,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2128 121),(R Z7253 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z2900 u64 64)⟩,⟨⟨Z548,(R Z4544 u120 120),Z548,Z548⟩,⟨(R u96 Z1580 96),Z6850,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R Z2320 u61 61),Z7412,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3326⟩,⟨⟨(R u71 Z742 71),(R Z4925 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1791 u43 43),Z6938,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2491,Z7619,Z2491,Z2491⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3663,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z806 u76 76),(R Z5253 u100 100),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1834,(R Z6999 u28 28),Z1834,Z1834⟩,⟨(R u121 Z2542 121),(R Z7691 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3882,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u82 Z1115 82),(R Z5714 u120 120),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u71 Z2013 71),Z7150,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2694,Z7799,Z2694,Z2694⟩⟩,⟨⟨(R u1 Z389 1),(R Z4324 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1375,Z6770,Z1375,Z1375⟩,⟨(R u107 Z2216 107),Z7282,(R u107 Z2216 107),(R u107 Z2216 107)⟩,(R u57 Z3022 57)⟩,⟨⟨Z635,Z4674,Z635,Z635⟩,⟨(R u96 (R Z1656 u94 94) 96),Z6872,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R u62 Z2365 62),Z7463,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3735,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 (R u82 Z907 82) 90),Z5458,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R u117 Z1903 117),Z7042,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u82 Z2602 82),Z7718,(R u82 Z2602 82),(R u82 Z2602 82)⟩⟩,⟨⟨Z296,(R Z3996 u76 76),Z296,Z296⟩,⟨(R u71 Z1161 71),Z6005,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2044,Z7185,Z2044,Z2044⟩,⟨(R (R u117 Z2769 117) u125 125),Z7824,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z447,Z4396,Z447,Z447⟩,⟨(R u96 Z1427 96),(R Z6808 u28 28),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u107 Z2238 107),(R Z7322 u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3114⟩,⟨⟨Z677,(R Z4744 u76 76),Z677,Z677⟩,⟨Z1706,Z6892,Z1706,Z1706⟩,⟨(R u63 Z2404 63),Z7571,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3821,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z968 u84 84),Z5566,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1953,Z7064,Z1953,Z1953⟩,⟨Z2648,(R Z7743 u28 28),Z2648,Z2648⟩⟩,⟨⟨(R u71 Z325 71),Z4064,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u96 Z1222 96),Z6727,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2083,Z7225,Z2083,Z2083⟩,Z2825⟩,⟨⟨Z496,(R Z4492 u100 100),Z496,Z496⟩,⟨(R (R Z1498 u94 94) u125 125),Z6835,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u107 Z2269 107),Z7364,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z713 7),(R (R Z4843 u76 76) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1760 u100 100),Z6915,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2477 u64 64),Z7603,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3521⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3860,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R u117 Z1058 117),(R Z5681 u100 100),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1975,Z7105,Z1975,Z1975⟩,⟨(R u20 Z2670 20),(R Z7760 u28 28),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u7 Z341 7),Z4200,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z6747,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2157,Z7262,Z2157,Z2157⟩,(R u57 Z2945 57)⟩,⟨⟨Z555,Z4564,Z555,Z555⟩,⟨(R u96 Z1585 96),Z6856,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2334,Z7417,Z2334,Z2334⟩,Z3339⟩,⟨⟨(R u71 Z749 71),(R Z4992 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1814 u100 100),Z6960,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2498,Z7625,Z2498,Z2498⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3670,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z827 1),(R Z5300 u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1838,Z7009,Z1838,Z1838⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7699,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z267,(R Z3895 u76 76),Z267,Z267⟩,⟨Z1129,Z5768,Z1129,Z1129⟩,⟨(R u71 Z2021 71),Z7156,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2716 u84 84) u100 100),Z7808,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R u1 Z405 1),Z4340,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1381,Z6777,Z1381,Z1381⟩,⟨(R u107 Z2221 107),Z7290,(R u107 Z2221 107),(R u107 Z2221 107)⟩,(R u121 Z3046 121)⟩,⟨⟨Z649,(R Z4698 u120 120),Z649,Z649⟩,⟨(R u1 Z1666 1),Z6876,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2380 126),Z7470,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3757,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z917,Z5492,Z917,Z917⟩,⟨Z1919,Z7047,Z1919,Z1919⟩,⟨Z2619,Z7722,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z305 7),(R Z4010 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1169 71),Z6577,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2052,(R Z7192 u28 28),Z2052,Z2052⟩,⟨(R u62 Z2783 62),Z7830,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z462,(R Z4469 u100 100),Z462,Z462⟩,⟨Z1461,Z6813,Z1461,Z1461⟩,⟨Z2242,(R Z7333 u28 28),Z2242,Z2242⟩,(R Z3119 u122 122)⟩,⟨⟨Z689,(R Z4749 u76 76),Z689,Z689⟩,⟨Z1724,Z6896,Z1724,Z1724⟩,⟨(R u107 Z2428 107),Z7581,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3827,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z980 20),(R Z5656 u100 100),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1957,(R Z7072 u28 28),Z1957,Z1957⟩,⟨Z2657,(R Z7747 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z329 71),Z4082,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z6733,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7242,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R Z2848 u53 53)⟩,⟨⟨(R Z517 u43 43),(R (R Z4504 u100 100) u120 120),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u62 Z1520 62),(R Z6841 u28 28),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2295,Z7372,Z2295,Z2295⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨(R u7 Z720 7),(R Z4849 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1764 u100 100),Z6923,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2482,Z7608,Z2482,Z2482⟩,Z3531⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3864,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1076,(R Z5687 u100 100),Z1076,Z1076⟩,⟨(R u7 Z1984 7),Z7124,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u20 Z2675 20),Z7769,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4208 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1355,Z6753,Z1355,Z1355⟩,⟨Z2162,Z7268,Z2162,Z2162⟩,(R u121 Z2956 121)⟩,⟨⟨Z564,Z4582,Z564,Z564⟩,⟨(R u96 Z1638 96),Z6860,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2344 u125 125),Z7437,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3353⟩,⟨⟨Z771,(R Z4997 u100 100),Z771,Z771⟩,⟨Z1822,Z6969,Z1822,Z1822⟩,⟨Z2502,Z7637,Z2502,Z2502⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3689,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u82 (R u65 Z847 65) 82),(R Z5444 u100 100),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1871,Z7017,Z1871,Z1871⟩,⟨Z2581,Z7707,Z2581,Z2581⟩⟩,⟨⟨Z287,Z3947,Z287,Z287⟩,⟨(R u7 Z1139 7),Z5830,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2031,Z7165,Z2031,Z2031⟩,⟨(R u117 Z2749 117),Z7813,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4348,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1388,Z6785,Z1388,Z1388⟩,⟨(R u107 Z2225 107),(R Z7297 u28 28),(R u107 Z2225 107),(R u107 Z2225 107)⟩,(R u121 Z3059 121)⟩,⟨⟨Z653,(R Z4722 u120 120),Z653,Z653⟩,⟨(R u65 Z1689 65),Z6881,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2388 126),Z7475,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3761,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z926 20),(R Z5524 u100 100),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1931,Z7051,Z1931,Z1931⟩,⟨Z2635,(R Z7733 u28 28),Z2635,Z2635⟩⟩,⟨⟨(R u7 Z316 7),(R Z4022 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1175 71),Z6716,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2058,Z7198,Z2058,Z2058⟩,⟨(R u62 Z2790 62),Z7837,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4474 u100 100),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R Z1472 u61 61),Z6822,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2256,Z7346,Z2256,Z2256⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R Z699 u94 94),(R (R Z4801 u76 76) u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1735,Z6900,Z1735,Z1735⟩,⟨(R u107 Z2440 107),(R Z7589 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3471⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3831,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,(R Z5661 u100 100),Z1023,Z1023⟩,⟨Z1965,Z7076,Z1965,Z1965⟩,⟨Z2661,(R Z7751 u28 28),Z2661,Z2661⟩⟩,⟨⟨(R u71 Z333 71),Z4096,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1274 121),Z6739,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7249 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z2884⟩,⟨⟨(R u107 Z535 107),Z4524,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u63 Z1566 63),(R Z6845 u28 28),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2310,Z7384,Z2310,Z2310⟩,Z3321⟩,⟨⟨(R u71 Z733 71),(R Z4866 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1771,Z6928,Z1771,Z1771⟩,⟨Z2487,Z7613,Z2487,Z2487⟩,Z3579⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3874,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1101 u18 18),(R Z5693 u100 100),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u7 Z1992 7),(R Z7131 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u20 Z2679 20),Z7777,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨(R u71 Z365 71),Z4226,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1363 u28 28),Z6758,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2175,Z7273,Z2175,Z2175⟩,(R u121 Z2963 121)⟩,⟨⟨Z615,(R Z4640 u120 120),Z615,Z615⟩,⟨(R u96 Z1642 96),Z6864,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2348,(R Z7446 u28 28),Z2348,Z2348⟩,Z3373⟩,⟨⟨(R Z782 u32 32),Z5049,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1826,Z6985,Z1826,Z1826⟩,⟨Z2506,(R Z7648 u28 28),Z2506,Z2506⟩,Z3645⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31076 ok31076)
