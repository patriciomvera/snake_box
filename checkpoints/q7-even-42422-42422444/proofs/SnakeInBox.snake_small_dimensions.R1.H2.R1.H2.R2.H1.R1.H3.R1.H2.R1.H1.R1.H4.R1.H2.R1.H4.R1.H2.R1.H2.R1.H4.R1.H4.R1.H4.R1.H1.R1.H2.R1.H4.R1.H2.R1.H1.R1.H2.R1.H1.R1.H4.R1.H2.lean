import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s37474 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260743) (lf 57349) (lf 57349)) (node (lf 990879889489084564) (lf 7822194192156302082076) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14161584323) (lf 7674512144379207122956) (lf 14161584323) (lf 14161584323)) (lf 1585320401457250336)) (node (node (lf 1187977) (lf 3539315) (lf 1187977) (lf 1187977)) (node (lf 6778363941) (lf 8486457131592242069548) (lf 6778363941) (lf 6778363941)) (node (lf 13893214411) (lf 720658409657204758) (lf 13893214411) (lf 13893214411)) (lf 9076870067985174806694)) (node (node (lf 14026940553) (lf 837764092583575563) (lf 14026940553) (lf 14026940553)) (node (lf 1062946280693858444) (lf 8412670172889455689804) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 15101206673) (lf 974903)) (node (node (lf 18143619768341) (lf 6715317487938654404632) (lf 18143619768341) (lf 18143619768341)) (node (lf 135802505322663) (lf 1103503964831989786) (lf 135802505322663) (lf 135802505322663)) (lf 53332287332377) (lf 3227927))) (node (node (node (lf 1597573) (lf 3490133) (lf 1597573) (lf 1597573)) (node (lf 10805829783) (lf 7527109337371195686940) (lf 10805829783) (lf 10805829783)) (node (lf 13758931139) (lf 747674510937079820) (lf 13758931139) (lf 13758931139)) (lf 6913040483)) (node (node (lf 112711552868493) (lf 3539325) (lf 112711552868493) (lf 112711552868493)) (node (lf 88859811120685952352403462) (lf 7822257256844736544822) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1495237412451287052) (lf 8191291202118238208026) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1941733)) (node (node (lf 12013723795) (lf 1026920779659116598) (lf 12013723795) (lf 12013723795)) (node (lf 11745452199) (lf 8412679184486756958292) (lf 11745452199) (lf 11745452199)) (lf 14698569875) (lf 140754200477940)) (node (node (lf 5972893705) (lf 8412490000317058220056) (lf 5972893705) (lf 5972893705)) (node (lf 34638576050203) (lf 1103503967784779846) (lf 34638576050203) (lf 34638576050203)) (lf 122610245001371) (lf 3277089))) (node (node (node (lf 4630814725) (lf 3318163) (lf 4630814725) (lf 4630814725)) (node (lf 10625756950164884619280) (lf 8486466129995403804700) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8412670172895966150788) (lf 6051207677487115059220) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1603338648727339076)) (node (node (lf 647179) (lf 954846689523597319) (lf 647179) (lf 647179)) (node (lf 11812520072) (lf 9150539923744552026166) (lf 11812520072) (lf 11812520072)) (node (lf 5436465223) (lf 91266445148198) (lf 5436465223) (lf 5436465223)) (lf 7047094321)) (node (node (lf 117108525670547) (lf 963886877550231636) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466419) (lf 9150593984532266614870) (lf 1466419) (lf 1466419)) (lf 9003002017000365523092) (lf 210014103650366)) (node (node (lf 120407194837147) (lf 8486340027006813945880) (lf 120407194837147) (lf 120407194837147)) (node (lf 499757) (lf 7305577260705321746440) (lf 499757) (lf 499757)) (lf 14832738461) (lf 3178801))) (node (node (node (lf 581639) (lf 3424615) (lf 581639) (lf 581639)) (node (lf 2617548835) (lf 8264961094718503436332) (lf 2617548835) (lf 2617548835)) (node (lf 8486466157489704943750) (lf 6494019607249497178132) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 61029808136231)) (node (node (lf 1187857) (lf 774704900767711239) (lf 1187857) (lf 1187857)) (node (lf 26941055131685) (lf 7896161328929044070458) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972615) (lf 999906875724726340) (lf 14966972615) (lf 14966972615)) (lf 2023651)) (node (node (lf 84023517546408279781031942) (lf 1117010363385823243) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 417813) (lf 1103503963624030216) (lf 417813) (lf 417813)) (lf 122609976533143) (lf 3260681)) (node (node (lf 33537319477275) (lf 8412679151501408124952) (lf 33537319477275) (lf 33537319477275)) (node (lf 12819243169) (lf 891787499989942280) (lf 12819243169) (lf 12819243169)) (lf 123710025162911) (lf 3359035)))) (node (node (node (node (lf 548869) (lf 3342667) (lf 548869) (lf 548869)) (node (lf 1302559) (lf 8412490002516081475612) (lf 1302559) (lf 1302559)) (node (lf 15235342531) (lf 8781316788803793485836) (lf 15235342531) (lf 15235342531)) (lf 123710025212065)) (node (node (lf 352267) (lf 3424633) (lf 352267) (lf 352267)) (node (lf 125905692565667) (lf 8412679162496524402732) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410416439491) (lf 7674737329858134196246) (lf 120410416439491) (lf 120410416439491)) (lf 8121032805)) (node (node (lf 7674638256168252833928) (lf 981879282806915083) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228259887) (lf 8412679180088710447180) (lf 4228259887) (lf 4228259887)) (lf 6107603027) (lf 16712130791)) (node (node (lf 2214797335) (lf 7895909108658213191704) (lf 2214797335) (lf 2214797335)) (node (lf 1107989974220161190) (lf 1103503965503078436) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 12691900403601495457816) (lf 3195163))) (node (node (node (lf 1335443) (lf 3424599) (lf 1335443) (lf 1335443)) (node (lf 12819095707) (lf 8486340029205837201436) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311491) (lf 792710506137124876) (lf 125907840311491) (lf 125907840311491)) (lf 1876195)) (node (node (lf 112711552966797) (lf 3441023) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282355879) (lf 9150422830154240180278) (lf 12282355879) (lf 12282355879)) (node (lf 121509793849541) (lf 882793493800976416) (lf 121509793849541) (lf 121509793849541)) (lf 15906676909)) (node (node (lf 7748434236364146507923) (lf 1116992771199516679) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040452263) (lf 9150566961834990714964) (lf 16040452263) (lf 16040452263)) (lf 46734814781461) (lf 3113020)) (node (node (lf 720660063086346376) (lf 7527091320773662916632) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11584825526706189451290) (lf 134703731245130) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 999920078253801626) (lf 3260711))) (node (node (node (lf 13221568645) (lf 3473761) (lf 13221568645) (lf 13221568645)) (node (lf 10805829785) (lf 8486484144393913319452) (lf 10805829785) (lf 10805829785)) (node (lf 12027736546106338197510) (lf 675621313871790100) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1603338648727093284)) (node (node (lf 81605370723245044590002182) (lf 981868290710913048) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 10994466657705893576714) (lf 9150548930943806783542) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6375989323) (lf 8781505956480817807402) (lf 6375989323) (lf 6375989323)) (lf 202317119488048)) (node (node (lf 117108525670533) (lf 1026937269984591883) (lf 117108525670533) (lf 117108525670533)) (node (lf 417811) (lf 8412724223781565628506) (lf 417811) (lf 417811)) (lf 52232775721031) (lf 3162371)) (node (node (lf 102815008776339) (lf 8265060162915189489688) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228341815) (lf 5903633718300100444168) (lf 4228341815) (lf 4228341815)) (lf 6510338135) (lf 3309873))) (node (node (node (lf 1630343) (lf 3342697) (lf 1630343) (lf 1630343)) (node (lf 6644097059) (lf 7896044227642150830124) (lf 6644097059) (lf 6644097059)) (node (lf 14027366537) (lf 882786897804951572) (lf 14027366537) (lf 14027366537)) (lf 131407143526599)) (node (node (lf 2214731785) (lf 954848888546885639) (lf 2214731785) (lf 2214731785)) (node (lf 11068316686594672508964) (lf 8265105217603160948794) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 53331750412365) (lf 999910174259609674) (lf 53331750412365) (lf 53331750412365)) (lf 1859763)) (node (node (lf 118208171548823) (lf 1117012563415990362) (lf 118208171548823) (lf 118208171548823)) (node (lf 4093943829) (lf 1103475376589717516) (lf 4093943829) (lf 4093943829)) (lf 999917328870719638) (lf 3260685)) (node (node (lf 10478020867438799962132) (lf 8412697165899917639704) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 12752126112) (lf 74773770731528) (lf 12752126112) (lf 12752126112)) (lf 8265145767599913156766) (lf 3162431)))) (node (node (node (node (lf 548875) (lf 3490125) (lf 548875) (lf 548875)) (node (lf 6375612447) (lf 7527091322972686172188) (lf 6375612447) (lf 6375612447)) (node (lf 1613893) (lf 6272586616372495335436) (lf 1613893) (lf 1613893)) (lf 141302345375905)) (node (node (lf 42333143932933) (lf 3187075) (lf 42333143932933) (lf 42333143932933)) (node (lf 125905692565637) (lf 9150566939844758159404) (lf 125905692565637) (lf 125905692565637)) (node (lf 981897982156300482) (lf 8191291199919214952470) (lf 981897982156300482) (lf 981897982156300482)) (lf 16040878251)) (node (node (lf 1812127763) (lf 1116987273641295883) (lf 1812127763) (lf 1812127763)) (node (lf 7449468971) (lf 8412724216084984234060) (lf 7449468971) (lf 7449468971)) (lf 14430150867) (lf 16577781943)) (node (node (lf 5972893719) (lf 9150287705672744402968) (lf 5972893719) (lf 5972893719)) (node (lf 9076653868811560468630) (lf 1103490772168654896) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 52232909840411) (lf 3375389))) (node (node (node (lf 1089541) (lf 3342681) (lf 1089541) (lf 1089541)) (node (lf 14966841503) (lf 9150503880653881835548) (lf 14966841503) (lf 14966841503)) (node (lf 13758931077) (lf 7674737324360576057356) (lf 13758931077) (lf 13758931077)) (lf 15504007363)) (node (node (lf 918828892453732493) (lf 136348502523915) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11879637157) (lf 8265060179407863906358) (lf 11879637157) (lf 11879637157)) (node (lf 8707854109071898132676) (lf 765702102512386084) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 909391)) (node (node (lf 1946361877) (lf 963872583899070522) (lf 1946361877) (lf 1946361877)) (node (lf 3288702993) (lf 8486529211176512684116) (lf 3288702993) (lf 3288702993)) (lf 1531270608053633044) (lf 2007277)) (node (node (lf 87971199107208) (lf 8264961083723387158552) (lf 87971199107208) (lf 87971199107208)) (node (lf 102816351084699) (lf 134705073340504) (lf 102816351084699) (lf 102816351084699)) (lf 14832853205) (lf 3195179))) (node (node (node (lf 11074183301) (lf 3375461) (lf 11074183301) (lf 11074183301)) (node (lf 10805813393) (lf 9150593952646429409308) (lf 10805813393) (lf 10805813393)) (node (lf 13893165251) (lf 693635712381304852) (lf 13893165251) (lf 13893165251)) (lf 1099004218327990436)) (node (node (lf 1695889) (lf 1026904284635267079) (lf 1695889) (lf 1695889)) (node (lf 102815948431523) (lf 8486511180285328752694) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449862223) (lf 999895880608448560) (lf 7449862223) (lf 7449862223)) (lf 811091)) (node (node (lf 954848892909928580) (lf 1117009264881107028) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12550856883) (lf 9150612001129799385178) (lf 12550856883) (lf 12550856883)) (lf 52232641372183) (lf 3293443)) (node (node (lf 837756402579759250) (lf 7896161310237346398232) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4228309023) (lf 7305604282303086018568) (lf 4228309023) (lf 4228309023)) (lf 6376087631) (lf 3473717))) (node (node (node (lf 1188959098322862084) (lf 3441009) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15235063971) (lf 7896125292435443646508) (lf 15235063971) (lf 15235063971)) (node (lf 13289160840) (lf 8191291198819703324692) (lf 13289160840) (lf 13289160840)) (lf 135805726941351)) (node (node (lf 5436088337) (lf 1008892084880637959) (lf 5436088337) (lf 5436088337)) (node (lf 97318390292645) (lf 9150566947541339553850) (lf 97318390292645) (lf 97318390292645)) (node (lf 6510223377) (lf 122052770775128) (lf 6510223377) (lf 6510223377)) (lf 2007269)) (node (node (lf 118209782145171) (lf 1117015861950873696) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228309031) (lf 134699570495500) (lf 4228309031) (lf 4228309031)) (lf 9076798001593970114710) (lf 3260687)) (node (node (lf 88521223397525) (lf 8486511163792654336024) (lf 88521223397525) (lf 88521223397525)) (node (lf 17181311136) (lf 6051198665889813790732) (lf 17181311136) (lf 17181311136)) (lf 1004422578034032798) (lf 3309887)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375445) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228112407) (lf 8264961085922410414108) (lf 4228112407) (lf 4228112407)) (node (lf 46734412128261) (lf 7010501415318493364236) (lf 46734412128261) (lf 46734412128261)) (lf 9445746397716005126304)) (node (node (lf 86321394720901) (lf 3416479) (lf 86321394720901) (lf 86321394720901)) (node (lf 10846928735012479320070) (lf 8486529189186280128556) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535388872717) (lf 882790195266093082) (lf 44535388872717) (lf 44535388872717)) (lf 130857723248810)) (node (node (lf 10403094675) (lf 963870384875814966) (lf 10403094675) (lf 10403094675)) (node (lf 11879702699) (lf 9150611993433217990732) (lf 11879702699) (lf 11879702699)) (lf 14698602707) (lf 8121147497)) (node (node (lf 5972893717) (lf 7822194189957278826520) (lf 5972893717) (lf 5972893717)) (node (lf 991257) (lf 134702925938750) (lf 991257) (lf 991257)) (lf 1558295504352788506) (lf 3522845))) (node (node (node (lf 4630585349) (lf 3473755) (lf 4630585349) (lf 4630585349)) (node (lf 53328528777233) (lf 8486457122796149047324) (lf 53328528777233) (lf 53328528777233)) (node (lf 125908377247941) (lf 936825695286984716) (lf 125908377247941) (lf 125908377247941)) (lf 1876069)) (node (node (lf 385041) (lf 774702701744422923) (lf 385041) (lf 385041)) (node (lf 96768164659336) (lf 7896161326730020814902) (lf 96768164659336) (lf 96768164659336)) (node (lf 8707854107422429315212) (lf 792723701350400036) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 131407076245678)) (node (node (lf 5704491029) (lf 1026932871938015243) (lf 5704491029) (lf 5704491029)) (node (lf 1450159) (lf 8486484176279750525014) (lf 1450159) (lf 1450159)) (lf 121510330671253) (lf 7449862207)) (node (node (lf 85231410240267290920763402) (lf 7822257240352062128152) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 102816283967642) (lf 630578720528236552) (lf 102816283967642) (lf 102816283967642)) (lf 15101305037) (lf 3440941))) (node (node (node (lf 1105927) (lf 3506533) (lf 1105927) (lf 1105927)) (node (lf 15100813465) (lf 7527091331768779194412) (lf 15100813465) (lf 15100813465)) (node (lf 15503843527) (lf 6272631656766815633428) (lf 15503843527) (lf 15503843527)) (lf 61029942616135)) (node (node (lf 1433759) (lf 1035911484024225803) (lf 1433759) (lf 1433759)) (node (lf 12550791339) (lf 9150620988537844842550) (lf 12550791339) (lf 12550791339)) (node (lf 16040730831) (lf 104460584681534) (lf 16040730831) (lf 16040730831)) (lf 2023669)) (node (node (lf 84022336846697872777953286) (lf 1026938369496236039) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12550824083) (lf 9150621011627589025888) (lf 12550824083) (lf 12550824083)) (lf 122609976631495) (lf 3514795)) (node (node (lf 981886983952621714) (lf 8486457120597125791768) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819325087) (lf 747672311913824264) (lf 12819325087) (lf 12819325087)) (lf 123710025195735) (lf 3211577))) (node (node (node (lf 10268778629) (lf 3539313) (lf 10268778629) (lf 10268778629)) (node (lf 12013887651) (lf 7896161321232462676012) (lf 12013887651) (lf 12013887651)) (node (lf 12175202411205714526218) (lf 7674539171474529533974) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 1108016365720846502)) (node (node (lf 11879456909) (lf 1035913683047514123) (lf 11879456909) (lf 11879456909)) (node (lf 792728653582860428) (lf 9150611983537613340730) (lf 792728653582860428) (lf 792728653582860428)) (lf 15101206735) (lf 8121147495)) (node (node (lf 7896026202252887867526) (lf 1117018059967332363) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015642841255) (lf 134700107235348) (lf 105015642841255) (lf 105015642841255)) (lf 66526963769431) (lf 3195157)) (node (node (lf 88521223348365) (lf 9150620972045170425880) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033746499) (lf 7010429357724455305228) (lf 5033746499) (lf 5033746499)) (lf 53332689952801) (lf 3195205))))) (node (node (node (node (node (lf 90117) (lf 3293511) (lf 90117) (lf 90117)) (node (lf 990879889489084556) (lf 7895981168451274506268) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15235326147) (lf 666609716570521612) (lf 15235326147) (lf 15235326147)) (lf 12986944728738332016672)) (node (node (lf 1253513) (lf 3252619) (lf 1253513) (lf 1253513)) (node (lf 6778298373) (lf 9150539918246993887276) (lf 6778298373) (lf 6778298373)) (node (lf 120410282221763) (lf 8191102048734865047574) (lf 120410282221763) (lf 120410282221763)) (lf 7047274597)) (node (node (lf 11879587985) (lf 918828887084204043) (lf 11879587985) (lf 11879587985)) (node (lf 1433647) (lf 8486457149184428113996) (lf 1433647) (lf 1433647)) (lf 1008921229322190992) (lf 7986798679)) (node (node (lf 13745439023113) (lf 6862891440528599253016) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802505322647) (lf 134700912541728) (lf 135802505322647) (lf 135802505322647)) (lf 66526426865689) (lf 3277079))) (node (node (node (lf 1204359) (lf 3539285) (lf 1204359) (lf 1204359)) (node (lf 12819112095) (lf 7822257242551085383708) (lf 12819112095) (lf 12819112095)) (node (lf 14295802051) (lf 765688908372852748) (lf 14295802051) (lf 14295802051)) (lf 6778806339)) (node (node (lf 95118293049477) (lf 3359103) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745419427) (lf 7896044233139708969014) (lf 11745419427) (lf 11745419427)) (node (lf 1495239061920055308) (lf 999883785980543002) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1941709)) (node (node (lf 14161207443) (lf 1026920777309929483) (lf 14161207443) (lf 14161207443)) (node (lf 12819226795) (lf 8486466160781729382484) (lf 12819226795) (lf 12819226795)) (lf 8043744303020015894674) (lf 140754200477940)) (node (node (lf 88520954929301) (lf 8486276976612030644248) (lf 88520954929301) (lf 88520954929301)) (node (lf 11584834534455804051498) (lf 134703462809670) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 120410684874907) (lf 3162407))) (node (node (node (lf 9463472261) (lf 3375457) (lf 9463472261) (lf 9463472261)) (node (lf 10625756950164750401552) (lf 9150548916650155622428) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1630279) (lf 6493929535256949604372) (lf 1630279) (lf 1630279)) (lf 1603338648727339044)) (node (node (lf 385055) (lf 954846692946640920) (lf 385055) (lf 385055)) (node (lf 11812503688) (lf 8265105215404137693238) (lf 11812503688) (lf 11812503688)) (node (lf 6376005711) (lf 1071947978162110502) (lf 6376005711) (lf 6376005711)) (lf 202317522337872)) (node (node (lf 86321931657349) (lf 981901273039798279) (lf 86321931657349) (lf 86321931657349)) (node (lf 450611) (lf 8486529212276024311894) (lf 450611) (lf 450611)) (lf 1098999269653250196) (lf 17249018081)) (node (node (lf 102814874558611) (lf 9150422813661565763608) (lf 102814874558611) (lf 102814874558611)) (node (lf 499741) (lf 666607517547266056) (lf 499741) (lf 499741)) (lf 1826911) (lf 3211569))) (node (node (node (lf 1122439) (lf 3457383) (lf 1122439) (lf 1122439)) (node (lf 2885984291) (lf 8412535047308448284716) (lf 2885984291) (lf 2885984291)) (node (lf 14027382981) (lf 792714904183635988) (lf 14027382981) (lf 14027382981)) (lf 108203214782563847118798918)) (node (node (lf 1140957193) (lf 774704900767711243) (lf 1140957193) (lf 1140957193)) (node (lf 26941055131661) (lf 8265096210403906191418) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714439) (lf 7674755370644922777670) (lf 16040714439) (lf 16040714439)) (lf 2023635)) (node (node (lf 100615582834835) (lf 1008926169741606923) (lf 100615582834835) (lf 100615582834835)) (node (lf 499749) (lf 134699302060040) (lf 499749) (lf 499749)) (lf 135804653068439) (lf 3293449)) (node (node (lf 15944730714125) (lf 8486466127796380549144) (lf 15944730714125) (lf 15944730714125)) (node (lf 17248542897) (lf 909801897425715208) (lf 17248542897) (lf 17248542897)) (lf 122610245099727) (lf 3391803)))) (node (node (node (node (lf 548871) (lf 3375437) (lf 548871) (lf 548871)) (node (lf 2214846491) (lf 8486276978811053899804) (lf 2214846491) (lf 2214846491)) (node (lf 14161633475) (lf 7674521151578461880332) (lf 14161633475) (lf 14161633475)) (lf 141302345490641)) (node (node (lf 614411) (lf 3449251) (lf 614411) (lf 614411)) (node (lf 11611185285) (lf 8486466138791496826924) (lf 11611185285) (lf 11611185285)) (node (lf 13893198019) (lf 8191246163922941165590) (lf 13893198019) (lf 13893198019)) (lf 1621361843598311524)) (node (node (lf 1204243) (lf 1008900880973791243) (lf 1204243) (lf 1204243)) (node (lf 7449485359) (lf 8486466156383682871372) (lf 7449485359) (lf 7449485359)) (lf 6107619411) (lf 16712130775)) (node (node (lf 48930482233367) (lf 8264843990133075312664) (lf 48930482233367) (lf 48930482233367)) (node (lf 1107989974220161174) (lf 134701181108260) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 12691900407449987498008) (lf 3244315))) (node (node (node (lf 1597587) (lf 3490135) (lf 1597587) (lf 1597587)) (node (lf 14966579355) (lf 9150422815860589019164) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182403) (lf 792710507210866700) (lf 125908377182403) (lf 125908377182403)) (lf 15369789635)) (node (node (lf 774704907479523460) (lf 3473791) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 15503581351) (lf 7822338321638029361206) (lf 15503581351) (lf 15503581351)) (node (lf 130305886871749) (lf 8191237162221244547104) (lf 130305886871749) (lf 130305886871749)) (lf 15906480301)) (node (node (lf 1220629) (lf 1116992772206690358) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 8412724220483030745172) (lf 16040583343) (lf 16040583343)) (lf 48933972254741) (lf 2105589)) (node (node (lf 720660063086346376) (lf 7822239225953552613400) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105015911276715) (lf 1103503968455868496) (lf 105015911276715) (lf 105015911276715)) (lf 990912328639266970) (lf 3309863))) (node (node (node (lf 10000375941) (lf 3490145) (lf 10000375941) (lf 10000375941)) (node (lf 15100813471) (lf 9150566931048665137180) (lf 15100813471) (lf 15100813471)) (node (lf 12027736550504384708614) (lf 8191029990041315360788) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 130307497435301)) (node (node (lf 1187975) (lf 1008889885857349639) (lf 1187975) (lf 1187975)) (node (lf 10994520702000933650442) (lf 8412697182392592056374) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7449731147) (lf 882798991359115306) (lf 7449731147) (lf 7449731147)) (lf 974947)) (node (node (lf 702645114753925252) (lf 1035944469373550599) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3959873587) (lf 8486511200076538052698) (lf 3959873587) (lf 3959873587)) (lf 52232775720983) (lf 3187075)) (node (node (lf 120407194820755) (lf 8412634115505134338072) (lf 120407194820755) (lf 120407194820755)) (node (lf 4228341807) (lf 675614716802023432) (lf 4228341807) (lf 4228341807)) (lf 6510338127) (lf 3375413))) (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (node (lf 11208532131) (lf 8264979109117012951084) (lf 11208532131) (lf 11208532131)) (node (lf 13960265924) (lf 8191246162823429537812) (lf 13960265924) (lf 13960265924)) (lf 131407143526567)) (node (node (lf 3288473609) (lf 954848891969896476) (lf 3288473609) (lf 3288473609)) (node (lf 11068316686594672508940) (lf 8412679170193105797178) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 6510223439) (lf 999913472794493008) (lf 6510223439) (lf 6510223439)) (lf 1728691)) (node (node (lf 118209782161559) (lf 1117012562409111563) (lf 118209782161559) (lf 118209782161559)) (node (lf 1387141673934684180) (lf 1103478675124649996) (lf 1387141673934684180) (lf 1387141673934684180)) (lf 1108007568553951382) (lf 3162383)) (node (node (lf 10478020867438799962124) (lf 8486484142194890063896) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 17181425840) (lf 5534689831825006821388) (lf 17181425840) (lf 17181425840)) (lf 1008928926708973726) (lf 3211583)))) (node (node (node (node (lf 286739) (lf 3539277) (lf 286739) (lf 286739)) (node (lf 2080595991) (lf 7822239228152575868956) (lf 2080595991) (lf 2080595991)) (node (lf 46734412128323) (lf 7453178237092054122508) (lf 46734412128323) (lf 46734412128323)) (lf 1153045214564942032)) (node (node (lf 42334217805837) (lf 3219847) (lf 42334217805837) (lf 42334217805837)) (node (lf 1026915284114751620) (lf 8412724198492798189612) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1679437) (lf 999881586957287446) (lf 1679437) (lf 1679437)) (lf 16040681643)) (node (node (lf 3422740499) (lf 918834388602028086) (lf 3422740499) (lf 3422740499)) (node (lf 4228243495) (lf 8486511192379956658252) (lf 4228243495) (lf 4228243495)) (lf 14698586323) (lf 16577650871)) (node (node (lf 18143619751945) (lf 6715389545532692463640) (lf 18143619751945) (lf 18143619751945)) (node (lf 450585) (lf 1103492971191943216) (lf 450585) (lf 450585)) (lf 1558297154224275530) (lf 3391773))) (node (node (node (lf 872488965) (lf 3359067) (lf 872488965) (lf 872488965)) (node (lf 8191210140627843104918) (lf 7896161312436369653788) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15369674949) (lf 909804096448970764) (lf 15369674949) (lf 15369674949)) (lf 15504007331)) (node (node (lf 918828892453707908) (lf 702645113813434392) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11208532105) (lf 8412634131997808754742) (lf 11208532105) (lf 11208532105)) (node (lf 8117504253868195217548) (lf 765702103586127908) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 909359)) (node (node (lf 46731190542357) (lf 1035930175722176523) (lf 46731190542357) (lf 46731190542357)) (node (lf 1369121227842879504) (lf 9150611997831264501844) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 1531272257522401300) (lf 2007261)) (node (node (lf 87971199090824) (lf 8412535036313332006936) (lf 87971199090824) (lf 87971199090824)) (node (lf 104466155454634) (lf 134705073422430) (lf 104466155454634) (lf 104466155454634)) (lf 14832853197) (lf 3309867))) (node (node (node (lf 13221666949) (lf 3391845) (lf 13221666949) (lf 13221666949)) (node (lf 15100813469) (lf 8486529180390187106332) (lf 15100813469) (lf 15100813469)) (node (lf 14430036163) (lf 7674566191972782178324) (lf 14430036163) (lf 14430036163)) (lf 9003074083391570215076)) (node (node (lf 1302663) (lf 1026904286984699928) (lf 1302663) (lf 1302663)) (node (lf 11611234467) (lf 9150593966940080570422) (lf 11611234467) (lf 11611234467)) (node (lf 14027448523) (lf 96764003287088) (lf 14027448523) (lf 14027448523)) (lf 811059)) (node (node (lf 954848893111279748) (lf 1117009263874179083) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12282388643) (lf 9150621008329054142554) (lf 12282388643) (lf 12282388643)) (lf 103367511432038939215151174) (lf 3318163)) (node (node (lf 981871590655615122) (lf 8043735262827291246616) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11732412989545260630046) (lf 693629115311538184) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 6376087583) (lf 3506485))) (node (node (node (lf 1188963496369373188) (lf 3457393) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11476983971) (lf 8265060173910305767468) (lf 11476983971) (lf 11476983971)) (node (lf 13960265864) (lf 999880487445659668) (lf 13960265864) (lf 13960265864)) (lf 131407143297191)) (node (node (lf 5436219409) (lf 1008892084880637963) (lf 5436219409) (lf 5436219409)) (node (lf 97318390292621) (lf 8486511182484352008250) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396644407632502292496) (lf 130849266532440) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 2007253)) (node (node (lf 118209782210711) (lf 1117015860944044043) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228309015) (lf 1103472078591655956) (lf 4228309015) (lf 4228309015)) (lf 53332287348821) (lf 3293455)) (node (node (lf 88521223397517) (lf 9150593950447406153752) (lf 88521223397517) (lf 88521223397517)) (node (lf 1597507) (lf 6124985642184786214924) (lf 1597507) (lf 1597507)) (lf 1843297) (lf 3350935)))) (node (node (node (node (lf 1106053) (lf 3391829) (lf 1106053) (lf 1106053)) (node (lf 6375596055) (lf 8412535038512355262492) (lf 6375596055) (lf 6375596055)) (node (lf 55531042021381) (lf 738667310608580620) (lf 55531042021381) (lf 55531042021381)) (lf 1153045214564843680)) (node (node (lf 95117487743109) (lf 3441021) (lf 95117487743109) (lf 95117487743109)) (node (lf 10847144907794593103878) (lf 9150611975841031946284) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1495239061920104516) (lf 7674737332057157451802) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 130857723052202)) (node (node (lf 12013707411) (lf 981884780365135879) (lf 12013707411) (lf 12013707411)) (node (lf 11879702695) (lf 9150621000632472748108) (lf 11879702695) (lf 11879702695)) (lf 14430134467) (lf 8121147481)) (node (node (lf 2214797321) (lf 7895981166252251250712) (lf 2214797321) (lf 2214797321)) (node (lf 171531867439128) (lf 1103496271069052996) (lf 171531867439128) (lf 171531867439128)) (lf 12765570287405265141786) (lf 3178785))) (node (node (node (lf 1409392645) (lf 3490139) (lf 1409392645) (lf 1409392645)) (node (lf 53328528744465) (lf 9150539909450900865052) (lf 53328528744465) (lf 53328528744465)) (node (lf 117111747289221) (lf 999876089399148556) (lf 117111747289221) (lf 117111747289221)) (lf 57731139264581)) (node (node (lf 647185) (lf 819738698689216519) (lf 647185) (lf 647185)) (node (lf 11812520100) (lf 8265096208204882935862) (lf 11812520100) (lf 11812520100)) (node (lf 8707854109071898083468) (lf 8191210143922015158310) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7449944145)) (node (node (lf 83418980732527781374738436) (lf 1035940071326973963) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1450157) (lf 9150566962934502342742) (lf 1450157) (lf 1450157)) (lf 1098999269653364932) (lf 210014640652382)) (node (node (lf 85232590957989897410068490) (lf 7896044216647034552344) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 499771) (lf 5534689829625983565832) (lf 499771) (lf 499771)) (lf 15101304989) (lf 3457325))) (node (node (node (lf 73735) (lf 3539301) (lf 73735) (lf 73735)) (node (lf 15100813457) (lf 7822239236948668891180) (lf 15100813457) (lf 15100813457)) (node (lf 15503909063) (lf 6493992585651732906004) (lf 15503909063) (lf 15503909063)) (lf 61029942616103)) (node (node (lf 1695903) (lf 1116976278524854279) (lf 1695903) (lf 1695903)) (node (lf 12550758563) (lf 7896125300132025040954) (lf 12550758563) (lf 12550758563)) (node (lf 13893198023) (lf 7674737355146901635140) (lf 13893198023) (lf 13893198023)) (lf 2007267)) (node (node (lf 84023517438318590189256710) (lf 1026938369496236043) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 837769598262853778) (lf 9150621013826612281444) (lf 837769598262853778) (lf 837769598262853778)) (lf 122609976631447) (lf 3178761)) (node (node (lf 1286173) (lf 9150539907251877609496) (lf 1286173) (lf 1286173)) (node (lf 12819292335) (lf 7674737322161552801800) (lf 12819292335) (lf 12819292335)) (lf 123710025195727) (lf 3227961))) (node (node (node (lf 1122437) (lf 3359091) (lf 1122437) (lf 1122437)) (node (lf 15235113123) (lf 8043735273822407524396) (lf 15235113123) (lf 15235113123)) (node (lf 12175256455500754599946) (lf 693636811892932630) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1071983720075411622)) (node (node (lf 14026940557) (lf 1116978478555529244) (lf 14026940557) (lf 14026940557)) (node (lf 1062946280693907620) (lf 9150620990736868098106) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 15101206733) (lf 8121147479)) (node (node (lf 7896026205551489900678) (lf 1117019159478976519) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 105015642841239) (lf 134700107366420) (lf 105015642841239) (lf 105015642841239)) (lf 53332287348761) (lf 3227925)) (node (node (lf 121506840682645) (lf 6715389547731715719196) (lf 121506840682645) (lf 121506840682645)) (node (lf 6644359235) (lf 7231790286609372577804) (lf 6644359235) (lf 6644359235)) (lf 53332287299617) (lf 3162439))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 155653) (lf 155653)) (node (lf 990878240020267148) (lf 8043555121041219354652) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13624729795) (lf 8191020978444014092300) (lf 13624729795) (lf 13624729795)) (lf 1585320401054597152)) (node (node (lf 106507) (lf 3375481) (lf 106507) (lf 106507)) (node (lf 11611185315) (lf 8043744281021662281772) (lf 11611185315) (lf 11611185315)) (node (lf 13758980291) (lf 792716003695263766) (lf 13758980291) (lf 13758980291)) (lf 66527500755045)) (node (node (lf 14027071633) (lf 954857684640038923) (lf 14027071633) (lf 14027071633)) (node (lf 3288719403) (lf 9150539935839179931724) (lf 3288719403) (lf 3288719403)) (lf 1728595) (lf 7986798647)) (node (node (lf 1677910037) (lf 7526974227183351070744) (lf 1677910037) (lf 1677910037)) (node (lf 135801968320663) (lf 1103503965234642976) (lf 135801968320663) (lf 135801968320663)) (lf 66526963769369) (lf 3293463))) (node (node (node (lf 1335431) (lf 3359063) (lf 1335431) (lf 1335431)) (node (lf 14966595743) (lf 8264979100320919928860) (lf 14966595743) (lf 14966595743)) (node (lf 15369543875) (lf 765688909446594572) (lf 15369543875) (lf 15369543875)) (lf 6778806307)) (node (node (lf 112710479093893) (lf 3383707) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282290339) (lf 8264979114614571089974) (lf 12282290339) (lf 12282290339)) (node (lf 114912724082885) (lf 765699903489130528) (lf 114912724082885) (lf 114912724082885)) (lf 1941677)) (node (node (lf 12013756563) (lf 1035927978913873974) (lf 12013756563) (lf 12013756563)) (node (lf 16040452267) (lf 9150548947436481200212) (lf 16040452267) (lf 16040452267)) (lf 1744981) (lf 16712122612)) (node (node (lf 84122774184073) (lf 9150359763266782461976) (lf 84122774184073) (lf 84122774184073)) (node (lf 11584834534455804051482) (lf 1103496271471706186) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 999920078253867210) (lf 3211559))) (node (node (node (lf 10000343173) (lf 3408225) (lf 10000343173) (lf 10000343173)) (node (lf 88521357631641) (lf 8265123215508996046876) (lf 88521357631641) (lf 88521357631641)) (node (lf 56630687883331) (lf 7010438369321756573716) (lf 56630687883331) (lf 56630687883331)) (lf 13134550210374361710628)) (node (node (lf 647199) (lf 954846689523597323) (lf 647199) (lf 647199)) (node (lf 1400875) (lf 8412679167994082541622) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 792726998811541546) (lf 7449747535) (lf 7449747535)) (lf 202317522337840)) (node (node (lf 117108525703317) (lf 1008922873824018516) (lf 117108525703317) (lf 117108525703317)) (node (lf 483379) (lf 9150611998930776129622) (lf 483379) (lf 483379)) (lf 1761367) (lf 2105593)) (node (node (lf 120407060603027) (lf 7822338305145354944536) (lf 120407060603027) (lf 120407060603027)) (node (lf 4094009373) (lf 666607518621007880) (lf 4094009373) (lf 4094009373)) (lf 53332690034775) (lf 3244337))) (node (node (node (lf 1237127) (lf 3178857) (lf 1237127) (lf 1237127)) (node (lf 2886000675) (lf 9150404810258172526636) (lf 2886000675) (lf 2886000675)) (node (lf 13356277897) (lf 855765298966937620) (lf 13356277897) (lf 13356277897)) (lf 108203214782563847118798886)) (node (node (lf 2214731789) (lf 819740903148535836) (lf 2214731789) (lf 2214731789)) (node (lf 24741897609229) (lf 8486457139288823463994) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040845519) (lf 999907975236354118) (lf 16040845519) (lf 16040845519)) (lf 2023603)) (node (node (lf 118207768879251) (lf 1035947767908483083) (lf 118207768879251) (lf 118207768879251)) (node (lf 499733) (lf 1103463281961631756) (lf 499733) (lf 499733)) (lf 135804116066455) (lf 3326217)) (node (node (lf 18143888187405) (lf 9150548914451132366872) (lf 18143888187405) (lf 18143888187405)) (node (lf 17248542881) (lf 8191291192222633558024) (lf 17248542881) (lf 17248542881)) (lf 122610245099679) (lf 3506491)))) (node (node (node (node (lf 155659) (lf 3391821) (lf 155659) (lf 155659)) (node (lf 2214846487) (lf 9150359765465805717532) (lf 2214846487) (lf 2214846487)) (node (lf 15235375299) (lf 675616915825278988) (lf 15235375299) (lf 15235375299)) (lf 123710025113761)) (node (node (lf 1155085) (lf 3473785) (lf 1155085) (lf 1155085)) (node (lf 15369347237) (lf 9150548925446248644652) (lf 15369347237) (lf 15369347237)) (node (lf 14698537163) (lf 7674755344256643710998) (lf 14698537163) (lf 14698537163)) (lf 15906463915)) (node (node (lf 1543675923) (lf 1026915279751708683) (lf 1543675923) (lf 1543675923)) (node (lf 3154468903) (lf 9150548943038434689100) (lf 3154468903) (lf 3154468903)) (lf 5839151171) (lf 16712130743)) (node (node (lf 1677910025) (lf 8412417942723020161048) (lf 1677910025) (lf 1677910025)) (node (lf 1107986125593821334) (lf 1103503965637296166) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 12691900407449987481624) (lf 3293467))) (node (node (node (lf 1597603) (lf 3227993) (lf 1597603) (lf 1597603)) (node (lf 12819095703) (lf 8412634117704157593628) (lf 12819095703) (lf 12819095703)) (node (lf 14295867589) (lf 855760900920426508) (lf 14295867589) (lf 14295867589)) (lf 15369789603)) (node (node (lf 918820095555379332) (lf 3506559) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 15503646887) (lf 7896125297933001785398) (lf 15503646887) (lf 15503646887)) (node (lf 112713566560397) (lf 8191246169420499304480) (lf 112713566560397) (lf 112713566560397)) (lf 1957999)) (node (node (lf 1946329107) (lf 1116992771199516683) (lf 1946329107) (lf 1946329107)) (node (lf 1450033) (lf 8486511196778003169364) (lf 1450033) (lf 1450033)) (lf 1531272257522516036) (lf 2105581)) (node (node (lf 87971199107220) (lf 7896026202248525037592) (lf 87971199107220) (lf 87971199107220)) (node (lf 105015911276699) (lf 134704133898320) (lf 105015911276699) (lf 105015911276699)) (lf 999919527894007962) (lf 3326247))) (node (node (node (lf 11074117765) (lf 3514795) (lf 11074117765) (lf 11074117765)) (node (lf 88521223381137) (lf 8412724189696705167388) (lf 88521223381137) (lf 88521223381137)) (node (lf 12027736550504854511622) (lf 675621314945531924) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 1099008066820260036)) (node (node (lf 1302673) (lf 1008889888475185176) (lf 1302673) (lf 1302673)) (node (lf 102816082665643) (lf 9150566945342316298294) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989319) (lf 999892582073565226) (lf 6375989319) (lf 6375989319)) (lf 974931)) (node (node (lf 954848893111279762) (lf 1035944471588290644) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 3959840803) (lf 9150593986731289870426) (lf 3959840803) (lf 3959840803)) (lf 48934106488855) (lf 3195139)) (node (node (lf 120409073901723) (lf 8486421091800106762264) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228341791) (lf 8191029983444245594120) (lf 4228341791) (lf 4228341791)) (lf 6510338079) (lf 3391797))) (node (node (node (lf 9739988966106397196292) (lf 3375473) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11476967587) (lf 8486340038001930223660) (lf 11476967587) (lf 11476967587)) (node (lf 114362498449544) (lf 7674755343157132083220) (lf 114362498449544) (lf 114362498449544)) (lf 127008828350631)) (node (node (lf 5435957257) (lf 954848888546885643) (lf 5435957257) (lf 5435957257)) (node (lf 11068316684945203691532) (lf 8486466146488078221370) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 6510223437) (lf 114356189331536) (lf 6510223437) (lf 6510223437)) (lf 1108019663920054450)) (node (node (lf 100615985488019) (lf 1026943867054456843) (lf 100615985488019) (lf 100615985488019)) (node (lf 1499191) (lf 1103496267310956556) (lf 1499191) (lf 1499191)) (lf 1108003719927611542) (lf 3211535)) (node (node (lf 10478020865789331144716) (lf 9150566928849641881624) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 17181425824) (lf 5682263784414951669772) (lf 17181425824) (lf 17181425824)) (lf 1008928926708908190) (lf 3244351)))) (node (node (node (node (lf 548883) (lf 3178833) (lf 548883) (lf 548883)) (node (lf 4228112411) (lf 7896026204447548293148) (lf 4228112411) (lf 4228112411)) (node (lf 55531042021443) (lf 8191048000041778364428) (lf 55531042021443) (lf 55531042021443)) (lf 1013431976714698912)) (node (node (lf 80999653353768227677749252) (lf 3375485) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1368103) (lf 8486511174787770613804) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 82470352125974) (lf 44535388921925) (lf 44535388921925)) (lf 15235375275)) (node (node (lf 82814444134824463330082835) (lf 954863182198259719) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7449468967) (lf 9150593979034708475980) (lf 7449468967) (lf 7449468967)) (lf 14295916739) (lf 1117028512710705334)) (node (node (lf 2214797333) (lf 6862963498122637312024) (lf 2214797333) (lf 2214797333)) (node (lf 991287) (lf 1103496269726875696) (lf 991287) (lf 991287)) (lf 1558297154224275482) (lf 3473693))) (node (node (node (lf 1409359877) (lf 3391835) (lf 1409359877) (lf 1409359877)) (node (lf 1318945) (lf 8265096193911231774748) (lf 1318945) (lf 1318945)) (node (lf 14295801989) (lf 909804097522712588) (lf 14295801989) (lf 14295801989)) (lf 1859779)) (node (node (lf 139275) (lf 702645106632753163) (lf 139275) (lf 139275)) (node (lf 11879637129) (lf 8486421108292781178934) (lf 11879637129) (lf 11879637129)) (node (lf 8707800064226900869260) (lf 7010555471708161441828) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16040911055)) (node (node (lf 5704458261) (lf 1116994971229945914) (lf 5704458261) (lf 5704458261)) (node (lf 11879702701) (lf 9150621005030519259220) (lf 11879702701) (lf 11879702701)) (lf 121510330785989) (lf 1941725)) (node (node (lf 1269787) (lf 8486322012608304431128) (lf 1269787) (lf 1269787)) (node (lf 104466155454618) (lf 134706147213416) (lf 104466155454618) (lf 104466155454618)) (lf 14832853149) (lf 3375405))) (node (node (node (lf 13221798021) (lf 3424613) (lf 13221798021) (lf 13221798021)) (node (lf 10805780625) (lf 9150611967044938924060) (lf 10805780625) (lf 10805780625)) (node (lf 15503777987) (lf 720657310145576980) (lf 15503777987) (lf 15503777987)) (lf 1099008066820014244)) (node (node (lf 1433735) (lf 1026904284635267083) (lf 1433735) (lf 1433735)) (node (lf 12550774955) (lf 8486529194683838267446) (lf 12550774955) (lf 12550774955)) (node (lf 14027448519) (lf 1071953475720118320) (lf 14027448519) (lf 14027448519)) (lf 679987)) (node (node (lf 1237015) (lf 981902375571374166) (lf 1237015) (lf 1237015)) (node (lf 12282388627) (lf 8486529217773582450784) (lf 12282388627) (lf 12282388627)) (lf 103367511432038939215151126) (lf 3350935)) (node (node (lf 981886983952629915) (lf 8265096191712208519192) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325111) (lf 8191047997842755108872) (lf 12819325111) (lf 12819325111)) (lf 6376054863) (lf 3522869))) (node (node (node (lf 1188963496839159814) (lf 3482023) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 12013854883) (lf 8486421102795223040044) (lf 12013854883) (lf 12013854883)) (node (lf 13960249480) (lf 81370840498196) (lf 13960249480) (lf 13960249480)) (lf 135805189808295)) (node (node (lf 9731940489) (lf 1026906483658555403) (lf 9731940489) (lf 9731940489)) (node (lf 95119232770189) (lf 9150593969139103825978) (lf 95119232770189) (lf 95119232770189)) (lf 14027448525) (lf 2023543)) (node (node (lf 6715326495144419672198) (lf 1035953265466703883) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3691307031) (lf 1103475377126588436) (lf 3691307031) (lf 3691307031)) (lf 66526426882133) (lf 3326223)) (node (node (lf 121506840682651) (lf 8486529178191163850776) (lf 121506840682651) (lf 121506840682651)) (node (lf 4765294659) (lf 6272559594774731063308) (lf 4765294659) (lf 4765294659)) (lf 53332690018385) (lf 3547567)))) (node (node (node (node (lf 1204357) (lf 3424597) (lf 1204357) (lf 1204357)) (node (lf 6375858207) (lf 8486322014807327686684) (lf 6375858207) (lf 6375858207)) (node (lf 11953868503918561476612) (lf 738667311682322444) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 1153045214430625952)) (node (node (lf 95118293082253) (lf 3473789) (lf 95118293082253) (lf 95118293082253)) (node (lf 10847144912192639614982) (lf 9150620983040286703660) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12248998395249496195084) (lf 8191246166121964421146) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 129757540335786)) (node (node (lf 14161191059) (lf 1008906381149601846) (lf 14161191059) (lf 14161191059)) (node (lf 12819243183) (lf 8043744303011894837332) (lf 12819243183) (lf 12819243183)) (lf 14430134419) (lf 8121032793)) (node (node (lf 48930482233353) (lf 8043555118842196099096) (lf 48930482233353) (lf 48930482233353)) (node (lf 1531963) (lf 134703328591940) (lf 1531963) (lf 1531963)) (lf 121510733373595) (lf 3211553))) (node (node (node (lf 2483134469) (lf 3539291) (lf 2483134469) (lf 2483134469)) (node (lf 10625473221738958618640) (lf 8265105201110486532124) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 125907840311429) (lf 5682272796012252938260) (lf 125907840311429) (lf 125907840311429)) (lf 55531981545509)) (node (node (lf 253963) (lf 819738704125280280) (lf 253963) (lf 253963)) (node (lf 96768164659336) (lf 8412670160794827784246) (lf 96768164659336) (lf 96768164659336)) (node (lf 1695823) (lf 8191246172719034187814) (lf 1695823) (lf 1695823)) (lf 7449944113)) (node (node (lf 86321931657363) (lf 1117004866834595916) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879686289) (lf 8412724221582542372950) (lf 11879686289) (lf 11879686289)) (lf 1098999269653364884) (lf 210014640652350)) (node (node (lf 87421711769747) (lf 8264979098121896673304) (lf 87421711769747) (lf 87421711769747)) (node (lf 4094124077) (lf 5682263782215928414216) (lf 4094124077) (lf 4094124077)) (lf 14832804045) (lf 3506477))) (node (node (node (lf 188423) (lf 3359079) (lf 188423) (lf 188423)) (node (lf 8264866511433774596240) (lf 7896026213243641315372) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 127008023044291) (lf 738671708655091732) (lf 127008023044291) (lf 127008023044291)) (lf 57731273252903)) (node (node (lf 1695919) (lf 1116976279532273688) (lf 1695919) (lf 1695919)) (node (lf 837765199746654370) (lf 8486421110491804434490) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 14966972619) (lf 909834882774548548) (lf 14966972619) (lf 14966972619)) (lf 2007251)) (node (node (lf 84023517546404981246148614) (lf 1035945568885194763) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 499763) (lf 1103478674856214536) (lf 499763) (lf 499763)) (lf 118211661586583) (lf 3211529)) (node (node (lf 18143888236565) (lf 8043744270026546003992) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819292319) (lf 891787498916200456) (lf 12819292319) (lf 12819292319)) (lf 123710025195679) (lf 3277113))) (node (node (node (lf 10268844169) (lf 3391859) (lf 10268844169) (lf 10268844169)) (node (lf 8338730055520019054755) (lf 8265096202707324796972) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 113813212455107) (lf 8191048005539336503318) (lf 113813212455107) (lf 113813212455107)) (lf 1108012517094375590)) (node (node (lf 10805715081) (lf 1116978477548142603) (lf 10805715081) (lf 10805715081)) (node (lf 1062946280693907596) (lf 7896161338824648720460) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 14027432081) (lf 974951)) (node (node (lf 7896026205551422750854) (lf 1117019159478976523) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 100617327796375) (lf 1103503964563554326) (lf 100617327796375) (lf 100617327796375)) (lf 66526426882073) (lf 3162391)) (node (node (lf 121506840682637) (lf 6862963500321660567580) (lf 121506840682637) (lf 121506840682637)) (node (lf 13356277955) (lf 7305577262904345001996) (lf 13356277955) (lf 13356277955)) (lf 1585320401457315920) (lf 3211591))))) (node (node (node (node (node (lf 286725) (lf 3195211) (lf 286725) (lf 286725)) (node (lf 990879889489035404) (lf 8264916049926136627228) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14161600707) (lf 666609717644263436) (lf 14161600707) (lf 14161600707)) (lf 123710025212113)) (node (node (lf 221195) (lf 3408249) (lf 221195) (lf 221195)) (node (lf 15369281699) (lf 8265105209906579554348) (lf 15369281699) (lf 15369281699)) (node (lf 14698520779) (lf 8191210135125922136086) (lf 14698520779) (lf 14698520779)) (lf 8121032807)) (node (node (lf 14027202705) (lf 963864884028997643) (lf 14027202705) (lf 14027202705)) (node (lf 3288719399) (lf 8265105227498765598796) (lf 3288719399) (lf 3288719399)) (lf 5839167571) (lf 7986667575)) (node (node (lf 18143619768329) (lf 7822122132363240767512) (lf 18143619768329) (lf 18143619768329)) (node (lf 855784546461073558) (lf 1103496268921569316) (lf 855784546461073558) (lf 855784546461073558)) (lf 12691792317210438565912) (lf 3326231))) (node (node (node (lf 1597575) (lf 3408215) (lf 1597575) (lf 1597575)) (node (lf 10671579287) (lf 8412553052910864777244) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289283) (lf 7010555458514021908492) (lf 117111747289283) (lf 117111747289283)) (lf 15504023779)) (node (node (lf 112711552835717) (lf 3408255) (lf 112711552835717) (lf 112711552835717)) (node (lf 15503515811) (lf 8412553067204515938358) (lf 15503515811) (lf 15503515811)) (node (lf 114912724082829) (lf 7674728328156437577760) (lf 114912724082829) (lf 114912724082829)) (lf 15906676941)) (node (node (lf 14161240211) (lf 1035927976698888203) (lf 14161240211) (lf 14161240211)) (node (lf 12819226791) (lf 8265123246295321624660) (lf 12819226791) (lf 12819226791)) (lf 48933972369477) (lf 17181909236)) (node (node (lf 88520954929289) (lf 6863008534118911098904) (lf 88520954929289) (lf 88520954929289)) (node (lf 11584834534455803985946) (lf 1103503968053215306) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 999920078253867162) (lf 3227943))) (node (node (node (lf 11074084997) (lf 3440993) (lf 11074084997) (lf 11074084997)) (node (lf 10805829789) (lf 8412697168098940895260) (lf 10805829789) (lf 10805829789)) (node (lf 12027664488512300269574) (lf 7674521155976508391444) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1603336999258325028)) (node (node (lf 647215) (lf 963853892201398296) (lf 647215) (lf 647215)) (node (lf 32438747504683) (lf 8486466144289054965814) (lf 32438747504683) (lf 32438747504683)) (node (lf 5302214727) (lf 792726999885283370) (lf 5302214727) (lf 5302214727)) (lf 202317522141232)) (node (node (lf 117108257235077) (lf 1008922871206674443) (lf 117108257235077) (lf 117108257235077)) (node (lf 417827) (lf 9150621006130030886998) (lf 417827) (lf 417827)) (lf 48934106587207) (lf 2105569)) (node (node (lf 120409073885339) (lf 7896125281440327368728) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564735) (lf 5682272789415183171592) (lf 1564735) (lf 1564735)) (lf 6510338139) (lf 3260721))) (node (node (node (lf 1368199) (lf 3228009) (lf 1368199) (lf 1368199)) (node (lf 3422871587) (lf 7822257251347178405932) (lf 3422871587) (lf 3422871587)) (node (lf 14027382921) (lf 882786896731209748) (lf 14027382921) (lf 14027382921)) (lf 108203214755541699262988326)) (node (node (lf 3288473613) (lf 837755296490422279) (lf 3288473613) (lf 3288473613)) (node (lf 26941055082509) (lf 9150539925943575281722) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 108858631192646) (lf 1712209) (lf 1712209)) (lf 1859795)) (node (node (lf 100615985504407) (lf 1117012562409111559) (lf 100615985504407) (lf 100615985504407)) (node (lf 303125) (lf 1103466580496564236) (lf 303125) (lf 303125)) (lf 1108007568553951430) (lf 3195149)) (node (node (lf 10477894764999764770828) (lf 8265123213309972791320) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 17248428193) (lf 999873890375893000) (lf 17248428193) (lf 17248428193)) (lf 1008928926708973774) (lf 3522875)))) (node (node (node (node (lf 286731) (lf 3457357) (lf 286731) (lf 286731)) (node (lf 4228128799) (lf 6863008536317934354460) (lf 4228128799) (lf 4228128799)) (node (lf 8338874188302428700867) (lf 8191029985643268849676) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 123709890896033)) (node (node (lf 42333143965709) (lf 3506553) (lf 42333143965709) (lf 42333143965709)) (node (lf 15369281669) (lf 8265123224305089069100) (lf 15369281669) (lf 15369281669)) (node (lf 14698504387) (lf 8191264178321450680342) (lf 14698504387) (lf 14698504387)) (lf 16040878283)) (node (node (lf 1812111379) (lf 1035922479140667403) (lf 1812111379) (lf 1812111379)) (node (lf 4228243499) (lf 9150566957436944203852) (lf 4228243499) (lf 4228243499)) (lf 5839151123) (lf 16577781975)) (node (node (lf 48929945346057) (lf 8486204919017992585240) (lf 48929945346057) (lf 48929945346057)) (node (lf 1107989974220062870) (lf 134701315325990) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1794139) (lf 3326235))) (node (node (node (lf 873787397950718084) (lf 3277145) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 14966579351) (lf 8486421093999130017820) (lf 14966579351) (lf 14966579351)) (node (lf 15369609413) (lf 882782498684698636) (lf 15369609413) (lf 15369609413)) (lf 1892579)) (node (node (lf 918828891648401540) (lf 126452897726475) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8486322024707295297670) (lf 8043699250522946633782) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130305886822541) (lf 999887084515426336) (lf 130305886822541) (lf 130305886822541)) (lf 909415)) (node (node (lf 5704425491) (lf 954865384644313146) (lf 5704425491) (lf 5704425491)) (node (lf 3288719405) (lf 9150593983432754987092) (lf 3288719405) (lf 3288719405)) (lf 1531272257522515988) (lf 2105565)) (node (node (lf 84122707067016) (lf 8043600154838469885976) (lf 84122707067016) (lf 84122707067016)) (node (lf 105015911211163) (lf 1103512764549021776) (lf 105015911211163) (lf 105015911211163)) (lf 15101305051) (lf 3162411))) (node (node (node (lf 13221601413) (lf 3539297) (lf 13221601413) (lf 13221601413)) (node (lf 10805813401) (lf 8486511165991677591580) (lf 10805813401) (lf 10805813401)) (node (lf 98531217821735768159698950) (lf 8781325800401094754324) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1099008066820260004)) (node (node (lf 1433745) (lf 1008889885857349643) (lf 1433745) (lf 1433745)) (node (lf 11745468587) (lf 8412724203990356328502) (lf 11745468587) (lf 11745468587)) (node (lf 7449731143) (lf 936845485422542896) (lf 7449731143) (lf 7449731143)) (lf 974899)) (node (node (lf 954846693886673028) (lf 1035944469373550603) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3959840787) (lf 8486529214475047567450) (lf 3959840787) (lf 3959840787)) (lf 47834326425623) (lf 3252619)) (node (node (lf 120409073868947) (lf 9150503878454858579992) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228309039) (lf 675614717875765256) (lf 4228309039) (lf 4228309039)) (lf 6376087639) (lf 3424565))) (node (node (node (lf 9739988966106397196292) (lf 3408241) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12013838499) (lf 9150422824656682041388) (lf 12013838499) (lf 12013838499)) (node (lf 114362498449544) (lf 936830092259754004) (lf 114362498449544) (lf 114362498449544)) (lf 135805726941383)) (node (node (lf 3288604689) (lf 963856091224653852) (lf 3288604689) (lf 3288604689)) (node (lf 11068316686594672459788) (lf 9150548933142830039098) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 53331750395921) (lf 1071971067906162768) (lf 53331750395921) (lf 53331750395921)) (lf 2040053)) (node (node (lf 118208171532435) (lf 1035951066443415563) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228309043) (lf 1103503963892465676) (lf 4228309043) (lf 4228309043)) (lf 1108007568553853078) (lf 3244303)) (node (node (lf 10478020867438799912972) (lf 8412724187497681911832) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 140750240481440) (lf 5903624713299868942348) (lf 140750240481440) (lf 140750240481440)) (lf 1008928926440472734) (lf 3277119)))) (node (node (node (node (lf 548899) (lf 3211601) (lf 548899) (lf 548899)) (node (lf 6375596059) (lf 8043600157037493141532) (lf 6375596059) (lf 6375596059)) (node (lf 55531042086981) (lf 720652912099065868) (lf 55531042086981) (lf 55531042086981)) (lf 1153045214564941984)) (node (node (lf 81000834017446539126980612) (lf 3391869) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 56628540203047) (lf 9150593961442522431532) (lf 56628540203047) (lf 56628540203047)) (node (lf 42336231399437) (lf 1071939182068957206) (lf 42336231399437) (lf 42336231399437)) (lf 130857723248842)) (node (node (lf 10134659219) (lf 954863185621057590) (lf 10134659219) (lf 10134659219)) (node (lf 7449600047) (lf 8486529206778466173004) (lf 7449600047) (lf 7449600047)) (lf 14295916691) (lf 2039929)) (node (node (lf 1677893641) (lf 7527046284777389129752) (lf 1677893641) (lf 1677893641)) (node (lf 8120623129) (lf 134701986414640) (lf 8120623129) (lf 8120623129)) (lf 1558297154224209946) (lf 3490077))) (node (node (node (lf 2483101701) (lf 3440987) (lf 2483101701) (lf 2483101701)) (node (lf 53328528777241) (lf 8412670146501176623132) (lf 53328528777241) (lf 53328528777241)) (node (lf 15369543813) (lf 8191291194421656813580) (lf 15369543813) (lf 15369543813)) (lf 1859747)) (node (node (lf 253969) (lf 774702701744422919) (lf 253969) (lf 253969)) (node (lf 11879620745) (lf 9150503894947532996662) (lf 11879620745) (lf 11879620745)) (node (lf 8707854109071898132620) (lf 792723700276658212) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16040911023)) (node (node (lf 1946329093) (lf 1116994970222805003) (lf 1946329093) (lf 1946329093)) (node (lf 11879702701) (lf 8412697199984778100822) (lf 11879702701) (lf 11879702701)) (lf 117112149942421) (lf 140753864851676)) (node (node (lf 50031738724379) (lf 9150404799263056248856) (lf 50031738724379) (lf 50031738724379)) (node (lf 104466155389082) (lf 5460866824533992112136) (lf 104466155389082) (lf 104466155389082)) (lf 15101305045) (lf 3391789))) (node (node (node (lf 7231862348606289805445) (lf 3457381) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 123705863905425) (lf 9150620974244193681436) (lf 123705863905425) (lf 123705863905425)) (node (lf 14430101703) (lf 8191075026037589147668) (lf 14430101703) (lf 14430101703)) (lf 1892455)) (node (node (lf 1695879) (lf 1035911486239457304) (lf 1695879) (lf 1695879)) (node (lf 11745452195) (lf 9150611981338590085174) (lf 11745452195) (lf 11745452195)) (node (lf 14966989007) (lf 999903577189843006) (lf 14966989007) (lf 14966989007)) (lf 1666396739890462770)) (node (node (lf 47832447000599) (lf 1008923973335646294) (lf 47832447000599) (lf 47832447000599)) (node (lf 12550824099) (lf 9150612004428334268512) (lf 12550824099) (lf 12550824099)) (lf 103367511432038389123694614) (lf 3482023)) (node (node (lf 981886983818403986) (lf 8412670144302153367576) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12819325103) (lf 720650713075810312) (lf 12819325103) (lf 12819325103)) (lf 105784551419033653416149022) (lf 3178809))) (node (node (node (lf 10268778629) (lf 3506545) (lf 10268778629) (lf 10268778629)) (node (lf 15235080355) (lf 9150503889449974857772) (lf 15235080355) (lf 15235080355)) (node (lf 1663051) (lf 1071938082557329428) (lf 1663051) (lf 1663051)) (lf 1108016365720846534)) (node (node (lf 10805715085) (lf 1035913685262712860) (lf 10805715085) (lf 10805715085)) (node (lf 97318390243469) (lf 8486529196882861523002) (lf 97318390243469) (lf 97318390243469)) (lf 123709085573325) (lf 991351)) (node (node (lf 7895918115861830975622) (lf 1117018059967332359) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 34638307581975) (lf 1103478675661520916) (lf 34638307581975) (lf 34638307581975)) (lf 48934106603545) (lf 3424531)) (node (node (lf 86322065875085) (lf 9150611964845915668504) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033730115) (lf 6493920523659648335884) (lf 5033730115) (lf 5033730115)) (lf 53332690018337) (lf 3178821)))) (node (node (node (node (lf 1335429) (lf 3473749) (lf 1335429) (lf 1335429)) (node (lf 10805829787) (lf 9150404801462079504412) (lf 10805829787) (lf 10805829787)) (node (lf 11953940565910645915652) (lf 747674509863337996) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1859683)) (node (node (lf 112710479126669) (lf 3506557) (lf 112710479126669) (lf 112710479126669)) (node (lf 10847144912193109417990) (lf 7527109351664846848054) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1495239061920104460) (lf 7674755346455666966554) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 130857051963562)) (node (node (lf 10403111059) (lf 1026920777309929479) (lf 10403111059) (lf 10403111059)) (node (lf 16040468655) (lf 8265105231896812109908) (lf 16040468655) (lf 16040468655)) (lf 14698569923) (lf 1693419988264484952)) (node (node (lf 5972959257) (lf 8264916047727113371672) (lf 5972959257) (lf 5972959257)) (node (lf 34638576115739) (lf 1103496271203270726) (lf 34638576115739) (lf 34638576115739)) (lf 122610245066907) (lf 3244321))) (node (node (node (lf 4630683653) (lf 3277151) (lf 4630683653) (lf 4630683653)) (node (lf 87046200935750735069642768) (lf 8412679153700431380508) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125908377182341) (lf 5903633724897170210836) (lf 125908377182341) (lf 125908377182341)) (lf 57731139018789)) (node (node (lf 385035) (lf 819738698689216523) (lf 385035) (lf 385035)) (node (lf 11141415048) (lf 8486457137089800208438) (lf 11141415048) (lf 11141415048)) (node (lf 5436465227) (lf 999890383050309670) (lf 5436465227) (lf 5436465227)) (lf 7449747505)) (node (node (lf 117108257235091) (lf 1117004865827602443) (lf 117108257235091) (lf 117108257235091)) (node (lf 1450129) (lf 8486511197877514797142) (lf 1450129) (lf 1450129)) (lf 1098995421161226388) (lf 210014640521278)) (node (node (lf 102815008792731) (lf 8412553050711841521688) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094124061) (lf 5903624711100845686792) (lf 4094124061) (lf 4094124061)) (lf 14832803997) (lf 3522861))) (node (node (node (lf 319495) (lf 3408231) (lf 319495) (lf 319495)) (node (lf 1335331) (lf 8043600165833586163756) (lf 1335331) (lf 1335331)) (node (lf 127008023109831) (lf 738671709728833556) (lf 127008023109831) (lf 127008023109831)) (lf 61029808365639)) (node (node (lf 927837191354318982) (lf 1116976278524854283) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1417261) (lf 9150503897146556252218) (lf 1417261) (lf 1417261)) (node (lf 16040714443) (lf 8191291225207982391364) (lf 16040714443) (lf 16040714443)) (lf 2007219)) (node (node (lf 84023517546408279848181766) (lf 1117010364392734806) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 417829) (lf 1103496267042521096) (lf 417829) (lf 417829)) (lf 135804653068487) (lf 3227913)) (node (node (lf 18143888236557) (lf 8265105198911463276568) (lf 18143888236557) (lf 18143888236557)) (node (lf 860289795624386718) (lf 8191246156226359771144) (lf 860289795624386718) (lf 860289795624386718)) (lf 123710025162959) (lf 3309881))) (node (node (node (lf 10268844169) (lf 3424627) (lf 10268844169) (lf 10268844169)) (node (lf 1351717) (lf 8412670155297269645356) (lf 1351717) (lf 1351717)) (node (lf 120410416455883) (lf 693636812966674454) (lf 120410416455883) (lf 120410416455883)) (lf 1108016365720617126)) (node (node (lf 11879456905) (lf 819749693805658123) (lf 11879456905) (lf 11879456905)) (node (lf 1062944631225090188) (lf 8265096220299510841420) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 123709085556881) (lf 974935)) (node (node (lf 1253401) (lf 6346382606463792283672) (lf 1253401) (lf 1253401)) (node (lf 105015642742935) (lf 1103486372645683226) (lf 105015642742935) (lf 105015642742935)) (lf 66526963769429) (lf 3211543)) (node (node (lf 720662262378037388) (lf 7527046286976412385308) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13624713411) (lf 7453151215494289850380) (lf 13624713411) (lf 13624713411)) (lf 1585320401457315872) (lf 3227975))))))
set_option maxRecDepth 524288 in
private def p37474 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fec3ad4e719bda0902737c3f908f537266e480c89b370c346cd4e6d820e39a2735c7fd100f224c4034e698632037a733c37105411dae02d80c90ed622443ad8071000e3672732c10304b9372e02780ac8fff041c730476f8192372c0ad406f81921dac3b7889111061d6c3ff806f0012111a731c37f07bd3986033831b01bd37fe03a8dff0481396610a80871cb1397e02680b29cbb135c2f84e5b86ee36b272cc1111caf0ddc6fd4e5589fa037a729c033012d394607584c70e9d377625f805b1bb9393e02d84489c9b016c004806e8eeb1dd40644e4b8be60902724c04f0155391e02d818702b51d3e02d874e8ea7154426687530899389e0c38e269c8b1dac0644e4380b601d26cecd9d053539060c68dac90fb226443e86d69c73016c71c4e3f87420f4a71ec75f0f8938ee6ca80749c7300dc0364e37830e03a41838dac9c6b016c0374dd580b600e40374dad80b6375442087ab0532004c0038dac9bab016c3b187851ba937266e4829e8fdf21ac3f74db3819236cc1204e339b9a1e2a6dcc019019236e43a647b390821eca718c26d05f920163f988048edb1db40644e2f9bfe08f2716c11102b138ae28585c50b2938a645387e391321f8a713c05b01d2083411e81591bdb37343cf42f781f20bdc6f64e25849e0802711c23507d9388642087509c3f1ca44438899112d387622d85708eb31d644104e1b914e20d644c88349113222c44447738ee6032270cc82b109a22b240dc8991035385e15683888f4f220c3d38d9a9c2b1bfc2e4873e9c2708a41ef4e1182320762707c34b07920e926e1c0f71b85228e45288a31af1383626c80de9c170cb41604e0989ca17b23aac0f50ea9381e0668d929c0b0b240648db90f611ebe44887ae9c07099433082a09c03220c3d34dff8f3e1d7e441875e9bfb061c11e4dfb80ba03246e581608fc322943f04df981b60f7a3b3c8930ecd345636b87291a2a21ea6fbcdf30e7d37d66bc8df38e5234544514df199fe21426f7c6431b531b5c6d488509bdb01340554deb850a0aea6f4c8930f6137266e487a69bbf094c1f84dc580be377a3d1c04f015d1d5602180aa8ea7201406487550ee91d2e3d187ab0e961d4c3ad88031b89379e3b780c88e9f03243b5876f0e961d3c3ad87ff1b8b37140384de5819211243b78de391061ffa6f0c7ab1082200a6efc265053537761fc84489bb70fe42a8844e9bb306346df4dd78222371a3c0c05d01d60634064876b0ede1d2c3a7875b0f023756036800502b1374e04a83330ece224c3e14dd189a6037a6e7cdcb0191371e6e380c89b9b220c3c04dcb8f023726441876e9b8f1dc469a81588f931d4c3e44dc5801211226e1c1f91b251df6448877c9b83017401b80e9030e36fe0368d95819236543ad479d8f3a1e8a6dec21302b136ee44887a28f13224c3c447fb91221fea6dcc8930ed936d60778db49b4703246d187729b6f017c14c823d0f4622443cd4db5847a03246d9cd950f3536c61ef831d07e136be08b81748f071e0c43587a89b5b05640368dab8efa1e76448875a8ef31e7444987789b53229443d4da781de365a6d2cd5701bd368e14c8da18ea61eaa6cfc327071936763d580c90ea61dca6cdc2650531366608f81d89b2f0ccc06487c11b2b22443b54d93809602aa6c8c0cd019e0f7a439c6c50eaf1d5c4394d8f8dee1cf46c6cd010e3d362e379842d0b7a14ea391c6f30e45362613a82770dd9355e2e08d569b0f09546c2c33f07e11d663ac888e9b0708dc2ff4d8180fe09540d84d7f82d60e326bec09f097535ee0db81e89af31bdc39f47cd91321f326b5c7290c0235ac44b4d778e1a359a6bac271005d211e2ff8507108e35ce40e852e9ae31c0439f4d6f8bfa35b640d8d6b91322112695c6f30a2216fc0a2853c8f9f1ca469587ce9ad31c2c6b3c7451abd21fe43f86d6903b222c40e4d65820a0fc26b1c83b109a1f926b0c819106722944194d5f8dde1c826aec2530c39356e40c8825914a20926acc88b0f9d355e128809f04053556383857b02ae15523fbc6db1a351d2619182dc883b107400c87f711221d226a9c6a30b66121c2584d518e761b0c6a7c8a3114a21b26a6c5fd1a97222444588469a931bc432687350a75351e137826d077135162b085590251350639785b71a81350e39785b91a83097411183ea8adf10142b74d3f822e052a58bcb171a7b1a0c3448b1a962f2c643438b168e4f1d0c3934d3b819a03442f647e991221fa269cc0d101b6097269bc8011a6b21ac3c14d33844a17b2698c0d7005d34be3248d2d8e522154695c88b113509c613782710dd934a627280de98d716e425b4c4b98e6312c2a68c6a8e4b1d1439347098e121c92693c5c70c01349607e8221034e0972691c5b90975184637787268c1f0c7c35c456f89b612422b4c56f0dc615a2305c6110c1e1cda303c60b0c0e1cda304c22504ba1d1c30487368bd7118c2b444a587fe12922f3c5eb01b6179a690c4d70bd912962528d1f89a6124268ec6dd1a37170439b4d198b26345e39488331a2b229444a4d1384e60b72688c88710a722644294d0f85d2343639487bb10ea2272685c6dd0d5634262dc87369a0f17442cd84cb0e7534163398cf89a0713e428080de9a03221467fc8a5114533f609381d299f7145428b802e99f309cc19082ae99ef171467ac50b0b25) (ReplayFast.packedGroup 6 0xeec4994e2f89da1a2449d89750b661bc47174f63829215027b0c62d0c5600ba7afc4e70bf93d7627e84b69eb7071c4994f598a2616927abc59912c93d560a2853c9ea704e40f64f51810e022c2d785b712ca3cec4a74f4f8fc21e427a6c2d50d313d2e314864e9e9322041a287e10751387e70f871e9e8f0b541d94f45868a0ea27a1c08b010a3cfa7a0c33b07d53cfe276849e9e7b1d1c39b4f3b8a121662709c323075e384a79cc05f1006378c6d08de7001e0a6a79bc0f701bd3cd62d985aa9e670fe4798c4491e5f39cc0384f2d844a041473d4d3780ba154444c8d3702c13cae18483d29e5300e4793c0eb00e13c9631786969e471dcc3f883d29e4316ec1034f1f9ce638d278ec04301593c6e08f8e9a9e33178c28c85a49e2f089c08f81d09e2b1aac25c459f8b3e33f2789c0d10c5e3aea30dc37302b1185630d872f0c293c461078ea29e1f08641bb81589e1b06cc0ba4f0b8232087c0f881d09d931a847644f0983a2075409385a49b47021c02f8313042a368a74ec54b02c119be31b8e9c8cd319a433786ec9e0f0ddc75044098812101c3764f058f3a0a6a3f5c3770fd61e0c14c4f03806e01ca780c867106e164a76ac20b1da93bfe27084609dfb1f3c1b54efb80ca08b406f4ef99b763bba77bc22f02e93bd61f387369de71a8c34e4ef18c521932777c3711b353a160328e8480db038c019806c9cdf39bc3cf4eed8c42191a775c0331c693ba61058ea29dcf16f439b476987b2037a04ac76901293b9618e82311cf934a61188d289dc70f8c39b4ee1867602ba76fc6b90c5e1a7276ec5111b153b6e1fa84469db31d6c7214ed7822e05f274fc22d00ca3a7a76ac03303be3a8a769cded07453b4600b84489d9f139475d4ecd86da0a7a765c38306f61bb2694c32b1a513b26314869c9d8f18bc33e4ec586ea36f43c1829e9d87135c2f74ec186ea36f275fc345074537b63f08880847f17dc2a5823f1bda056a75ec55102c13aee19586b89d731cb41f84eb787fa118275ac5450cae1182759c27105253ac66d087631c853abe26a84609d5b1a9417d4eab822e05d2754c32b0fd93a9e35187369d4b34b43234e97885e1a9c3fb864c9d1b1df46de47698ed21e8411e4e7f847a1e7c3af8e429cdf1d7c71a4e598d4a0bf2729c1971c693946082825c9c9f36ac71a4403880610043764e479c6a36ac6de4e4587ca1cda71bc8971c07212c2fe403d81ce00f41738d9c9bff204444b4ddb830e36f21c7c2df1d2d0e1e1c386e5071d374e14f8de10891372638e839a80eb016c03a4db781de36da6e0c05b1bfd36760428dd29a87017c6ce4d4180be3722452c08b1ca11d2e030874a914308346e0489f811639ba44ec3131cb1226e0308e02913313246ed48958b82350a449c5bf1a8122461068e8c911701a473f4883841a391a43fc20d1c6d21d62608e4e90d70214729407180b601c2039c05b00e506e604381b88533017c14c4097810a025a164c089059106ee04381ba88970184225444980c2112204ac085012911e60458478888f0184223444f80c2113a226c06108990a7602f829c8543017c150429b80be0a6a14fc05f053d058602e816082b701740ad415d80ba05720afc05d02bd056602e815890d313b424d42cb81120b2a23dc08b08f51c86377872090cf222c43f411591160452430c88b10c120a6445882890ab222c42a486391322252406c89910191ede44c87b68f2722643c9484d9106219a416c88310591f6e44187da8ef7220c3bd47f5912239123f3c7f50fcd1f563fa87d48f7f1fd43df47998fea1e62425c84d109520ee426883a905721344154821909a2082408c84d10211e5e426879690bb21d4431480f90ea203a42bc87510ad1d4645287509083229442e47f38fe621a2418c7f310611f7e42087de907f21ac41f482f90d620ba3eec86b0fb91e8643587a08e9b224c3a647f991261fe2394c8a10e51225e44f8728912b225c3944881912a1ca243dc89d0e511dde44d87288daf220436b475190f61b5a08ac777022900663a880188e9b1d3400c4ea381d201b602d806c9d430e8410a830f07a5366e02f8d9a9b7b044402e8dbc8e471c2c39147278dde1c9a384c6ef0e111c9637787248c9f1bc43274d0580ce3412157c067055d14f6379853c82eb01940ba417b80ca05ea0bec06502f905e6032817882ef01940bb464d8de2193232ac6f10ca9194637886508ca71bc432945438de6150a29fc6f30a7d14ee379853a8a831bcc2a04cf980ce33e274fc32b1c1938be353873680db38bc0364daf844201940d18dae9bff17ec6ff4e9d8c6a00ba3ddc8750f753a6e0328221034e05d274cc6ab05f51c8638587209d2f0c2474ac0ef06651ec6043821507420c4c13283770f6138b635584b08fd7085402f83771c5901d607580748f630b2c3d888930fd5118603484609d2717b42f78e418a3216aa3f8c8410fe138fe0758e408f4f0c4c02f82150f4e38fa748c72f07d53a3e1ba8dac9c43172454248098fe620223d5c0191c421eaa746c10d03020562745c02b08813a2601481d89d0f04640174e858442037a741c02d08813a060b4856c9ccf116c2b6477180be399a064c77101911fae3f58e3e9cff041c26a80de9cfb041c73dc4d701bd39e607f80de8fdb138c06f47a78f4e1fb273bc05b1b7d39d60448dfa9ce7)) (q (ReplayFast.packedGroup 6 0x3eae02a802e9f5318c438886ec9f4f0cf435580a105f93e96182826305c20b227d1c4cf0cb211227d0c227023e05f26e7c20d1b9e057a7cfc3af0e913e761ea835107653406680873e9f37170405482069f330c741ef4f8b9f160fc240ccf6d0b9220647c8ccff0e75211e2e48965108e3e3e1e38e229f1309642db8f889f173b9430e48478ae6211a7c3c6210c853db628385730a5d3d46332884110a1259628389649bdf214c321497d8c4237ba4bac5ff12df212c45649658ae63854297894f903a22a249dc5b71e79243e2db853a91f314642d348af823207420a6c153003a053224ec49d12fa25d448788af0e86253c4b748af92ea20ec4088797115e23e4043808b010a07ac11a894f12de3d4430e84e709f6127c49d494f8f2e021c04288af11f207b4095883b01163db47b5894f1ef225927b6c8af11f2021c0428f529ecf1e4c4224e07886619324bac897121f3d9c457c90f12de16ec24e897d0e8622bc7c5490f921e2594043808b1ed620e44078f8f1c0e25d4314864d082210bc434893a9c0f243c4b2808b010e3dac41c880f1f1e381c4a780851f0e17047b6893a9f0f12744be86ef1f21381e0458087121e25947b58833093a25f437785bf11023e1c70387369f2f14ec373864c921f12744be86ef0b6a243c7c84c998a26362a487cc990d4a243a7cac5130a75243e48783c11a1a243c04280891f270a041764f918e8a1cda7c7cf430d4624ea7c6c0fb0a053e2e1298f898c3a185c1f88ee507d93e1e24e874512f93e1643d87570d913e0e07d80ae9f031b843274f7f9042225a7bec3c110f53dee2e385fe9ef316c4289853c9eef16e427d8f7584b21d1c30e4f738b7a10b42a04f6f9036214c32086d10a593db620b84a09ecb141c40d852c9eaf144c2a04ccb8d5a1cea652c629051a193a606c7130ae12576389838a924f1a84778449d994a127246cc433109f144429f449d92de127404380850732303446c88f9010606cc0d78235072a0f0c49381eb02d61e644ae884f0b9215e42ff4c0d873223641278c0c994b32946654cdd8e8e184a652c2591819305e2e1873a981b12745bfc08303652d9e288853c926713ec6a947958e2605ac1c5449d92663d9c66e879512ca12744b7812b010e022c2dd874704a61cdc37986f1129e25d479d8509106e207430e853109f6105c49d49338f2a2594095808701160214440889710661e5c79d81ed181a253a3caccdd194a12744b785af02561e5479e83bb126616bc4578087010a0f0c1e088f9121e305c0e38b7f0b4e2d9c1ec83d70bb6027406f4e2f85aa0ee23cac8970f2e16bc0438085110207b43f088f90f2a24cc60b81c71bea170c2d34cdd8256021c04580851c0e21ec44b880f0f2e07b447c86a30d4224ec4ba84a1082e33744a74e078d4a0f044874ca5893a25bc2d7812b0dee141436e85130a32253c4ae85750a5e2084447871f0e8e1cdc3448c998d4225d2619c6290d2d305e1e385af038e0ed436f8f3c8f2b021c04483a7078e168e3a3825307d9127624e894f0afe04ac60b8845103614cc208880d0b461e547b7896501160214431849f127616cc24386a31e6a12e40fb8f66985f16cc24385a4982f12744a7857f0b4617f42e4895d0b8604ac3ca839911b20e5461689268f2b3dbc4b285050a3214bc4ae881b0b921e5224ec5a3093a144c2888f5712ca257441a85c70af21e5642285fc893b168c09580870116021460b8cdd11f208dc46c83c303da1e543c88799101e20cc4278c2f0bee165c24e4c2f8bfa0e542e185c9124e2574616c71302d615aa60bc5a30256021c0428c17011602143ca8799101e213c693849d92ca16c46c5853b1276104424e45a38256021c0428e2f129e168c2bc85850bf6257446c8d2b11f2079c1e18f68983f10cc6a445a39c5e253c37b85a30e3e221c3c98c991819305e0f38c0d99ba23e22d1ce2f129e1bcc4578085011230cc61789651c0e170c2e485f912ba168c2d885130b4e169402983ff023200bc6528c23182e09e413d82731e161bb460f83af0e2630b44938daf06ee3032652c11900a607dc25680ad019a03dc0e882db1949168e4578087011602140448f6d0b45381e717894f19ba23e464c879119fe3d9266ec14519970e6446c4c998256021c04283c303d930be043808b0b8e165c41d88ad1ec9168e6658cdd185e326429d804b023207dc2d18cfb19fa075c1688e069edb021c04285b10b7a16fc6178c99009602b408c80cd03a530ce717894f09ce022c042841108ea11ac0228f6d0a76362c2d885bf0ade30cc07a80ac9edb17cc0458513080e14444b285e708c2171c26d8ce89ed7171c2cb4f57810e022c28285131ead38be273812b0afe3dbc4b28e2f1ed62112717c12b0afe3dbc4b28f6d1c5d3dc604184749edf021c0458f3b0a1235cc41b4f6d8afe139c09586f71eda1c7c7b588869edb17e42bf8f6d114e3d927b6c4e71ed7206c299841109da354c49d4f658dee3d6e35d873a9c5f15fc0958087010a02242ff85c30b8e17244b2895d0a323d9471788870f261f8c40d81ed0a5e23e436a85b507523d6c2d34e2f8afe04ac37b8087010a1c7c7b481ed11f216d42d381f71c5e1a244ba4e2f9c5e139c39684ed127610bc25d4f698f321ca27b2cf651ecf0f0c47c4f658b8e25942e4895d0a32170c2da85a7038e) (q (ReplayFast.packedGroup 6 0xf0414082ed0f7a1e5c408849f09ce186411a825303d623b23dac9030e6a022c04280890d4a1a84485896d07820a0417687b50f7a20cc40884a10822105c4a3853b010e022c28285130b32258a49cc25320a5240e350890285d73434175490392061a8c49c4903a2621a944815131810a0224140912f878244b668682ec92071a8c481512b86a20e22894c135200101be037800300223c7a798cf310539449e374867ca24b18a4350864ea24709fc6874fbd9f7a1a62890c3751249447e0c3867ea23b03ac3a54e5386ea063408680351ca6056406180b7053e1e7471a4e53806a1e1469a8da10ec20a7c05c8e52a2371bac1c6511987ea112a88bc17b1dae06ca88ac0fb01611d2e798874aa2271394888c2310bd9419e1329066a21f01440a84af78d121a1c57b510d8b6e14f2885c1991775442659a84171635441e324902d0d89441606380c505321e0c0af510384c20c4c14c4f1d81ea3c72880c5130b4d43fe11588aea1fb1bb420190fb8c6600ba6c6c6f71b1a1cea87cc57f1c3d43de1dc83dea1eb07c467e50f3833603a471a50f189ba16842f650ef8d4618d42428696a1db09ac15750eb85aa0bea7a8c6211f0e1abc7a84e339c6606ea874cbc3031a3122873c5770af615f459749579e7a09724a2c957128a15e44a049578afe15d44ab50e5919a15fc871c72511b941f6330907ca1c3170410350df8b7a150286ec6dd0db215c286dc1f301594366284852ca1af3ecc30250d58b1e17a2869c5a103a502560f280e50129434610d90cf8aa2056a866c5b3096d432e17a80aa83c700ec0f1813aa19319343738540a18f01a4033870f0cf943161bb887ea187098414c50c18d5e198a435c49310d542fe1328d429b8b0c346e250bd831608341204269838e420a133c26904ce1d4285dc6270c9d42e637386e10ad942de31086408cff0c4c72d467b8cfe1b8433d50b5806636fa859c77d02b142c637b873aa15f121c34b50ad8d5602a425d4fd984263f62855c2810c913cc600b80071e6142a609590a7846a06a23fcc7f90eb9425e0328063212d4296034806500c62f7c0c68c8aa14704d429950a18a0e14b284dc0d701a601a403285ef213617b284fc06900ca14442b6509d80d201940318be7179a15345ef509b8a3215b25e4c1911791425e61f9097032a42660c48bbaa12f019461f8063177f2f240c28bbe987f066c0cb818d187d4256150878302c1424e034806700ca322c1ba8cbc9c07380c456508b8b6a071c10048eba1163552459c8eb116542462da8736a11f01a4033908d8c4e19f2845c825108539363b088011c9a111a844c6930d2a19da795c20f1e55421e1838d429d1f0634747474b8e960a6a842c6e70dd609f2841c351076942062da8206a0ff098483ec315053541ee0a7814b20f316fc29d50778042009c0168cfb0a7d41d635a862f0ced398e1938e62a0e712b4838c3ff092141be2c881baa0db084c0888160a0d703dc0f980aa881b1034376506981960ffc029802ea0cf0c3415050658b6611fc78c443f887e014432950638c263eec6814e11840638447905061858a11dc34f505fa0be263409a8a36a0bf04c409c89d6916722cc09c88c291d704c409a88eaa0bb019406f505b9326024c4c050598df21c7a82bc51120ab1c4c3764eaf88e23abc23a50538b761862828c2231f61413e32186d10a5d413637b871ea0971b442948646a0830f1482050498e6a411e1018201009602ba822c4870971410e313864ca083024c81fc87b101e128a81ec7130acd40ee397872d090212da81cc5c70b2540de6ff8868a06b1aac05482fca067109421b802e9d1700747455031809e02ca817c3eb065a1b12816c85510e13c167828070a057020c1615029904a1552813c25907d932ee3108d14990f321c1ba8cba9b730fe46dc502589da38da00cc7df0031408e7d985fea04309640d6501f84b20fc280eccff0e79406e20b8640a033208429650178b8212da80ac5c31be9404e356869ea023020c22d8470a01f020c0d8500d877e06dc39487e71c1d402e42b87d09ccf1c3c7334b7382722dca804c5b716cd32d6394879903d9309e17282e1184d306660c82e31969401e2c090058a1214ba801cc3d17d6077c61f50018a0e15dc2974d5b8e0e055c2bb81330aaa356c2974fff8a2616aa7fec87b0eae1b0a7fdc33b1d2121ce439887a9ff321ec42b86409e67131c7994ff79dbe1a6a7facdf30e793fc63978ff09fe709645bf4ff19b5e0fb27f7c5c70b291d663ac852e9fdb0cec1f84feb865a1b1a6b9cd730eed3fa67bf852c9fcf37546d5815884f309e413d86ec9fcb33dc2bc85c5106a21142ff4fe38bde03342814fe1898e0fe42278e6b9cd611ea7efc1070a053f7626583f90cc2113a7edc66108993f66088876e9faf0c4c10e8de69957012c1794ca9995217d42fd8caa995333842fc8ca885e703e417980ae9fab08a41d781d09fa71bf439e4fd182063f3e11180de9f9b040c7e5c22501bd0bc618c82f11f9309b416e4fc7914622127e2c453005d3eee0328fba9f8733e415e4fc18eae223278fcf1f088d063e601818f17d53efe70d85949f7b1a7c35184909f7701a42b44fb9820a03dc6004f2f89823cbc2264fb780a2053a7dac673055d3ece42588969f630c8c06f4faf8d461a627d6c10d02222fb23b7c05d0edd) (ReplayFast.packedGroup 6 0x1bf435785c91f2148862e3914ea43f20a441b521d8616365a90dc5c71bed486611b81e8a42f225c3cb881103d217ec24d4b378b8e2cda90acd5924271b4c1b5521187822832907c7110c661bb2906c5cf0b8e2d02905c5bd014a10ec25d5209873226ca504c3c307822822688cd110e3d481e2e78b3ca40b1ba41d9520388221502900c62d050e193a8ffc70f0dd947f6153863304f947ee38890fca3f316c428991f780aa47d60288540a2af455c6bc501987b20eca6a6cd4d2099216680c8858a3e714248f8c507167535f62e08d7ca3df0f0444b51ed849e081a8f5c61f0c9947a6095836aa3cf08d430a51e58a123fa28f1c4171edd47861ea91b9855a46e28efc77710aa0d848258d14a3bb020c23951db812607ba8ecc57f159d475e36c86db0ced47562a88c04a3a7172439d51d18b9237da8e7c351239b1c441c65129a252225a8afd15f06d544a641091288e1b1c346af51cb8e1e472622d8566a38f096430b49018b6a2402206c40b081947162ba857f1679470e04984a0a3830d0c1b551bf89be037a8dec35123770f541da51b98e2244aa896c093225946de0498897102212828dac04d015946ce805836aa363216442d87d5104246ae8d5836aa35f134c30951ad851a0bea8d5c6d50a6146a607d80aca34f0b0c78e8300a34b06d447c51a3a06619328d0c3c707d5467e7bf8532a33b2d5c2b98b44a337105c85051998e1e19da8cbc3511f5146561d586eca3271724811519187fe11b28c7c5751479463637b86fd16b5462e1d9822903a534b66968642a313029c17e5187a08a074a8c2c6ff0b9e37da484c02f029624226a5c5ff1a961c7a743c53b0a7a0ffc7434b378b922cda7b1c5bd08763d8a8c1c1190295414e3a3825309f6414a8c0c02b0042053a8bfc9ed22fb0e4c566517b8a3600ba8bcc5330a5a0d9c825517782d615a2122c24501bd45d60df8202a2e71c3c2b3517189f633728b7c82110b145b668b8f3aa2d7147401750598d0e41628b4c6e70dc2159a8b3c42f2085459635786871b1d458e1c59161844e047c0e9515f8daa14ba8aec27f0822194a6b0ccf71ac23db28adc6890d89456607983091b2d455e1e381b5076945567b481eea2a718843418ff8a2a30cec1468300a29f1bf4357873aa29b0c4c7474b1d8b8e172458e514b906a40e28a4c5092071451e0178359228b147437651438b9e2cfa8a0c51d02e230325d8cbb1194d445e88b81b09e8b0eec7a2513f92c62bca89ec33d060144ee410888f209944e60aa85549da70d14769513780aa12ea89ac4fd021110f621e82910ca544ce3578fd2a263087c06f50f5885e194a878c3bb07862892875c395159d373e02e8dcea1a719746c64c538af2314a860c863110e4132856c8870e3d41be11a83e8a0af0cec1805045843e0fb27a4c39513553c361c387149c5315e44e84cdf886212ea48bc951072a245a654c3c91c1e38a439e4a2387760f0c5114b83970617d42fd8b84994f315463785f918e531c61dd8f4898af0f0c09c8cb498a71abc2e48d8c97632ec42fa85fb195214ac62b4bb198a6337c2fb8ca697072e0c2fc8bb098a714ac63885f718a538462dd8e109b8308bc786423f842208fa6cec0ed1b81039e0738d9c9e23066c7884f518d063d42726c6fd2181309e0768e4c9833309c60c4fd780be3f5a40cc6ff10313f8e26b8fe29e5f03b47974d37843634da3f5c3130fd538fe1838e3e9af70efc6bd41e38d4a43aa087c10f03c53f6e10b906e9fa316cc8224fb58de6415a74ec21b1d393e4e2678fda9efb0c747e84d5b8a0e356a30dc2190c35398e265847a9abb131c44f489b8622226a44cc061113124162da89049a2708ac8784c338456434a609c5c1215925b61168e6292c71a0c7c3494786523ed2448c05d112121261dd88488e871a8461947218e861c822cfc22b0b3d24361908d1292170134149490987fe1502483c6610e9524160e385a89203071c45ac5a70dd60ee2424c08701123d12409c4e50f6b0c9406f461989da17f20f3c1e7116a1a942e18735010e022c1dd83c10c322404409880b101e33fc41988490b2e24240e387b5120a144c2d5868d1f3a0edc47f8903878e35c23dac90309261cb448587b509da17f42b9857f120e1c84488490b8e6a1cb4129861d040603ec824481392161a94481808b010a12844098417120922d66ff89030e6a1cb404580851e86127c3da84e71aba1cb439a890303ce1a84042808b09423d0c3da849f09ce204c45a86a50926053430e825b0162243482f841711da04c446248b584b21872409c08b010a240c24f84e7094210447a187b50d4a1cd43968087011218742a1890f044a370c28990f518261a3460841e79206079c3da8f431016203c4198813116a1a944a38735038e169c2d486eb0d1a0ee24a3cf7d010e022c7b58908916b1a9445a48f5877621ea45ac87b07760f04480481390f618661e183c10d4a238a0f3c9030e6a1cb43098617046a0414125825304b222d430c808b010a240c273849f10261efc3cc84930e6a021c04486a50d4202c44a3812b03ce23d4471894987823e4a4a3c0870116021429e85431ef233f42528c12916b124c292814d0d4a02c44868135027222d2486c08b010a02245fa868d17fd242e35286a11219186648187350e5a021c045808501121a9435089051292)))) (q (q (ReplayFast.packedGroup 6 0x4de6152827ca60b1bdc98253778ce21bb2790c2531e414dd62848530a6e74c842d58f190456037a9b8c7110cf94dbe12883f0a6db05a40d8536b8a26145c0ec53698c5a0a243275367843e07627dbc207040604647db536580a6053a94bc35503b12c769068b1d1699495601781c324ad45160b281289d131c4c94b4cc58b9238da65bc58515fd23e62ec88f88ef3495454b413b8ef204ea1d3c2c5036a0e9a658c70f228930a674482dc984708c41da4c1b9836331461482e5196d306e60d82e105ce308a60dcc1b05c632c29b1c5c311f13a5e0e28e96a0ab146482a536186320c7c34c535f86320b729aec6ad078e363a874c22702ed065e8748197030a2f2a9adc227023e05d29acc22903b14d5e1ff802ea6ab0f041dd8a6a937315fc4dc4ebf87763afa205c40b09214d4e032822d024645ec0be5351871a0e24116817693cf1cfc6b889e6a5fb033497e53058dfe4c12934d2690b554d3e1de8e0ea5f7147409451f1a5f647c4594534d8382169a9a5c71126721bb29a4caf50b922bba9a3c38d268b048c3765343a6720e229a0c7132289340637b904d078e340299cc35326714cfe11781b0a67b05940d4533b8a324c8266cccd90e7233c299cc355005d2c762e48b3a93bf2c744ef5337838a16aa99ace1516754cce0198f32a6631c4c28e83550dd94cbe2df8cfb005e050429e4fd38e823f4c5a985c716b14cb60549016a65705ac1c353298dd60e22593c57f1541279e37e8ad893bf2c7c2e78b2693bb27744f385cf13bd01be030806ea64f16d4992c1c10b554c8e08d811d0dd94bfe37b92fe849b0d541c44245849a091278ac5c11e294c862da85a4a63f04842b6531d813a080a74bc5210b4d22d631486a505aa1a6434e84df26263a5c372931d038e16d445a83b71a52423c767531da63a0b5431486a50d3a1a6426f93131d2e1b9421e9035090a494c847860ea63b0b5431486a50d3a1a6426f93130922009c3b483b7037e037c19b82fd03e60fa23b4c3d70ed14c6e0df83b6a633183c75d83e8a62f1a9498ac5bb1e793a5e1dc83b3037e071c1eb80df004e124474b83e320694c4e04e833d05f948a61e09228a6231384239530fa61e15d42c1899aa61f29e42be8998a61b114c239530b95062a342bb89a49def15b477b8566a6133e841005307838e16aa982c6fd168d4c0e1408a9ca6031c4433c52e982564ba294ad2951101216e42d82eea5ff1bfc3808ac89f7f1bfc2e7850b1f7e1cea97ec0d10be136a66d48962a5f714242858b2489ff13fc27b80dea5f30e644f752f78b7e14f297ac9ef0afa2cf2979c1c723794bbe2bc92eea4130e5490452f1872a2b2a977c58513c14bb62bc8b20a5d704ac29e52e9811a081a973c39313ed478e8f1904ca5cb1c3c37690fb8c6243ea971c633054e19f2970c4270a81386670c8554a5bf1b542ca52d982564b6296ec50922af221c442883519fe455c2ca52db8af215fc53c5029a052221296cc4110a854b5e38882ad0c62115433e44a1811a128296ac3430e02219a969c12b16fd117e22f86809aff1c4c6bf52d18a3618c48ff4e1b8b8e3fbc70d8d70a59f171c4f652cd810611c28f1d1e3110d4b2e1408a8ca593160c2ba89dea58f49dc251521f8a16487c2ca501da03a21b2962c3c723094b0e064883f0bad4b0622d867aa57f0f043bb52bd8dfe142c2e78fbf0e7d4aee05290e0a57321544b147238e8a1c8a95bc3430e0e219a95ac5c31bed4ace0da820092eb25d439f52b180524a828cdc57323354abe3668594a55b13b486b4e218b8e38824eec5c70b922772955c3c1050242ac176885b8f7e216a954c451081d4a9e216923ea43f487c2aa45e989ba17a272ac4f51ca91fb603487ec9fff16fc0e38ffe9aab142c2e28d551c554a962048460a54715ac2b684e10bd94a8610082030096053a94fc0d10bdd4a767ef8472a1eb1a9c87a48eb91d617f294dc0db0a054a6628d8453081d4a5e28d86ec9a2f345c93a52959066165286ccd6f21b14a4e2e4914e90ef212c43b5291a4e64a3e0278204a51b10dc328528b878e44ca944c863114e1d02943c39515713f0691a8fc120b14a1627392838b8617f2803c135200d49e63879278a503116c239527f8c4e194293ec45b233149ee388927988b619f293bc80f103d457630f915ca4eb14242ca52738402081407b80aea4e31b347f44fef8a123fba937c28f0ca949b6380873c8bd736bc2f5526b89ae11fc258526989ba17ba933d253076549961ca88bca4c7019403181aea4c304146be491d872a247292fc06300ce0b0292ec2230401496e7d081a8a4b302bc1035257a4a60ed292ac9a50af62a32929c35706b200ba928c28f0ca1493e1d986910dd949361c988dca4970e5491550798a2241e2924c5110a75375e02e8dd6a48f0f4c11e87e90f3549162e486ff248737cc39d52418b9215e470190b0a47f16fc0a28542a47b1bdc35786871aa147b60a291eca4771abc6a84e178e22385a895c3d5225548e639683eca46f173c85852358d5e1a1c36151678d4e459a919c399135d48c635384390c9948be2e485791b1948b6159867aa4570e644d8449f89da024c24f50fd805e0d5c87e5229850234ba6c1c5c91b05489e310896310a2215c67f8841111a453c726854920b148961ea83eca44708dc8114d55906e20a46aa4f919102) (ReplayFast.packedGroup 6 0x1bfc466857900ce32fc0328c9300d233942a78f0d1f76427406a80d30046006c01282670296074c0bf8ca3042604446de877f0f0a1e246d081b920ce0e746668e3f05ba0cec66842678dfe23342bc8067197e0194649806919ca153c786909d028a099c0c3820d1c4e001475142678dfe23342bc8067197e0194649806919ca153c786909d195e07c40fc8ca31876038c1338399119113a618983d284cf15e437f8fe50bfe131c4218cff04ce368c39f406d81ae034c2f788b10a5a427439285130b62169423b85a71f122334032806d116623ec2748f5503e2324c46e88e5830e32ba459c725036a1044466812b0046006c0ed83c3029622cc6c59217127922ce392806700ca32fc6498375122624aa036d09d0dfe144c2d885a7036a04ac034806700ca018c011801b0af2339465f8c930a9e3c3403681db0786052c0d8823503d23d9c2ff406d80ce32fc0348ce51f76144c2d885a701a60194011806d1eaa074447b91cf11c901b60328c930046006c0a581f103ee32bc61d8187041a01b2296c7250a26257c45988ef1eaa14b2459c5130b62169c011801b03b6245c0a548b18a26035c06985ef0b62169c46680590046006c2e488b103b6052c6b3891712bd22c628985c911de3d5464183991ace22c2451c1b1029513a646689510af63d5446e405980b2228c27489208a5b0e6446344e98732019c032924d0e22235c1c383c722c9060e23b869680b3228c0c184e91e162334490805911661c5c02c88cd0e224e9c1e3892f0a5a24942848954925f45944a649258a0e14b202cc17f01ae034c2f786e3019601a4033806500c6016401380230036362c65f8c9317ce33947aa8491015a074c6748c3b1946022c1fc84c70066038c1098e350eb61fec3be87f508920a5c6de48a39e16233449084e90dea1b8c03380650af216144a288c71eaa23bc1e1839512320e1c1e38df68307233449084e91146060c2bc8585128a231c48bc9132149060e0c186e31249244e069806500c6008c9d383d524c9060e45181b501ae13a406985ef1e16233449086f500ca018c01188b30e22060c9d383c707aa1cfc0e888a7049e1f8c0d490d3025624c44b2892e830701a4033806500c6008c00d814f197e324c5f38ce518e6060c7dd88d691671c5c48b90a50e2e0e541cc88bd2126253c69948a389d2248478580d701a617bc37185a70b6216d44a288b30046006c0a885b3119a01940318913078e06a411a85ff1146210a489c8cd0e2e4e9c38a93a90d5a0e5448c891324814ea603480670cf54e9e0338065070d22ce011801b02a222cc63953698502258a932c1d1049e05140d54f558b7e3d52926c395073222f2869c34507760e92785c4e91e1617244664f0b997a170c49086e3119a019c03280630046006c1ca891907320e1c64183d5035e06c41278f0b02a216c42d350a5872a2462489c4ed1225424e03280631eda04ac09c81a9049e23927ddc66121a53c362c48d7906ea3862296c06900c634cc45388ad1036212c29693690bf934ce37a806900ce019439f873b078e1ab433d8f0c997b23342e485c712a9320e2e488c6924b035c065806900c6362c2818472924313a446680d701a6019c03285ef12421c94492892b070e0f1c1ea893507761bd46fb492581a6019c032806306da0e4c2c488dd190e4e9c88b49218e4a22c62e4895e8e17172485285c900d2019c0329093191632f4495838707360f1c1ea87d71c2a24d43be8dbb114e36f46cd87e31e891626033806509df0dcc1b88c8289d31bd4466806500c61c2c389924d124224ac1c988dd1a5606c447d823507863eec2e188b10a4a151402c8edd127a408c6b58df70b1213bc27483d1079e20b46f34921a49a1c3c38980d700ca018c1ca8399124a22f469581b11f76239469983c31f12104421989210c421a147fc52638046006c9d6524da49a498c389806500c64ea40d89264a7531c4c03280630046006c9d49264a4c70e64926c7130e1624ac9d8926324994ec603280630046006c0a8814f275f093c0d852dd8b8e4b729d6c1b127534ea40d753ab80d201942b6497180ce019448ec6e90dc20e32466c72512e224741cc88cca753093c0a8491d80ca018c0d8872512e22474033806500c60e1c9d3c3e105811d663ac871ea74b02b418053a3865a0faa9d0cf4d05aa48127a6c6a51e994e7e2198f88a6d31044273846ea20710cc82149518a8a25144a8857312e11eae13087ab22053d4637e8f509c7f0dd471f4f1581523c52983c5b5260d24e63a38938887b1aac21e4fd18d463f4247cc5af11f13a5e2da8e969f2b1aa49b44f898b623e526e3c05d1b8d36de3a38f88896b0c1c6db44b3896a1cd42594f1f86e2440a613c187184e34d44418015000a3c7a7ecc0871fb14e762fe896f0e7d4e6e19e833701bd4e662db861c826704cc6b95397820e0fc29cac64d240240ca9c9c1051c194e461df8862a71f0c7c7e65251810647ae0b581ae86c31ddc40e852f1fd20d8420891eb1a29423e1aa83530e22423c31392d72066494499c4fc79f8e41329c6c5c71ae14e2e04e913ca7134ce49a0538782c60e329c2c16b185a1bac4ae53838dc61b940945145a4a600bc09e81c30a3a45129c0c0f5015d4dfe315842b0c994df69ab85aaa6e716d49b9533381c64cca92dd25b03fd4dee37486e10715)) (q (ReplayFast.packedGroup 6 0x6247c6ce7102b13e062db8747046a11a430e4d21845e34827b3c11f21d134fe0228d3e9eb701140a74f4b96aa2cc42bf8b5a9e47136c20284609e1b3ce42248ec58022005c6a14ebd89a213142fe48438d42210a333c6870ccd39ee39682fa9c0f1a143334da3890e3cd2661c6b10b961cea0bcc11702f1293e2ed91af0b4929160b581b08bff17142ff4a2580aa3a0c14948f380aa0a4a466c2ab01bd21f604192808c6318c422e867c90f3141c2ba913b0a5d21b634486459c3e1b2c6964397872e267c2bf89988bab2a0c54b858113490e5e2c2858314f90cbe987930a85ef1abc7c38c8310a60f1c437902e85d30cbc2ea86a105d2293c2ea8a4d148a1a941408a0685d31754350870914a20ba44798ebc85d31754174870914a21bdc39682f710da33fc39e83c707da1c245288397055a3af21cbc2bf010634941cb42f78baa0ba43848a51149a456c1968da305750ba673d870914a20ba4703870914a20e5450c82ad0732262c13f8645065a0adc19f82f711e621e466146458e122944512834521e21cb446683eb07e234cc1e383db04aa037c43e86890e220ab437b88f30cf21cf430f86449cf7293c13f872514a22914703c6a1149929163968c83148a0f1c9d14cc3948a293c34486f71986456c437886d10a633fc321873d0c3e0dc433c8711143129163578963205a456a455cf5106e2320a43cc6ad22b61a24437886d220e214c67f841112c621e48588a4f08ea11c4281845b1fa228f42e78a4490f3258c43c487d990621e635a8a4e8f730ab41c3439793160e1c1cb8a188bab1ee42ea88788c8b229c42987cd10fa19141b585050a521044095853f146921e687888cd0e4a29441ca83991432262c47988ab149a0a34143828f19ca0f1c703829505520ac4156890d1a663a441f48a4f04aa037c43c8a3d0f2a1ba41aa939490f31a1c37b887920b2363444685cf10ba2914332861f091a1a72703ca510732262c1ca8a19119a0e1c0b1802f0c564e52672c6f71fe922ae47986f704fe339470383c70e7a22ac3ab915b1c17020c7054e0784fe33947038a4f0e221a24466824d07121ba41a992d7010600bc160828b065a3d6a703cc8306620f1c9958a3c99cb0a541568f51149d23ce35686af149e23c615687110c5e19e22eac2e9065f1c9452842e9873a09fc1ca83991432262c1ea8f9d06a20b1413691b9149e1abc3438795147a0cc4526832f05d10cc63439226865f0cb474886870d5e23cc478828d051e281c19783310baa48d443c91651b1a08742618f2290f323342ba8a3508661fbe67d853a8bab286447988f110da33fc899914f0b8608749c283d3147a1fbc2ea80c885d309fc362886f10a61edc4b18a4d051a281c1e082e88f7333945288f4b149a381c3448e7b065a0cec5038ec514320a047ad83c11f3a0b1417487b90f7e215443c89630d8a293c3568f0c9eb7281c5128f0b10de1b1435686af149e3c3615693009e170ef44314ec599ca0e545284e7b9e9629346728da30572339452883991cf5368e52886890dee23cc47882951d8a0ab452786211b453b165288ebd872a286273dc0831315394e3568d8e9c0f3d2c5268ce514a21ba43708395073228644c58e0707120f5451283450dd235fc51e86e107120f1c1c681630db6187c37388cd0d12394c527920f1f5200bc03b82be9ca71bdc8999165114e22a443e88610a8e3932703cce51e9629441ca8a190c3e293437b88f311e20a541568a4f0d0a368e7a886af0502199442e8861115621c48a79133246a1b146b1c4c3043a4562699c2491a370f741f44ce990ba22aa672cce5149a3e046b34ce58e12293c34186af19ca0cb419d86c5140e21bc429936899cb1c24527874519ca22ac8d0913299cb1abc34186210dfa217433282950575333619d81e2997f123c2d243cf843a0f3c4af4cbd86460f7a652c51d0ad9328e1e38c83a26637c44b14c7d8e1235dc625ccf9057525a612783e892bf03cc2618d9692ab01549ab4951894e3e324a6c845114e3d6c2fe49459ac6165249ec57310d249dc850493580ca495c08f802e92630c1c88e436990a6206c431864906d214c2497c3b50dbe24ae3518d1a924b087c0828dd09243087c0e8491986ea366a48bc4cd1db5244e0808063046239ea47dc32101bd23de26383f9088d09ee16e827b0d2d2326109815a9167086c75e48b18d4a3292421c6290d311e4e2768d6a8e171a843148e068b130f840d4454f8b624402296c7611c69099e8b288d6837318bc7a640d5872624aa036c0d701a617bc02c88cd00ca018c03681af01aa06e4871857b032d06e66b3895e81ab019403181af01aa231c2c2819681ab019403181af00d2019c2bc8197190642746728cbf1926312c7dd8e5280db008c00d806d029e05440328063275d01b602c806d197a1c9406a895f12aa04ac033806500c60e541cc8919118e0e1c895814503620f1c49888ef046a35e46bd8793114d03560368cbd0e4a035c06985ef00b2233403380650046427406a8969037223740a288fb03a60f0c38582670a9a32fc6518375036e24ac895893484cf019463e81b7126a46f44958589230906e62bd818d1925035684e86ff119a034c034806700ca008c00d857919ca32fc6498fbb0a9e3c3406a81db0296074c0bf8ca31b7a1e146d08ec5053a02e40038e4681ab) (q (ReplayFast.packedGroup 6 0x199a9d7c62106ce34b29d6ce7300e54ca62568440973b118c5ce4ff98c423fe2477d32911dd4e2602181b2a55f1bbc3798b250272290a913ca5102722cba5c1c4e30acd0266957809917362e0c91386f10dde1bcc9c453ab8db21b7411282210ad5418e2ef906297071bc45c185830d121a1c4fa53a9965a16144ec53a7850227da9d1c57f0b0627c29c7c13514754e26599930b8d062cd2913c6f10dde489c09a868313ed431e0ba8029055d2e6e99486f10db61b6437986dd08b619dc33e856d0ace0ab4194822f09ca05d400e802b01be020423984711caa110204cd2af0db61b6404c8b9b08b60aac33e4b9b8256020c3778b9b0e3a4e249328a5697371c74041868302561bc437786f3166604e49328a5481334abc04181ab0e3a02625c1c6f10de61a1c3448b3083571b6436e84570ace135c239409981064abc994812b0e661bc437786f317062ccc09c8a55048a081c0d581692616037c22980fb013e026422084749707020c957932902562e6c8638b8308b606ac377824527452e0e863845708a6116c99485611705431e041932902561b6c36c86ef0dba15b42b3847302d2135c985919927452e6e9579329218e2e6a994c6d90dba4eaa5cdd32909c6114c9d38b83a71e1a0c36c86dd0ad605a409587330de21cac37786f3166a295c29580df20c609141038099013e2d645c180fb08822e6a9d3d329010604ac2b081aea7474e049c7c68327131bbc379813916694ca604186d90dba15b42b3932908e54e063418a56a18f020c95786db0db21b74863845b250215b42b3932982d24ca2985c24526154ca63958f2d1cfa0fc2985c733040e47ec06f52af82561bbc379871d164a04d409c89e5148649de0419265849e06ca920c58313c1489e3779217826a27e28fdc0fb01ea11ca8e7c6f3148204e459151b98de628f409c8b1e91df1bcc4a0813911dd0e463888390a35f1c041e483bf1fe9468635291598c5e1a6289dd323005d44763798389071a08b49a38fb502ed43fe87f85a4a15b0cb48ad4f6f9ede42b2883c04b0165440614690e98d52193a852c0fd04b9400e9c4802e9f0313949c74eeb890e2412774c4e509ba3c92611c22b18453b1e99c91fa905f20bc71c4ea38a221c4c0b5856c9c7b171c8584e198dfe386439f47ef8b7e1fba021c0432701388e2888c2c9ba740242db8c7f80a614ea1d1c3c906960e8a63dc6a70ca930f608c811d0b4d2fa62df854097c71a0c35786fd1aa12f1e1b88bc697c30c949c94bd1845e135c1f48e910c1a349410289511d252f3e5a389f90aee2cd25e3c313053d2f0e3719328978319741898dd28c631c3c9718631005d2eee267890691a70ab415d482d8b8e33fc41992af0e751e6e2de85428b3f184c082861683273b1c35c40339f02064c2c380328b1b1e843e345878312066c0cf8bca848700a43a441e58052052a019c59f0be6079407282430f3e1d7c0c982350e8e16dc019861d00a63e040468085084610cc2318eeb036214942f982430f3e20b42c382350b6e378c3cd87470c2e2eec101822b0a4a17cc2c382350e8e16dc30e85010c2e2f0446988d1265e340c1818bc30b1a1a1c4fa8339054e19ec69483ee97872f2c5ee8be3041a131c3fa4bc18d121a0c2c68bdd1cde2f8a5ddc98d0d121c944c84587979e2fa42c38be08b3f17cc0f280e504861e7c3af81930b6e1d1c11a86170c3a3e0404686f3094a17642d082030b3e26245dd898d08c61c9c77589910d122f3c5f4854d17c12eee3508f3c8ef74c8c0a5459f846a064c7c081b0832708d43a383ed0e8e16dc30b822f00ca1d1c2db861d0c2e0fc418e8e7c807709e416e40338066065401d410f84520ebc784403b81ca3e040f2808d1e4200cc29285f30076064c11a81b30e8e090c3cf877b021e16dc30b859f17a22f1a0c9c5f301ca00cc0f2819304861e7c3af8eea806708d43a385b70c3a1d1c7c081e5011a3c8411a81b3177616dc0198617178208d43a38bd10b3e312461e819d1dd12f0610681871d452eee804823517862f445dd846317812f0e2db861697772f0c5dd818b0a9a26225e8d0090b6e08bc29e851702ed2ef62c781d28b3f16dc2cf48a384f21d22417ce3d0665167e30b859f0a7907963a3823507e217cc0728f8103ca014c5e88bbd214a16dc3a382350c2e135c0ef81db020e228c77587611c4620bc11a852507da0c7477d8c7b200631fa711c11902960fb40d88bd3863a3bea5e8c1db02fe460c5e948a38b6e1d1c11a861709ae041c711831d17a2046477d88a297a33bec5e34bbda14a08d40f2805303b63e042f9852502aa2ef408c88a28b0f15342c34bbd841a055402981df01ca2f4c5de82410f3e1d7c4168eeb0b0e15342318bd0a0071c742c64bd383be076c0bf814b022e2f4c5de4e6f87f2131c2244c51878e41ba5e9c19d03162f1a5dec0e517a631ec019820d030e39bc12041e5a21a08d40728f81036640240f281df03b602343a385b70be6145c30b859f177a3144019819d1c6a1d843d090bd0482400c1048176a1c7048c0be50a5846a1d1c9cc509d8126269284cc34b0749424e11581d0a05f065411a8c3f213130461bf83e88f6302240438c108077043401d418197f22fac5f68bf30f622fd209dc02d005640ba01dc20d0302079401d813b048140be1ad84029f1b08347c64fe5841a) (ReplayFast.packedGroup 6 0x505c5fb4e6d80d60db40bf816b1cda301425e81670366183630685ee9cdb02ec06384d1099a30245fe8f2308ce195c3398463176e2fcc5fd8dd50f3a0a7a25ac307061a2fdc7368bf480f3069c03c8c01096a2fe42338bfd099e3eae643832b181101e60b58065098212fc2628bfd17fe30242028f231f561c443398079268550d60b5943500fe06caa1acfb90206130425f84c317ee2ff45ff8c05282e3c8a25ac4b5020206ca25ac4b5036530ce05d80c7097a133c60480df064a2fd41328eb1053112d65f7816302ce01940bf836d018a12f42338bfd098e13342678bff180a302406f8329064a0c7c5f98bf517ee099425a87a703b630cc5f64fab898613146028c0900fe34a2201c4031f5550ce0338b651c7238d45f8803104d600e4017840317f550c60d08c02a85b08bc0bb54298892509e32e8c06a83f00dc79951d582fa2faa882c4c51811373e69491d4990f1334a0f8c0481e7321c5f981911b9e03cc182830b17ea302447b90c38d262ffa6e7c0671002201469a876527ea05740af8bef000a02dc10c821b1c6a2fe46028bb7064e03f44898d291aa3301ca178c0081e706440798bb701d638e43ad877d02ba057c00a80c5088d03ce0c88d51098203cc22380111b9e2fbc2228c069aa3064460090c3018a133c266815f0f0a1f7c1cd8dc90dee3542861cedb08d22fea643c191060e0dd413090c3220a1ea43d68d35100a321c0ae508781da01c282ecc03088b03f4031942d0022005c1fc8bff285e509c26f905d0cba11145f983291d0a037c5f58225180a17d43608bf728521e1c38e81911062162a82ec0fd00c6130422685450a9a15245f58c050442069c7b3905d1f0234a45f6832917ee2fe410a8bf301e6421aa16d42d285f1aec604542d81fa1304a138449088e19742a6854917e62fac60283290442139482e542b8d822fdaa14c0fd00c60c7c7c08f7d01be3a146028bf9043e2fac7d683731165509e4018da10d822fdc15b8bf1056a2fcc78f942587c22fe26a1c05f0eea350c404801708f542fe04490bea84702240458bf517fe134c7d854218d7a301a83ec01720f9507e2608913180150766008f0588ce2ff23b5c65b0ed6000c0078f049c7f38fc5f55417980e0894270845b0bde1834a0b541b816e08645f585611ece05fc0d394199c862edaa0bc6c11801396e5f5818f1cb5505635f8bf6a827133c6048f131a51504635d86bd18022fdc18e888aa81f19841fa84cf089d503604e8206a81714f47aa88aea813261c4c5857f13213f4e39e86f71fa532062c1858516552f5e573858115e9157e2bf8a5a8ab315642af8d8897932f245eb818d19012f260d08bc89c0f18847034dfd81d237f22ead0ed05850e5e1cb85d4a80f4ce44ae540582e6500e389856aa80350040988135140150064cc813912fd4d362da934ca7ff170425853fd85620fa2636d3fd18da125c60053fd893212545ff53fb87420b2a9fcc18702bd4fde1108176a7eb08342a6815ea7e704346e353f180aa11029f7c04b02a14ca602786f10de64ca29f6c05302a14ca61ff93289d071bc4379801f1d051dae18a876aa7d734d49f4c76100e5321e00a844689df13bc64353e7931e04d451c502f94c20a045674c3f824a07425dfcc3f205e2efa8ffc51123fd4f9612c83e8a7c7020c9e953e1885e4f1263dc42f18f54f7e2768604a7bb0f04049813903dd4f6e2838360a7b310cc93f4f69886649226bdcf691af54f5e159847098b70b941718c5aa7ab1b943748676a7a70ab41604db9898e36e29e8c50b0b2945463549150a24f1b9489353cf97e218fc5fd53cd8bde16bc2d553c98e224f229e5cf410e5a0bf29e4c2ad0cfa1ba41c453c78a3216b21adc02d00560d6a9e2c6a70c994f0e09f8165035d424e015851f1e6a424c2d253c1805e073c92b447f88fe176c2d253bf85aa078c9dec2ff01f202b29ddc7330e5618729dcc6ad22b54ede2fc821104814ed624084b0a7671cac1f853b186561a629d7c9f309da273a957c9630cca09fc14a82b8a39f120434b51b9872a2b525cec4e31d092e6e1ca89ac919b115c2b6409981da03ac5ca403581321ccc37886d90e561b7401a91b90a5604d48e7857f173623344f089ef0ace2e7430948cda372026429588cc973746e404c80350a5604d437885c3173623344f04b9b826a14ac9578b9b119b0d9c4664b9b8de22e6c4fa52afa29e229c1b28862a39f1bc437789f713ca2e6c4fc86210c82214467f91cf250f170c8a751cf8dde1bc44fb86210c82214442086d90dba159c2218e4ca373066401a80990de21bcc4e889d7173627645ccc365275d2e3e129861697170b547ce48ef86ce258a333c7330e56418c06f40358256020c93281b311de096401a8667239e46e437992af0afe4a1a333c0350256020c0d780990e560dfc1f582b106ce2e2a01ac0830256499447781b3035e088401a8666919b0d9469746678de21bcc2388473057e0b0419c833b1caa289201ac12b010606cc0d7822102fe02643788b63006a01cc3ad8dbb0cce0afc1608b8f06720cec1f08b9906260dc414c888b04be23cc23a4667888604ac04181b304aa09640d7822124ca23bc14a91cf0cce116446651cf810606cc12a81af04421cac0d58e6101be0c9c1f546678de21bcc8dc92af239e15fc38d8a3316420f0c310887b10ba))))) (q (q (q (ReplayFast.packedGroup 6 0x518610f8fad27d6186a7eccfd928bf0ad48cacf31180d3f661188c0509a208a45f68bb701d246547ec545d86e62fe29d6cbf906e62edc0748209275a2fc401b8e471c6a2fb43ad822b0efa301482e93f8a8b3376c5f6482f976e2fe418480e9275a2fc401b882f05c22fd46828cf917fa195c3498f3317fd50be5fc93fd8e7230129dbc46317f54eb611a93fca6a70444043820906e6371a8cac0db019a034c5db80b906220c5c1858bf517f22fdc828822d045208c45f78beb1f5a30140c382b117e200dc71a875b0efa42f682e8882a12b1aec6004fd99fb241762a58c029e8b01a406f831d1e631af45fb4e4b8cb24eb42264dcf84e62fd41358bf1004a3cc43398e4b1b9e2ff2798c545005a3a745fe8f1b8a9a300a74ec4e308c138e61828e3917ed2e7606380b90606019c1fc8b9d0cae33e415790ed17ea00a45f88305006e2fdc038875b0ff6111c2a28bd117d6154471c8d2918092f46116817c973b02e45e88b9d17ed2f461fc80c7089220143b280b916ca0c147998e4317ea00c41398cf90ce219ac0c68beb12da4d4c8ca4bc181720c0c0838e61111613642698bfd18122ffc32c82b5176e2e76158941f17e1245e32e8f3091ef040c74247fda85e00dc843875b0ff6137c2728bff180a4d0c47b47d781da066c9db47a7856a50523c8c659180d18363608c06888b2ffc1e9c3f90891098e0f6879119fe1f847a283d3062e42c20afc2b507d101060208c0281e70dcc5f5404183020acc5f8946317f601040af8bfd07ea1114603905d18020ad4030945917f2018c0798beb0442069c0ba8f1b02f6042c0918bed0a8a021c5e88c050ace245c38787fd19f21d341318bf481e70dcc0794445a8c60604154815f17fa301c82e8c01056a2fdc031844517d60884a2e444583020acc5f88bfb02be2ff4603806320ba3004a2c8bf906da300c079c2190a9a42f4079878717ee201418d89171e5a30120afc18102be0ad45fb415f81fa301c0c0815f28b60ca45ce415f830251645fc8c0717d6111460284e11806057c1b987a682bf060403180fd044a037c1948c091cc22fdc601945917f21f5c3be822504320dcc0c886bf02be30042a2860c888b0604a2c8bf917d611143f9c7391811111622287850fbe0604a2c8bf9180e0dcc60187a783223722222c18128b22fe407e80630652138c06f821f1f5a0dcc74e418198061fcc5f98c0701fa018ca318bfb088a300426c909517fa0fd40c08bf520a20c945fc8f2d1d0a30145f584cd06ee2f020c0cbf3180e42545fe865d0fe61114600946317f603f4031818101b20cac18f8bf917ee517ca308dc517d61eb440291190a8a05ec7b3836d0f4e2fb2a30c3771b361eb4402854d22314256222946083030b1426c8181272511163f98bf3180e03f4031844517fa138c84a946501be06067428223043e0602a32c7f3180e0c7ca1547f38fe6518e6018c0708d21194600844517f91fce6048c0717e6196c35e8bf7056e2fc49e7907f0f5a1fcc601868b8e3a1a2aa30c4671801517e1328307180e05fc0d38beb06ea0a643d487dd1b915166193822301fa018c15a8bf7180e516406f8bfd28b6136482e8c00a8bb4e4ca2dc6bd1811516603180fd04460c9c06f84d51802138ca175457897a1ac460494558652514e33986b8a17b15340c8815ea12b138c07e806320a20c945fc80df1d0a0c4c112821f17d630141bb8fad1d3a1e146d0829f0cae1ae274ece9d18053aa632e865b17fa3aa4604506d843201741bb800f1bce37ec70080130541003e006800f21293e96181831b063a2fcc5fc826506ee0a843c1906c9e5f2fac1bf8bf89c97301c06880cd019e392c5db81011cf250ac6004e4b81c200dc038875b0f5e392c7d28bf69c97041c6008e4b098213145fe86731811392e0818bef020e300407080d1019a00dc32b808916ca42f45fe8f2f210e15143b087a128a6030c187831117f23024335867128aa2fac0c38551180a392c2f7545586fe05f49a2c1212689514e02d88a10fea2fac105820f17da2fe41bf8fa0a17b041c6008037210e195c3ad8dbb217a2fcc33994519812513e35d8c06a17b098c186829a9c73038407f8bb7020e30040818bef030e300c71c85fb0ec21e8485e544d82fe061c0ba8beaa8970c14170882ea3ab15142a891d4a88f0c9c5b28029024a511c37693410e1e0abaa23c10b005205542a2832700ce19ac157836d288e05743c38d35100a1d84a248bfd0d1e23dc5ff54498452138c06f941981020384a0c544797d651160c88c02a8871fec3be944306da0dfc5f5818d02bd510e6828cf917fa510632b844ca87f0204084543d81c230047dc810117de50ee5db8c03033a390aa1cc2310d264f342f854379d1e2fcaa1ac015002e056c3c1829aa82f20044018d351b42056c009829a9cf3018c73c53438a92300a758c20f06121fd2739c4491ce6390a736c69317e930ce044830f1bcd01e60b3806502fe0db425e8079176e50d47368bfd099e30cc6048bf30652037a736c06502d601e4a1a8bb7017612f40b3817f06da39b47918eb717fe2fec2658dd501be30243ad8329064a36ec5f98d9b17e939b6032816b00f206cc9a18c01176e02ec0b3817f06da3ac460484cb1cda2ffa758c65717c219cc5fa8bf31d62419a9a1c4c1097e130c2628bfd17fe30146048f231f02) (ReplayFast.packedGroup 6 0x138c3fe8bfc84c71d843ee87a10eb61fa410c81871e221f5c1cd836304c5219632b867310ea2ff2426c4791c6920c601b881785622fc240ac08101bd1a2e27180bf0bf70c7c73c458b863e38322acc0e9033a38d22a5c7ad1b7620143ad8449001201ca14bc2b50cf508fe60387fd17e1078610c8e8e8317368483341819baa2fea05fcc030ab22fcc3458c01017e130c602823117f208bc5f58377044a2fbc1158fad08f217ec0c58f8c817f1a2c60084790ab22fcc104829703022fbc05f881517f208b4114823117d62fb47d68c050bf20624601854b047e1dbc0ad81e1062a1e1c4188ce50b1520563458c0108f20a5c05f818117de15645f9805f04120c4c06487a1102a2fac1178c050bf20904a328c02902b15645f9805f0d16300423c80bf04120c4c6f38e0106ee0a840098dc70ed7062c60140bf8d16300423c855917e6021c05f8bed044e08a41158beb17f2301482e906c89e7390c3ad877d1d8106063458c0108f215645f98209030208841118bb717d645345fc447981da03c43e242978cae1dac5fe868b180215645f98297176e01045f78465180e2fec601865b0bf630243f5876b17fa1a2c600855917e6017c10484791e46151440b80c90fea20fc40a84f3092615bc2c785e50bae301240bc5591d622fca23cc68b18022ffc63683f709e6205c4038478852f21342ac8bf306260a5c5fc8bb128d25162426cc0328c623240018dce8fd7022404590c317e91ebea13874a8ed71a2c60084c10ed62fac1138bed010e08242ac8bf300be08845f780f1045a2fe41898de71bc608bc60280db01b2300c2a4844d1f26195c35c8c088ed7300c3458c01098215645f9854d0ed62fbc0c0821f04462edc5f68bf901da22723b5c68b1802082407885fb031639c40c5855917e64fd443287ae8d171dac603868b176e15645f9884d17d608b45fc87eb178d21363458bb70ed621345fb8c070ab22fcc1ba82b717e209843f5829c8ed71eb44028c070d162edc2ac8bf308ce11a46018bfd17f6197488c85490a9a1dac602484d980e1a2c5db804117de15645f98209060e03bc233846918062ff45fd865d07ea3c3442684cd0f5a3014402822f089615345f547eb8cba3c123b5c22f17d51a2e603855917e61a2c0748bef0442087c1118beb17da2fe41bb94631b7a1fac69a800727d11a2e345855917e608243b58bfd0cba3c341898bf9176251a4432476ba8c61daa5d8c223045a2fbc0c38bea8ed71dac5ff808b0d16300c464c55917e62ec46028e430eb61d7c3be8fd717f208b41148beb17da152c7d688c88ed715645f9868b0412118c5fd80390ed630246e78eb1861a39b26e7d4630ab22fcc02f82091b7e021c5f682270452373a3b5c3150ed51a2e7588c0901762ec460284cd17fa1a2c3ad94631c852ec62ac8bf3041208bc118822517d62ec45fc4eb18176031c2ac8bf304121344602822f0462373e72d8bf8909b031c2ac8bf30cba133414f8c05045e08c45f587af86ee2fe2345cdbb0efa031c2ac8bf30d16195c6e2829b053e2fd400987af17d60ddc5fc822304622fbc85e8c048f5f08bc60284c921851a2e3be87af017615645f98209109a2fe43458c05045e08945f58bb1a23e2fba426c223045a08a41188bef17d63eb46028883099215147918bfe8d1702ec063855917e608242648bff1cb6089c5f6869317ea09949fd45598ab21a2c5f7804104421f060c78bb68d17156411a868b176e0ad40c48beb045a0fa2345c19b0ab308243e0877d0ab22fdc15a8bb70d164eb47818bf9180a1d843d0884d17de03a4a178240909b08840798dbc8ab315643e3c0ef01d61f165f78041176d1a2e3e0877d21e60824116822910ca2fac7d68bfd1fb2056c6048dcf128d15663e0877d21e6082475887c50f8e1d7c42687a11e062edc02082b317de301c5f8824117622ff42ac82e117ea1a2c67c4bb180822fbc4328bf917623014a17c5f718052ec6117822b17d63eb430d455980820cb48798b650ab219cc6048fd917d608b4117942e8ab30acc06d80d9055e33e401682f908c2119c04184650ab2213c5d889989d630cb48798eb128d62ff4161947184d651be4a3946da8b6301aa35ceb1176e3c0c3af805b0f821df4879820901b221945fc8309279e43b432b93ad180a13346f380111ce54f3e19682c2a19f1fcc6024eb18f821df4879804105662fbc6038bf10d7a3024a358bf51a0a2ff4030886517f21a4c5ff808b098e3ac2432c209045a08a41188beb1f5a433c60247c1a1e61d6c3e088651e062edc02082b505662fbc5fb8bf1279e33e45fa946b860a0b8474a53cf980e0ad45fb82b30d17195c3608c0108d2300c9e7868a9e0701d45fb82b11e062fc2879d46d176e43cc1588bf701d63b6487982b106da1df46de8d1aa1e751b45db8bf1006e01cc3ad946d17e2301c5db803706da1df46de8bef21e61d843ee946a9b7b088410f8beb1b7a2fb2a2cc223045a08a45f7945917d551b602082b51a351f7e6de87850fbe51ae6e48c02a8d334d43b08e42a8cf00dc5f853ad845e08c41128beb275a2fbaa32c221033e2fbaa31c19b17de08840c753538aa211327ecd35304462fbc7ec818728be2eda9a9d45f26a551863ad877d0c354d4e5db818d176e2fe418b93ad17de087c1128bed180a1344a30803717e20ac49a980eb17ed)) (q (ReplayFast.packedGroup 6 0x2fec2328bb70f1750c47214691897a138c27284df17fa30143c58bfe870b0a5c5f9805f023e2fb40438263042a0e1433a8691097a138c27284df0eea2ff46028bff10121e2e2c8889e8d230e1433a811f17da085414b8bf3010e048c0908263017e2d943c586570cd22ff46368bf50d221a4c6028bff099a16446a14c6d84c609941d08dc518671e945d8cde905951a4634886930dda1c3c9e685630be11e2e35c83848ee3158474e47498d72195c6e28e6c8ceb008c05f80e108f2037c26c8c00870b008c05f8c09070a038423c867501bd0e16604811f17da085414b8bf300be021c13183850e921dcc6f38da11bc61e2c2a2881517fa198422780170ee120562b093fc8f174ff414b8bf300be047c5f6808704c608543a48de71bc61dcc6d0802b1dfe2ff4330837105433b4415047498242047c26884cf099630145fe8bff1a8a3c8a1c2cc09052e2fcc02f811f004602fc1c286e10e1e1c440bd8749097a13442628c051802340c2f7474998122fb410a83c7010e098c015801d004600a406487a10e7230143a484dd1dd21a7c352925705b91d260bf8215004602fc06f85ef0be6095c1208bee870b048c0908b650c5e1bb2188c7730fe23a8214bc29706fe2fe401180bf0622038423c80df1802136426b90ce86230c445fe8061023e2fb414b837f17f20854090812316ca0e14376836d010e098c3a48c090f16300426087730fe23a843488bf48f17047c5f6829706da0dfc5fc831117fa1d246048023017e4e4c26c80df020e30423a4c061042a021c1318023005202fc26787730fe21f243368c010cea037c7dc810717de2fdc74a8f2b05be3a841ce82dd17e919d660084d727f919b626787a7176e1e443a74311852e0dfc5fc812102462d941c286ed02e200ac3368e9d08c2302427093fc852f048c090802916ca0abc14b8bfd061f19b433a86ec852f2d94091812100520abc3358c090cae047c5f6826308860c3c1888297042e301426e84d717fe30043c594148623133c23c8c0109a6135c5ff8c0507f216447358448852f2d943358297176e30242678657010e1d3a14bcc0908860a5c8ca430f96ca048c0908029055e19ac6048023017e037c1878bb70f4e0404600430f804602fc06f80e116ca048c0908029055e19ac60484cf0cae047c5f6808704c61d3c01180bf01be085c1058c0517de3ee47e6941484c700a45b283030e920c446048263055e0c3c5f58121024619aa187c303004602fc1888c0900521d2413182af0d6a037c1878bfd0186042c40a8081176e06344a3cf1b02b5213678d8160902b0c0c014874904c60abc32b830f17fa031c3c388051e3611323efcc011f7204045f78bb7030e390a131c35506da0c446048749018602e40858b65102a2fdc182830917ea2fe4348837f07021bb45f5812717da098c5db804117de301c0c487de84c706341314815817e0ac415a8bf1176e301c0888bc118010c461878bfd0e92031c05c830300521ab418b830b17f22fdc1888bff07f21e2c1bf8beb056a2edc603818d0cb239ca3c5cbfd055e0ac432b829717e2507c5db431186162fdc1888bf5062e2fe4356830f17fa1d241818029017e1e2c15782b1052e2fc45db8c0721122f04709938318020cfc3fe8efa8f170c445fa869506162fdc18b8bf90e9202e45b2836d06aa0dfc1c086ed17d6049c5f682b1056a2fc45db8037031a391a187c74916ca0c3c5ff878f0f1630223c7c02b0052251c339868f06aa20523c5c303004602fc1878bff09b6037c185833f17ed0c3e3a480c30172042c3c5836d06aa0c3c5fc837f0f1e2fac4268c0906220c2c5fa8bf705e22fc415a8bb7031a232601b88659c9e0562426cbeb005619cc74e851d288e04a2187c3550e9200ac5b28317061e30245fa86730d2220569a08e9c8f1f0e743c5836d0e92030c085837f17d61e3c5db804117de06240ac877f0f12205427184e1181230141888fdb17ea0ebc5f648158606008c05f88148f1f1e2c3a4837f17d60db406183030216008c05f818d02b234d43b0878f18021354a1e80de8f1f030c3c5874906fe2fac1b6810b031a056469a876107020d5423b83030056008c3c78c090ce63a74a248d450a3a15aa3c7c01d00521ab4188874317ea0b54426829328cd1e2e3a48029017e251c6048c07062e50445fc466b8cd64dda3a4cbf3061a2fd41898bf90e920ebc0158023003a494c4328315181200a405f8b650d221e2c602878f0a3a451c2b181288f1f50e429085f08f172fcc1868bf5062a30243498bff06262fe43a483af17da0e741838bf7017e0c0c4328e79176e008c7be8bef018e042c2c88fdb0f161e3c3af880908f600242ac8c028e932fcc1838bf7017e0c0c432831317f2008c06f830d17ea00a419e874890cb008c5f984b518020c345fa830717ee0c4c5fc8315181202e4181810b017e2d942728c0510ca0f7c1f0836d06aa2fbc34885f9268e0e0c7f28bea90cb0c5460484df17fe138c5fe83f909ca30141868bf506262fe4063810b073a0ebc5f68fdb0f16378ca1444b5862a302405f84d909691f5e26284cf1802222c5fe4263a8d20562088c0bf180e1f5c19f8e60802b08643af805d08f230cc5fa875b0ff602fc0068015000a04443fa831306122fcc5fb82b5176e21941588cf917e2301c3eb836d1cc2098c0818bee8faf) (q (ReplayFast.packedGroup 6 0x37c3498bff07f211ec2c792fc870b056c5fe80eb17d6008c05f84bd0982037c60081011f722edc8628bee852f1f1c1508c0901922fcc07581b527062fac109815b17fa042c05f80dd06560c945fc8bf506ee0e8414b820b037613342c78c05194a17c2150c0c917e603ac5f5821302b62ff41318661099e1e343c78bf70f8e0a841bb838517f11e3e3c6815b17fa03245f9866101d62fac18c8bf51e363e923c6c15b17fa03245f9866101d62fac3c683750ed51e360758beb01922fcc1ba82a182b62ff426780eb17d6084c131808700ba1dd440287731b4203245f9866105411dae0ad8bfd01d62fac0858023017e038423c80df1802135c2698c051a6e2ffa064c15b17fa03ac5f5810b004600a405f80c90ed6038423c87c718022fdc18d8e610b1639f415784d3181230141b68bff180e196469b476b836a03243b580eb17d61e34190832717ea2fe41b9820a8f1b021c0758beb0426098c0da80c90ed6056c5fe810b00520abc1b68f1b1bf51dae0ad8bfd01d6008c01480bf097a133c2668c09180a0ca415780df06aa04a429083118a3a4bf20aec0eb17d6084c04382630216371c3c081890f8903260da80eb02b605743b58c01036a0324193831101d62fac109815b17fa042c01180bf09b24e4c06f8bef0fbe04043ad8bb70efa061c4a3476b87a606d40648327062203ac5f58213010e056c5fe82630ed63004158866d056a2fc46048111176d1dae0da815b01d6008c05f81070b160572188c15b01d619d40ae420b81d62fac043821304c6017418840c997f206d40ad8bfd01d62fac01180bf02ba0ca433a80c9097a130406f8c011f721f7c083810117de1d6c5fb8bb70efa376c0c3836d105d0326075815b036a0574194867517d6084c0438bfd00ba098c08580c91a6a03cc426415da7064f5433b86e70251056e0ae815b01e62fe20adc15b04162fcc6038673181202fca08466989aa300225fc0eb06ea2faa1c2c31d06462fdc5fa87c7217d082e0758beb06ea05720c0c0eb17d6008c05f866882b703ac5f5810b0056082c2308545097e30042338bb7031e0e1406280bb02b636ac0c043858056082c25f8c0108ce2edc2318bfb007203ac0c784610a8a2fac0858385180a086c9f5815a870b12fc600820b02ba03ac5f58023017e0e145fb86699dca041c5fc8e6106ee2fca1c2c20b097e30042338bb7180e03ac5f58023017e1f1c1c2820d04322fbc5fc8fb91a523d1460444bf841603ac5f58023097e083410c8bef17f23df41e944bf8056082c23080eb097e2edc0c784790a8a2fac085946902b512fe60386bb18121a2c1e9c60d17ed0e16015820b08c215140758beb04c6042c1c2815b097e1dba1c2c0eb031d082e0ae836d01d62fac01480dd055e0dd45f9415d82ba13542718d5082bb03ac0ae8d350ec219a45db820b17e60e145fb818f0f8e390a0c0c46303010e1605f8b65070a0c6c44587d707a63002105c669176e057469a87610f0a3684131852d04162fdc05d83848cd3119c600860d17ee0e1434591048417098c1054181831e0602105c20b00e114b6793820b800e0a620aec0eb17d600ac05f8b650a5a2fe43b580c5041a084c5f78bed008204940938bb702ba11843c686691f72082c604415d81d62fac0858545031e05723c6c38517ee00ac5b284610cd21afc604476b81d62fac085944502b114b60758beb021608640ac87c100821dac5f7438581d62fac02e8263021600ac296831f06360c7418c8c0917e62fe45fa821901120e146f384791802301c32d90671b42119c3c28bb7031e3c3a3c1c78320cd14b60758beb04c6042c01180bf01be39e40708103176e2fbc0c3820d02b2371c25fcd35000614b21e9c4bf18121e3c5ff40f381d603ca1c2cdcd1c02058475a9066852f1e343f88f0681d703ac14b8c0906522fcc1958bf9064a2fd477780eb052e30241948bf3023e2fb41958bf9064a2fd41d0826504c630ca14bc0eb28422fdc18e831906362fe45fa8bf3052e1e941c2865706e2419a1c2c2970f4a03aca108bf706362fcc18e8bf906322fd41c28bfd06e2226a1c2c0eb28422fdc08f831d17f2048406e802b08c235149fe4297823e2fb4075942117ee0c745fc831917ea0e8418d8bf304ca098c5d8420b9e8a301a075c0bf01d62ff41e98c09070a2fe4a088c0681d70f4c6048023017e03ac06f80e1052e2fcc08f8bed04c61984267889f17de082c786489f81c21a3e0208bbb176d0f4e07586b916ca02fc08f812102460e145fc83d317fe195c334889f17f90f4e347869307a61bb244fc023017e03ac06f80e1052e2fcc08f8bed04c6131c786820b17de01043a58bb687a70e0c87b40eb87a60e145fc8297023e048c23c86751802135c26985ad113e2edc07580e917ee241e1f08bee913f2fb423c8c0109a62ffc26b8c050b221354604804103fe19ec0208bef17e611e460084d517fa1984524823909f22d2a1e9c4bd052e2fcc08f8bed04c60f4c10b820b180a2fbc27284e1008230245fe8907176d0f4e25e829717e6017c08f8bed010e098c3b98de70eea36846f188090d2230241e984db17fa198483e84bd08910f4e08f8bed010e098c25e829717e6017c3ba88090d222ffc60484bd010e098c02f87751012379c3af8de3113e164460284e117fa19841e9489f897a11ec1fc83f717fa) (ReplayFast.packedGroup 6 0x1d6c1658e6300e60e741d0858f031e36645f640eb97e603ac60480f328420ce45fb40f3980e02fc4458f3081d71014034846317f62edc26a80bf01922fdc794875b1b761d245db846317f602fc03480c917ee3ca43ad8dbb0ebe1f1c195832517f22fd40448dc51b36195c1bb8beb0ee230147eb8bb70176118c5fd803900e21d843ee8069017e134460480c901d60b0405f8c0700d2300c194867321da4e4c1b68bef033e3722075c06901921354a2a82bc8193041c2c5406f976e02ec06280c7019202fc037831f1cf90326033943680df2fbc5db8bf7030e02ec06280eb17e603245fc812506da01bc2f98f8d0482300c002879f0ebe1562037c36d17de2edc03780c5097a02fc5b285ef0bda03cc2a287130b1e14647d68bed27f21dfc3c287890fe21f240dd8ea1073a2fd41c7803a824b2edc0c3882e81e712f46898bff098e514c5fe40c997de2edc0758bf3097a01bc07980c91a262ffc2638bfd0ce63aea064c0bf097a17bc2a2806f030e02ec0078fad17da03241ce888307be34d41bc83810ec250ca079c0bf1a0503ae05d80c5018e3a3a064c0c5097a17bc88985450b1e38cc441406f86520cac5f990c517f1003e015815b17fa03245f6800f097a133426384c1180a2ffc60085a1092213ec689400f824a003c602816118121fac079820b01d62fac131810b00de2fbc10682a080df056c5fe806f17e6008c0b08c09001e30147c08bf700822edca13893082c304940078c0502b62ff40378bf30cc203cc10580eb17d6098c0ae820d0d1e2fba092c20b00de2fcc0ad8bfd01d62fac131812502c208fc604866120da2fe418e832317ee2fd435f8dc518021eb44028fdd281e2ffc2528bfa82c30374105806f17e6003c602815b17fa03ac5f5810b016e11e43e38c0117ee060418f831902c230245fa87850cc2062a11fc20b00de2fcc0758beb04c6042c195832517f22fd410c83771ce90496105806f17e6003c60280c917da03ac5f58263021616845ff808b024a08fc604832b17f2086472b423f81922fb40078c050b422ffc2c7820b00de2fcc0ad8bfd0cc23f82092c0dd0416003c60280eb17d6042c05b84790f8e30045fb818102c21dfc403823e80df003c602806f06422fd4044826306362fdc3e380eb17d601741938bf904321dd4404823f01ba042c05f812517de0a842a285f0847f03245f6815b17fa163c2d08d5d17fd04960758beb02b62ff478d8041176e01bc18d8bf70f8e03ac5f5832717f208641908bf50112098c085818f0edd01be0078c0501922fb4093812501d62fac131810b004600a405f8b6501e6082c0378c090cd61fac27282af01be0db46fd820d04322fbc5fc944704b617ba037c20b00de003c60280f302b62ff40758beb0f4e2edc6138bef0f4e2edc0ad8bfd00465054158823f1f99082e0ad8bfd01d63c6c5f5406f801e3014079815b17fa03ac5f58023017e300479684d717de037c1068101176e061c78d815b17fa098c03740f3804602fc070847901be135c600400f81922fb4093812502b62ff40758beb00522d942a8800f17e603cc193820b06da0abc3358c09052e1f1c5fb82b1056a2fc46038bb7006e0634725429781922fb4079820b06da00a40078bf3064e0abc5b28127024a19ac7098bf50112302432b80eb17d6086c0ad8bfd0aa20174131810b00461dbc3ba866d100a300444c8bff031224945f7420b801e2fcc079832701d62fac10d815b17fa15440648bed024e0494131810b00522d944598787100a082c6fd8089011600445fa8bff089e195c157869507021bb2105c15b17fa19d414b40f3801e2fcc0ad8bfd004602fc5fc80f30416038423c87c718022fdc2c5831b052f30243c8876a84172fe40ad8bfd021603ac5f580f3043615441318dfb0fd61fca007c4bf04162fdc0ad8bfd052e3024330831101d62fac10d855104c6042c3b5800f1bf50c460ad8bfd01d62fac0858319063a2fd45fc83770f0622ca14bc20b17ee03ac5f5821b02b62ff42a8826302160c7c33a87eb1bf60a5c1bb942517dd0a5e1058bf7063e19d40758beb0436056c5fe855104c6042c150420b81d62fac10d815b17fa1544131810b0f8e082c5db804117de0a5c60487eb054306243b742978f8e03ac5f5821b02b62ff42a882630cc20572105c7c701d62fac131821b1d1d057679c8ec5089d03260ad8bfd01d62fac02e8263010e084c1508bf7070a1f1c32b80c90ea63012064c20b17f20a840118385019203ac0da938302b62ff40ae94130cf905761058bf905422fdc14b8023017e1f1c22380df01d62fac1098087036a0174131810b005600743b6878902ba0db41ef839d24a606ec094858f062105761508bf70f8e0572105c2a117ee03245f980eb17d60ddc10542a1854230240648bf301d62fac1098263017e0c7c33a84471cf23a3c5db4447854230240758beb0426021c0ad8bfd00ba098c25e84df09ca1dd45ff8c05100a0fe42a88446870b03ac5f580c917e60dd45fb829701922fcc0ad8bfd01d62fac01180bf04162fe41c284bd0982321c06f8fb9176e21fc5f7438597ee082c5fc87c7054230240758beb0426021c0ad8bfd04c6042c6fd85511d9e3012105c2970f8e0a8460480c917e603ac5f58213010e056c5fe805d04c6008c05f83850eda227410588070a8a15445fa8c050d22)))) (q (q (ReplayFast.packedGroup 6 0x13246008c0917fe37447218e9f064a1d6c5fc8ef917e9049600780bf02ba03140ad81250a8a05dc03c817c82bb02e45f99427000e0c1c0208bb70f8e1d2a092c15b00ca0574263812517fd057600380b917e60c1c3e3942702b904960928c01017e374400380b917e60c1c0208bb70f8e2eec6048c07064a19745fa8dc50f5a36ec402875b08960024793415b800e02e45f9804102c1049600380b917e60c1c0208bb70f8e13043d740ff81720dc45f940bb8542301205cc0b9000e0ca4a3640b9816e30040338c07000e02fc06f84d928b502de306800797ee001c6034071a89a2fba003c041176e02fc003807117e6019c14f82b117e202dc5fe8659181203240c540b780822edc15e866880e3001c05f865b0cba30245fe831f0fd9001e003806500ce2fac5f980712242001c0208bb700e2019c0328beb070e06342c488d680e3001c034806700ca449c8e6800700e2019c0208bb717e601945f5818d06ea162445e407180822edc0338bf300ca02dc5f58bf906260782003c071181201045db80bf000e02e45f9867b017639a406f8bf503020c746e28bf91b761d6c07f40b9800e01c46048041176e003c05f8e61097a11645fe81251802134c26b8bc117fe30141fc8fa3100a1d9405c82b117e200dc1308073016e05fc0ba40b980822edc045821b0e9e02e405b412588f2098440b400780822edc05f815b17e60a7c18d82b117e2001c1308bfd11160af4600400780822edc05f80b7000e05fc863837f024a2fe2130c041176e00dc7998bff09a6062e3fe8c0082b701c46048041176e02fc18a80bb1cd2037c5fa8181063a37145fc8dbb0eb6056c5fe84cf0e95056e0208bb701ff390c0bf818b031d02ee18a8041176e02fc06e84bd01761d2c5fe888b212902ee0208bb7001e02fc05b815b000e200c0bf8da11d9a05d2038c041176e02fc064831f1802037c26f8bff09c62ff46ee88050eca200c6d08de30116139460284bd08f202ec5f98071008220c45db40bb80822edc00780bf1fae245c7218bf906da51344834041808211e46008467070a2fdc05f80bb067239e205dcbfd070a2fdc15b8bf1056a2fcc05f8c0700c6010423c8c010192302432d907f0f5a201405d84d3088901061c28bf7056e2fc415a8bf304c203fc603804117de018c00780bf060639e425e8319018612d418a8313061a30046048bf917ea1a2c16584e51d522ff45ff8c0507f217e42248801100620fc6d0829d06da47542eb85911c262fb218ccc07017e0e145fb83031cf212f415a8bf300822fbc18c8c090d1613945fe8c050cba08447864319980e02fc1c28bf7060639e425e82b517e6017c15b8bf100822fbc32d907f1c020c646f38211180a135ca278c008633301c5f9865b0d5a022c24e8bff09b619ea181c38517ee0ad45f98c0700822fbc181831f063a0c646048bf917ea196c10790bf098a133ca0e43858c1a30042338384852f0a5c0e843858c1a30045fe83850202301c03180bf0cba19645f98c09065238321c2cbfd070a2fac3068c01071e0404031800f017e12f426780df18120ca41928bf317ea020c2348dc502ee2fec3d68545100a44621c7c04117de0e3c5fc820f061204043e38c0700c602fc35e8c0909b2037c1948f0d17e50e3e0808c071d3e516a1c2c32d00820fa40208bef041a183460081010f8e301c03180bf28460e145f984b50cba0dd4a108fab1a810e1605f806302020c9c06f84d928be3022188c7c704810b2e26f85fa8437086c10e8f2e857b0a7c271945085431384603942b053f02fc0888e60852f0e74795411185622fc40838c01022251420ddd44b17e901ae0dd87610fba01ac06781a10baa0db46e441bb81c206ea132c00f017e15142a68beb06fe05f2131c3070f8e003c05f875f1c02390c296817f031e0db40ba423f97d6086472d420b97ea3f545f641bb8342390a0b0ce3f176d02e61bf873917f1001e032806b0f8e2fdc23c8c01017602e407080bf0302162c4458e7d02b630245fe8c05100619646d093431c96001c01b829b17e20ac45f940b78f8e2fdc23c8c01017e01ac0c0888b17fa02ec05c8beb031e02dc2a88c051cfa019c5f9865d06ea152c14f40b7831e2fac3e38bf708f2300405f806b0302222c5fe80bb016e02e40b08c051cfa019c5f9865d286a505c2244161831e2fac3e38bf708f2300405f806b0302222c5fe80bb02c2056c9a980670cba2fca0b0c801100a34d43b2816121a106065db87c717ee02ec00780bf063e0c6c18c8c0917e62fd432d8dc50f5a20140c08bfd1f26152c2a2817f02ee063a0c0cbb70f8e2fdc18d8bf3063e302432d831917ea37146dd875b063a2fe423c8c010302062c0bf807300724eda0c5c00f017e20540bb418197d61f1c5fb831b17e60c7c604865b06322fd46e28dbb0eb61ea469a831d17f2063430d8161800a01ca092c12517e61f1c5fb84791802038405f80650b16302432d8bc70f5a201419c815b817e038423c8c010f8e2fdc2c58c091116037c5fe84d31f460fe45ff41258f8e2fdc23c8c0101c202fc033831b0b1639f486740f38d4a0c02075c069017e03ac60480c9058103ae0758bff00d22fcc25a846317f6135405f80f311160b02079cc0717e6196c1fb8bb7007202fc0678f4517f203cc5fa8319058103ce05f82651b8a1e946dd8de9100e) (q (ReplayFast.packedGroup 6 0x2edc0068bef030e000c06380c301c20c5c4188c091c6a1d6c00a90b280d70ebc7ea8f9f03b216d4a064031801a000c00780bf06260c345fc8bf500622fb41d78fd521020762018c01717d6001c0208bb7001a2fbc0c380e109e50036001800702062fdc1848bf9060a2fd41858c09060e2fcc06380c300822edc0028bfd01fe1d6ca21826518050016001830917f20c145fa830b18120c1c5f980c70186005c5f5800701c203440208bb7001e2d943398d0506f20e04952818d0a8a50cca21875a8007005c5f5800701c201045db8003018a00140068fb8800b000c020806b000e04245f7800517fa03ac0358bf70062000c0028bfd00de51c45f8406f802e2fac0208bb7030e01ac5fb800701c206ec0358bf70062000c0028bfd1a0a51b2035c003018a005c5f5800701c201045db81071802003600694368063000c1b6803117e6031400b8beb000e03840208bb7031e36b2018c00528ae2ff2006c00517fa01045db84c30175001600b8beb000e010426084cf099a30047dc8c0900de3012001c01717d601045db818d002e2fac0028161000e3ee4001806b17e601c400683d2800b000c0358bf300e200345fb801717d6001c0708041176e016c6df8031000a00e401b8dc717f62fc41b680b880e3001c00780bf16ca0224045808717ea2ffc5f68273075e3f547cf81d90d4a1674722940c80d701045db801717d60634001801717d6001c0708041176e016c0358bf700e21d6c3b0876300f21e843e48bef066608346fe87f5078a021c65a40799b761df400b8beb000e003c12889191d82082a038d419000d01ae00b8beb000e03840208bb702062fbc1068e8e801b005c5f5800702062fbc10680e100822edc02d8e3a8007005c5f5800701c201045db8bf90432000c5fb810317de061c006867f17e5003600b8beb00822edc003800317ee040c5f7818717f203841588bf1006e228471a800d28c1000e00380e100822edc02d801717d62fe410c80031bce38043fa875b00d62fcc1bb852c80d701ac00b8beb17f208640208bb700b6001c07080030fea1d6c0388bfb00f200c401b8bf1017309ac00380cf019601045db800f055e195c017935707fa2ffc4528bfc80f3005c5f58bf9043201045db805b000e03840018dd880e301045db803900e1000e0358bf9002e2fac00380cb00822edc00780890116000c0068bf517fe02e45f8826d12aa2fec038875b0efa063430d4071800e03840208bb7001e02fc03c8e351f7201c205ccbf900822edc00b8beb031a01045db800d002e2fac10c800701c20dcc464406b97f201ac5f980b902222fec007808917ea09cc0458bff000e032c4aa8bf1001a0db400b8beb043203840208bb7031e2322088c0b9001a000c1b6801717d6086400380e100822edc0888bf702062fbc0c38864822302e40438bed001a0db400b8beb0432001c0208bb7001e02fc0888fb917de061c0ac8e270f0a076c3f8829682230db400b8beb00822edc088877d031a0562088c041176e1d6c03c40b9802e2fac10c8041176e0db405c878117ed02de135840280d7005c14a8386802f001c0208bb7002e040c5f7819b016e2fcc0358dbb02220db46cd8bf5000e005c0818bef020e30040208bb7067a04949af825f0532300c0618d9c824b02dc5f9811106da01ac3f48007002e040c5f7839d07aa2fe410784e8822302fc0078175000e005c0818041036502de0038041176e044400b406b8eb6001c00b810317de0384020943a802f01045db8bf700d62fcc131879f002e18346004017816e005c5fe8561180a300c5fb8041176e001c0828bef033a08442fb8310802f2fdc0358bf3060e02dc2a280ff0eb61fec6dd94270536005c22540ff80822edc00380e10f1501ae0208bb701fe001c603812500d6300a092c0bf001e0ab40ba40ff97ee02dc5b2816b01fe2ff42ae85651b1251ba07fc17f000e03840208bb71db21fec05b816b0a8a03fc6028041000e033c09286570ba9049626687fb089903fe05b8545000e033c020800f16ca156c2b18dc11b123ee415784c1288102e6003804102222eda05bc00f017e05dc0038041016e3ee40d940b7801e02fc0bb8007008202e405b8bf681730104273800f017e05dc003832d04aa042205bc1030365001e00380b7180101e601c9086800f01e40928bfd00d2001c05c8bf3060e01045db87c700b602fc26a815d01be0c945fa808901fe379c3af815a81ff05740928bfd00d2135405f80df06562fe41928bf501722fcc10e8215041e03fc6028bed17de366c3ce941a82c308345f7415d981250840034079824a2ff4034800701722fcc1838041176e1f1c05f84bd00f208fc0c78bf91f622fd40ae8c0102c230242318bfb007238d43ad8c071b76196c6e2415d82ba301400380b917e60c1c3e38041176e01e411f8bf9024a2ff403484c51a5230220b0c15d180a001c05c8bf3060e1f1c0208bb700f208fc5fc812517fa01a4694415d800e02e45f983070f8e01045db8079047e2fe40928bfd00d202fc26184d1099230046048bff0656374203cc12517fa01a40208bb7000e02e45f9800f017e01e40ba817706da158460284c309a213246008c0917fe37441928bf51b3636ec3ad815b9e524eda03cc12517fa01a40208bb7000e02e45f987c7001e02fc0bf807902fa158460284c309a2) (ReplayFast.packedGroup 6 0x4e40f4466985023e1a330c6432016161a071c08500b6038c85a465d8e1e15b232dc22d06fe3aaa32cc211041e3f1a30dd373091a037c306c5e5269917ee1e285f98126343417745eb8b6a071c93945e98c42453c6748e4c8baf1a7434b83250d711756357818a8b4316f429d459d811238122c5c6130bd6185a2c4c56d022e3bda2c3c34507760daa2b2c2b90abb0c9c157454b808606a2296c3c70b864e12279c3d506a21e52274c6a10ca913461e48a6e899b41bc30044c78a4e3452261c519185d12fe2fa914e897b188437c86c310de21c44298861255d12d652e870d151912ae14088530f9a484c32144a98b0204d425481351df912a636a8d72832712ac3958193065608c425484e5096a03ac681861c896b12ac36f872b0de61cc40c98d29065608c42548203040e046427284b51a26382476f81c71c260fc49cd890d1f3e35fc00f814e896b1cac9cb93ba8957064c694832b046212a410184b507be071c8898747095512d60c98d2909ca12d407587471b0912d62548203040e04641ea9359032634a47678f1320aa0de422d9126832712a4101806900ce08c419584e51d9e064c38787110be2071c1ef44ab8a021872254c5b50b76444a23cc01f0295031631480c70d4e19547e8804d05ea0312227d403207a05c47e2444d9af2112e45387e3106a4b7c1d24447878a0efc53741d783a2075c11585a4888b4f9c09c813113b1107e07b80b087a7069c1c343a181fa41421c7c56f1a3e11b2039c63f00e61fe420f43858406012c100437780a20134102433d811636e2190c11d22f5057e0af8386863f0aa41ed932a8633114c38985110de610d42329339278635fc6c4802e862b43fc7204311877e35ea0e9c11903a50c3602591a8860f046410f81d2860b03dc181c04b01590bfe34e82ff09be41ca172c6a3215d0b8e01682dd064a43ba165c85b0c850af67b0865085431a9416a82fe853f13b4361411f87aa46f408f838a85374e549008f61206649ba14cc43b21bd0a5e313928c84cb1cbc25d426388b6097a130c6cd1ae5097e156867a84af095c30a423f805600840a5421b952e13b453b403da1ce00f42c18585163d08360338329237d082e9d193a883c313747e54031806230ac60e82e11849064639683ea807b439c01e8b40821b13ec691403da1ce1604592400f870e04340f0806f056a003c0f0810d00de0e1c03383e9043e03f40e981d91f3a09cc47d848b00f64952007c1e1021a01bc1c3820b03c20434037838700ce08340ed815f037a09440f982b505520acc49280df09be003c0c2819118ee31bc35d8c74801f003c0cc8c85192e1af464a400f988a003c6218c41189e0c5c01e41e1821a086c0f081f10301085659c85c91695078610d8119021a074c10f8180821b043408c81e1021a086c11f80530042344c1c382ad04be0854791425f870e0ab40cb8c0d1d5d08fe08683870232019c0cb82a526ae41ea10dc387043608340f8815e843704640f0c7470b46461a086c387021a0784105c747056a0faa0f0c10d070e08340af81e1043e082c4ae420d870e057c0fac21f2149078610d8d77021a27740da8477070e019c14a819726f6057c10f825103e607d4105838b0dea1c4415a82a905660fac49280df0e5a0c04327823f090214f40f0859719e230ec675820d09322c5a106c839041a203c4f98869139d08fe4f489eb133a0a047a8420d906e20e4444880f0e3e2c5c343886913e1043610a820d021a168c12f823f03a5097e3a39044821b065c106853f042a35dc1b6821b13ba098412f8209043e04340d0c1a113e6276c2b989e4821b2f9c6498ce118e632bc08680e91fcd098626984db08d5097e1c3806704be3e7419088fb067e3a441f483eb1e6e0944492872d03a612ec015849084bf08540ec823f80560d541c587111d5d086e11585e8841b083410ac1970e2625742b5835106aa08ac0ec420d894a08342b78472841b12941ff838700ce12a425584ad041a015499c8214841b0b0c106821587161c447918472841b1b7c1a883551dea081c0eb420b86a24a5a0f0c39703c206860d092c913a907864f689db03770f0468b41a18afe38a20cec9c5139215fc4e7419b9a7217ba0cbc6e30dd60e2a0c7c21d12bd062e34186210d8640b432040b780ce02da0c0c587179105861e291b682bb0f14896415b84fe47a20acc42d0f35049637086e3183d044635082db20663bc2081d0c106ca21e207fd309035103ae11885ee81c31a9416a869c818f121c77940c5815603ec6a940c3805e33ec2138be8817f032c930810512aa12da05dc0fb015502e6355932c80f31ba4370838880e31aa414690ba80df065c0c881a1221501ae1958fce8083018c99740318062331c1728cb880630b9c1718cb2802f1ae426f869c802b029492a400d8902001e3518f24800b12b43d14003802e2fac006945d000e0cfc006836d00622fcc0208bb700062fdc1858305000a30245fa8bfd19f22e74338908917fd00360188bf3002e2fac0208bb7001a2fbc0c38003000e038400780bf002a2fdc182830917ea2fe41398e4300d61d6c7468bec802b00c45f98003002e2fac003801517ea38e440b4015802a2fe40188bf3002e2fac0208bb7001a2fbc0c3800701c2003c05f827300d62fb44188e46802b001c0838c0100622fcc00b8beb0082))) (q (ReplayFast.packedGroup 6 0xebc6d144af89ca3a4a17bc6a3090e031c34d862f1d9d043e6178eeb0dce043a15ec9050d262402087c5b3090e031c08785a884cf006c61d8cbf005d07fe37681f9803619ba06bc5b31d4d035643b829e81a716cc24386a3185e16a468e852103a1032e00d82bc80df070c0ff406da6ce081a034c01b27de00bc67d8067884e1682032c30503f2018e0a5814d023a362a02cc3af03a9009e08b8176804b4d140bb40238d060bda00dc725003621840368023029e0164012806900da01bc92f886100ce0194013801b212e237403184410b824384257924d1dc60e1a031c06d10c2016484b88c300d201bc92f833b0196006c21780af1e424394069405980de094c02c4025a4be0cec033806300360094378826681a7218406a88dc80d301a4031847080db01bc06b80d30b7e15b4924806d1f1217c4280456d8866497c19d806700c6006c012826785260afa06ac395117a25c4133406f8036008c430814b01aa01bc430806900ce019492687a90e2615b2037c01b004621840a588c700ca018c03748c79a82006c0118861029601b40338065249a1ea44b88267221a231a133c06700ca0e1c1e3886100d24dc41334d418036008c430814b01ab218446e925f00ce019484b83e1070e035269fd01d0d8934de2838d7292831d1c813486192820194031926310c201b2688cd110c9130d63a38dde892b125424c8c3484cf099c46e4d35877e1d8a452c3bf11492506032806304b206c2463c941118e15d44614d0d8b623d5a682c58f092133f605486ab0601016602c806900ca01b484d85689283160c2be894099e316dc3094cef85ca1b9c6174ceb8c421a0c3204ce984a24c72671c6eb1876338616d83b899b7014c9474cd58a2633f2667c3bd077e283201dc6970d3a0c9401d454b9f42152a663c6a7087216f48644cb984fe31ea65bc4331abe1cb43978f96996b16fc2a14cb38de64c8c29b87c0992f18b4135864e992b4b6c543857514f9321e35d86c119a932160db8c7094cf0eec5334c7796a2171c5ab4c319862338c24b8cda98df021c6eb4c6d836e4af262dc5b70a85313e67d854087eb0fd426741a19d12400a01ec03d0341133e03084cf1bc93116402853e8bef0efc2fb4c438dda30ee2908c3a9883399c28d916a9877147c0174c338e5e0fc2086c6ab021930ae08e910e985318741128612984f18a4612c8b30bad307e88793ed0ca5303607084df1e9930262c38af4980f1a9482b4c058d4a18dc169869898070b5472c4c018a4204a25ffc229075a30fa5fec6350c6e20125fdcd53250a30ba5fcc6f31dcd2fde0318045227527f61dd89fc83ff04f40ff4bf5809211025f9c5190ad52fc639a869c97df2fbc5f889b70aea26b25f8c5770b062b225f7c9ab157215f45604bed98b6000a5f5ccef0d7a333a5e8c68924112f265328bc7872626925e0c48d0b5216ac69486e70d3d2eee0ff82070b6a4d62148c6a905223e548194bb7896e39242584bb189be41c25cec2d30c6e4de25c7c2d304f92d962438006963f145c0a54a5d854a0afa527c63704f9279e37e85c70e7d17de28481b71a2e35cc2fb8310913f227c443495189da1b224a3c42f124d25162bf9004926305ac8074919a67200bc31b8fb4922f137c24849078bc2501247dc45b1d45235e095925085230a4432648c982e204a2459c6b71e490a467b082910ca922960db8509128a4262226c1b70899164699c88a48993021c2c884c925851636142828b005d090607783330b1a0902452c7131b3e501a450c511121d227e40d9004913b2274098938e913b276c09c8990897b1a1c25e489b8d5e0a7a44cc6e906aa468a445c583196d220e24390cc90ff170c8d24871836a383a432c2b919f20be2430c059213d216e78e82b8909b33e41578329108520fe23190b8906304845e841d783ae16aa417c50b0b9e154a40bc3c91c2920561e48d70900b04fc0a3802e9007058c7634739820a1ce2336c3c30cd917a634185e8823f0d5408f48018dfe474a3fec6f323fd1fe624190928feb1be4703474b8b5e293a348c7470d2114063a3874a84af140412b43a180c60e823f9c4c11db51fc62de92e088ff16bc23f41a5834a34fa3f6c4d312a11fae2d88f58860b07e4182430783e20c1a3d8c0850f611fa62888dd2844f089c6cc47e38a324dca3efcd7913cd1f761aa93468faf0f0c7a947cd8b6649aa3e4c353241d1ed634b869d09c61ed23e3c0f71b951f1607b90da8f8301446ba47af829605340298f888ee709241f4421980ba08643b947ad875e0334067935918520464a0647a98dc6446a3d3c149028243ea3d1c4170afe3dba2cec59d07511e8619684e70d911e76310919b0d0645bc80d4791a15a0fa23c7c41120811e3619f936e8f171aac1d8918924a51e26387851923911e1e2e483c91bed1e1623a8eb708e51e0e2829139032d1e0619d83e8833708940cd477f8a263d523bec147086a14fa3b8c61f0c811dbe8718ed70a791db63a385bb1f16168a3b5c4230a751d96814871e8ec706dc94a45958a1240142ca812b25651d861468c7a8ebf1cf46a786c68ea7116c3a7c70f0a22159a3a5c5bb171d1d263578c768e731364035458b8b16243a15ec28705791c361e287768d2316dc8e3468f84b61872345c6a9067646b233fc55d19f20eca33ac6eb06a20d4c0e8937c8cdb) (q (ReplayFast.packedGroup 6 0x1464306427b84f61a6a747c25927313a3612383ec9d13144c2d881d7023216aa4eec39913b93a1e066929e9cfb10d402b4e798de633ec6df4e759eca229a738c5a50e661bb2736d2ed165539ae0b3838686fb1bac1be85709af331fc6bc4e698b7a398c29e853b084e2012731c5bd0a2a33ec402843b0a85392e2f7822b0b5531fe63f853c9217144c485425f8d12097a347cd030d1e037a636cf2308dd1c661a883d522c646f2134c45723b9097e38c8c6d04be09a4041825914891c662a9825e8813020c35b82bf080600bc204847084bf1a1c12f826918021c62099c507026531b634387189803096404181b102ce30046818f7123ba185477f84511d6d30061ed833927c91f0619f83e88ec702049e9425f84d2097c3e08a3684bf097c6008e4b0ec630b2529c50b0b9e34d23b1d1e10786294c2be89e9137e142c2e7876294a7478473183c714a60e6463689e89cc7478437d87b902aa0e644f489bf0b9e06dc90f4e4b8e222bdc82f8c2d1cb6392a730c39913ad396e2be857513ad392e1e183991a6e275a616c3991319300613487c18e220ab435b825925ae22a404186e70db60afc3e081b29777108c4024af78de63de43d7862f26451ade1aa938684bf097c13486f70d0e1d1c12983ed07e20f1c1ea83db07ba0cec57b8d03153224e41de92b4863b0fe4267425f84d2168c61a831d07ba0cfc06f8d0308b224e4694825e84d309a435b4b4f838a3002319c083028a4992134c6330d0e09a438cc39913e909a613485538c5e393a134c63304d2154c38c8a378732278238cc719146e294e1cc89be946f1bec1dd8e548f4f0504017463384d21a1c2a98717146e15e431987a6946f093c343863315ee020c1dd86f71caa29145a1490b8de647e47594633855a1c44127808327a60afc19d88a90dce1ba436d863300f20e34759890b02c6050c5dd48a98106392a3cac141189d09a62a991bd036a0f5413483510d0e47845a785c70dee1a1c38e8399129a27d441a87951c562d0a38cc57f0b0a15e44eb89e10b7e1c6472747a79e9634ac5a147198f4e2d9a2a9c5530e321a1c8f08b548e33154c343871923c2294a38cc5530e321c74343835123c20f541cc83c313ea1e5472a8b428aa71a1c35b87190e3a30b452987110c5e0ab4727867926e228fc35684430b92200445488ad1052212c41785530c32291c2838a2d193228da616cc2d0d6d395e3ee93509cab1724431894c9c9f0ab493d4c2d8d0e1c6438e8399185a27d44df862f055a4dc422d8e4f13c130b672b86e70c5e3954498816b063e30b412a82492172138406f4e578106392c72a925102d60c7c6c08a450492037c22b81ab1d464b3499893ec9cab1a1c38c871d15ee2d0c727c5c927222532725c711055a4f4c33c8339067e1ad472583dd01bd392e1608387067e059c06f46b78d0e2d5415687110c5e19e435a86b7073227bc04193d3067e037c724c3dd02ce1ee25fdc41117f5391e39a853a9b93146c6e4425b84b6361271fc41102562fa271dc41109da410271cc7691b6d23762e088dc88970efc1e4938d0b8e06dc2254e35a012228409580328b1714442db858b201138ce1e28862806707a401981ec9c5317645f94e27891e1a5a706c3c919fe1f846b885c3213206d42a74e078b923f1a702c33b1c031d1c80f4dfd8c5e3eba3b6c2530eda14026fdc6b50d6e037a6f4c6b520ea136c7924d11882234426f3c2810b0d379619f833901bd377e6a782f89bbb33ec29e4bc5987a1eba0c6c299005d06160c681851789376e0768f329bb308840bd4dd7837e36b26eac5bf1ef214f428b806d80da08126e9c4871ffd1e863d08c129ba308a492e4ce384fe3e1a00dc01b19c532ce00d8cb2989f006c62748138036204a6e7c01b2261310e00d8c429877006c61d41a180360682622c01b1889310600d8c4097fb006c5fe4919803624623e0c01b0f81163600d858c900b006c402429180360a425e0c01b1781164600d85909007006c40147b580361ed244cc01b11311e9e00d87a68ceb006c33a461b8036186a39cc01b0e711db600d876c8f17006c3c5431980360c62088c01b0221078600d81e08643006c1904dcb803643ea6e4c01b25c9113e00d844e802b006c00a4dc580363742201c01b0805255600d89548193006c064406b803601aa061c01b0185370600d94068ccf006c3334dbf80364d2a6dec01b278136ee00d8f609b73006c8a347ef80361fba318c01b0c612f8600d8be09b6f006c9334dad80364e6a14dc01b053536ae00d92549b53006c8a24245803609123f1c01b0fc5369600d93568ed3006c3b44da180364cba27fc01b09fd367e00d93389b3b006c72a4d9b8036494a6ccc01b24ad35ee00d90fc9af3006c7434909803624226bac01b2065357e00d90509abb006c7d84d51803636da6a7c01b1e6d351600d8da49a87006c7964d29803634a26a0c01b1dc9347600d8e7c81bf006c06f4d038036340a017c01b005d33ee00d8cfa997f027c0844971846a07ba492c6210e0636a2330c2810cc1241678485a8920340b414f48dd803602a47cd8c131e2a249410248c78c3e0b9242cc68923c51e8e368901a8d9b105c3d186cb0d9a216432048c3858a1a6245ecd590b0d21de35d849a90c3212c30c466f8b8624e22d0c2d5240a0382059c0b320620134274456d85ee) (ReplayFast.packedGroup 6 0x402e3518ffe8913122406f500393ca173c4f64fff8b7a12e2698d35f1a613f9e12480de802f005c34c4e5189161a5a192c32505b934c66d9860f002e18d46984db383f21a62305c60b1ca103960728db29f1b3e341f64d85819e036412e4cf3858215741f54ced8aca0faa669cb450b9e2d4212dc74704b502ae6e18d8501552fae5f58cf319a61afc6764fe58dd2103a6b6cd6d1b053f864f28b41046e290a0abc15715a537e606e8df8920733fc4814fdd820a140a7edc22d07d93f661df8d729faf4bf430a4fa99f52372c6df4fd5838a00ba130c2611c3d2a9e37d85791c3d131e2638e1e9543104481f455f8abe298254fcaa1154a2a9c3668a9e9f9f476455e4ebd8366213c29f81af0442438a6dac5c323cd2bfe32087a38da214c21b4c7a306d10846276829f27be18643648ebd061608446da4afd95fe15e457e4fcd8d56367425842d186ae0b440e9c3b92032074a7e5c411025632d24c4c9870aea26224c5c98b0af22622580cb0109da2caa7e2cc131b4a02e2625c071051a1aa462582fa8f431e8467e4e8f8b6e3da2723ca5b200a297a600c1410b190c6e18d82ae920f33ec168908486fb1b941be46cd8afe1b32417c6ff105d12ae1e084aa9063241c60047f98a6e391a3f8c7471d1d016611480588c5716cc3fc44298c5610a23d5c37b106119d628a87f085ff0bfc34c40bf813e02fa02fc05f0f550cf61aa867480e700dc039406180c20cf2020c0490081186e28c861a862b146418a4fc3a6d6502a76cc6a5277d2f3e7608bce94673b642bf857914653ee635580a122793ed6387845b0a223bda07fc08301fd3c6e015845d1e35321e22d870f0a2216244274beb990e2faa7d8c3bb073226527cbc0ff0b823e5a7d6c1450b7e08027d5c5bf16ce492463f81410846366c2c6802f05a20ee40fb82f89f4b0e644d44e558df639527d1c5b71e513e7e97792f481ff093c07f4e93819a3a4a7cbc24f24b606a40578fa11b0e1cbc93949c5938a15f457e426989ea09a27cac2591282020c7c64f9384623e627c6d117045a06c27c5d31f0dd90a5e14782969e5f3cbc2bf858513552b0e7c58ac315753e2e2bf857915713e06038828d22a21a2c19d8f1d1f853df61ca89b49edf04ac6864f058d0e3c12783c3951e0d3d9619681909eb31c3c7ac4f61867609fc8154f5988b64b349718421086200bc0b28c409eaf06cc08b81b09ea71b8c9718cfa9e8b10b425d4051886a01442a14b4999f61dac0a5802f0846313a3b5c53d0ed62012318c45b0c612cde59b8b48958715d45614f3988ce48b2611c1cd1e6e16a43758c229e6f07342d54f33803e0a149d241c986b214740b781c902513cc622d8e810dd605a461185689cdb47147364f2f9362160c55d4215842a171c8a14f2d8b0a27d2754cad10afe2afa640cc811d513cae2df8d2b1e512a8e552857915453ca6387845b0a2216245b34f2780563c6e28d8ef69e2708c411685689d031c3c22d8e809e23416c4d44f0f88b6170c3569169233128d62c18a349e1b2ba42be89bc9e131b443234ec5a22a3b122c5c5d90b153c1e1cc89b49da33b4417d4f05823e46e2778c0f705f93a267448f7897f31aac5fc4eab8c4e48c22a5c5bf1a56051412782070a960802600c5e10b152a060a6800294db04e400141cb9876072c79a442988524f124e9d3d7211927460268051040d22f6343820a881322f43bb425f8866102208fc11f0e16097a44cc3c310c5102648786510a2a0ff628b8ef887231a9c663814105350d8621980831d5e18ac28a8d48823f0e64343825f06c20e441e083bb1e06047a1c8c3610d0e2a0412f89270722276444c8b228723449414786a1240218a449386f10e220ab484683fd1de2367c6df84091886048c4e889d3258a0e4244cc42f160622646008b2c91333aac2e4902486c31a1c12f836107820eec1e186290d4244049008f03141629b414d8899038646ea5a7c28d1dfd0d865408f050dee097c49384110d424804343829b11321c741b089e302c647948cf8b39025604e45a78a409e0b097c781c6a10c52249c3788711055a42341fe87dd1de104460e181109dff0cec81543618a0e15d41b04a819dca097a08fca81051a047a572c33b1869195674b829a823f1aa432a8437023e2b92772c7130de218a43509125124e3b9488092011df22554201840106a200ea77cc28f050e00ba778d0bb24020a3c0174eef8d42440a773ccfb1dcd350612c8e0107da185c6a0861c9dd30f6c1c34ed784b206ca723c11d26c9194632886550dce391a6bacd9d1dae11ba08fc6a91f2a43a46ba86e1023d35967ef8d650a053b9e402910c920f14444834edfa49216c476f856a9dcb1bc431493309b7715fc2ba8b069aeb35d46dd864c9dbf08c49514e6b87ba39aa746c3dd1d193b6e570857915c53b668c78a349daf3c8c2594ed1a36a0bf2766c7cd0bdd2bae575857d137d396e72d924116413b1e4c689cb01262682762d031008611d2760cec1164615f44ec4ec18b0615d44f14eb7878604e46b94eb58b0a3ac62bc89e29d5715e42bf8b2297773de45dd8f889c330f140f449658a0e172470c896512ea04ac0aa90a69d5327bc2bf89d6987b108c6d049219ef2153c2d88c3d1e2e24840d84ea18b5e1cda74ecf67070d3a5600e80ae9693481c5a44e93848e16d40e090468c1b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x131c1b789a897a715940a8c259010605422b2d0c104af0e648e2407d80fa0cfc16141519dae3d5c0d8815127da007c12b90c3045e15842368d03067215949f2425784b2020c0d88ed70e8e185412b861709f23fc45e98e00921300ac01089088bcb05a42f24edf8a26426a0e5c01d0395032e00f80ca984f1a846134cb78de6433a637c63520f9019e28a80669733049465b49658dfe25923c3c5111f551a162888ede8aef1bfc3c3431986323a8a2b6c685173104ce2bb813280d3012c03444c98de60c3a10bc217099102fe2e080be80cb012c032410f8ada043a109c21318dd309e06e8c26889b0efc2264bc181a22f023d6c7ad00b101062118040978b16c45e28f78a4d70f0c1745269843e153a933c2c512913c860468f20a4cb1044627510b8d4a078c150938b0146375c3b48c0d0dd207e40e18e2e9db30b5476c804f221600740108d0d24c61ba48c58e2ea4c70384606849086d3214c1b44a2787860eec513498387860eec4c1493b8de624ea6ebc2d50b420edc9d084df1bad497e23b8f3e92771a9449d4a2d939628b46c18b088037006c82e4369882e0da28e3ca0910c517962f28568881b13e480e435b86b6103253fc747238d1bee53f8a9282ab055437d525d8e2605c428e92a28483087412041838d5a060a585cb0b0af22c4a92dc51118892e3e1528b8ea4af218c44392710e3d495612783f0a4a705440d9524d93fa43028f6c2b503613a560a2824f27123a528c1c24b1a3533562db874707aa46f41f7824b19aa443463f91829f87144c2d88fc29d2b16fc8f64e119d2a38422ddc2530b76411a4fec3c1078627f28dbc5110e2605ac95143d387a60ae2708c2531c2137d637b8ff5236e37d21e9c3d307d13f0e7e1905c926b0f5416d8935070d4906117854ea45b3b2c0d85213849e29126dec3d51f3a0b6c6de507f848e346a4e2c9c520fe15d44e3520f86021f1c1f852078676312a902c6f10d424c528ffc437084a36aa8f9c60d271616d478c861b1b5a0b3c17d51e79eae4fb2507c3c30776283a8f1c3c3078227ea8ecc7470c2e0fa411885f0a3ab47142c18a0187860f0450051d38636007c0a851c9827209828e2c3c3078225fa503c3c1140d241613c88a326be0fa2184c48705ca16cc07085d709ca036c48242ff85aa0bfa120c3090481013e76c804f054136e63878db8a37f121c17285d7217a13645db51bb813a028c6fd8e26a3731d1c75051b78d5e08526c1c57b1b0546d65828093150541c6421874305ba037483851ad94862bbc2258ac8a353033494d476585a60bfa37dc6fb0ec946266ce84ba94ff15fc53f5115860603ec2364779a3121de230ec41f222a18728d2c04d1fa1468e24080de899f0ddc93943fb87f6133a4dcc58513711a062b78680937b160c4de4a35a812161451a4f0d858a2b8623b8ec895b72b8442c8ada937726ec7864a3d95062a342b98a969317262c2c28a3ca28f340c8a38cf0a33f340c30e516fa2de2c528bdd17b158146768ce8b32a32b1b9c34b517ba2f62b228c8c4171ff126ee2c28579137528f62be8a3ca31f2a340498b0ca31346242c28579133546264cf857d150d461e14f89d4a2f715cc569516f8ae62c328b5ca51147615cc521410188d611c4269810081ab03549ef5163965e105c58a515189fe31aa79ac2d503a5120e2e08c3b09063cd4990932503ee3b0c80b514da5721dda8a3d3110f09451637f86fd1685450e2198650a27b423406e9018a2770a94154908ca2732d145998f6d16ad44c644b887b1042215c32386d10c4214c459a512d968e2cd42b98b58a2431b8c886511f966616045ab511b886a343288cc6990d3618d4248456b805e0c8408b856aa2173b6402582a0a20b2fb462c5101884200ba74ece9d076943fe1e38ff4a17330ec85c4da78616369a171c1f905c600ba713c1f91c4e00ba87ec6fb0df22d0a87dc6210cc943ce27285d6a1db37ec33c40bb817612c2874cc6d09612c9e5938aa49db71a1c56a4ae99db615d42bf8ae8a1cf362415f50e58c5e49f2871d0050a66105c58750dba0ca434624385d699df170c3568cee85d7024c175423383ee08ca867c5bd1d4d432623790c59fbe0b0a861d33f222d42fe35789f8a097071c2da851f091e16aa7f2c6eb1fc9040608085029fd321ec8cf8fe910ae412a6edc63505c500de01b8ddaa17b033c06886b8a173123c2074405880a11442eb50b5a77a0bea18dc2c306360afa690cd2123950c963518ef3064a1a5a859d0750bd942be4fc8c8313ed42b627d86a31a45429e3108d2ca13f2d642e48b46a13700ac2d8848f03ad42668f98d72a12f1a0c54e50959aca11aa3cec9e513e6276c4fb89f90f3a273a849c4052321423616e8016a1130fac1588386a10f1c549915085864e0b02840c0df1a061164239507f8b062712171c2e320fb121477950738322005a836c42308a611c2833c6350d3d417693485a69e733ce406f905188b211aa79cc0811bf63ce2822cd1f0ade11aa81ec9f9166a16045ac4f19891a3c62819c3c505d91f8e64089630415122630684890fc540b639783e7040540a66ce846e9c3b1b943758e1ca04f1a8c00b501f877a37b49a7501d8bbe1852667c4851d91111e667844714553f062f280de9b9313b47e04cb1996237240175019a0e2175a807c48b081d1ce61f8873907d5) (ReplayFast.packedGroup 6 0x15e42c2833b072a218c3bb886f10aa13b491a89e3131e26d40f186a50e26270417d8771058a32144f5424186620cec815824102a20cc419d88d3249509060a882e907860cc419d82df0dee1524347808305720a541208b130c421abc332886310bd090616f868f02fe0ba41e1833b072a220467f824115a234cc1528bbb169646dc59f8df5246e294c1e386ad27422bca347c2e907862204431839919fe21bc4f888cf119612622f4d115180d126635792352266453c6b18872866308ec2a486f302a20cc44fe926b07860f042c28579140625fc4ff84ed0a22020c3be93c30932282c387901120da35ea24cc5d5247a10442e38f8914090cc60a8823b0a920e541cc83310af212642f4868f0ffe0ab41538aad17761444387845b0ea63a04859468f8af20e54440868519fe0a045388a7514b24a1c71146858eee34b46ac86d30c420dac55a88d7161517a64cb89a9138e1ddc140855310aa3e1c4e644998662218c43788e30931158e28887131d4605ac18c877d08a61a146e0455b90c621bc44d449982a20cc411d8399072a1c5c24c8ec50ab6264c2a987788ab70a042ad8d2d13161a3c4c0449990c621bc44b881109da0a7c91a86ad1346263c140849f02ba34b423b82c50c3e1a7a198c549072a054424c8a730ac62ac414085e9160e0cc44ca8b128bd30c7c7118ea302d6170c22184e11b0217a406f8e49162512660a882e907320e543bb885511ce23845308241132a2a52120c86310de225c3cb888119fe1abc91a91530ada44cc8a78873093209040f748e1850223842fd48e78732492c4cf828112c617ec5e989f0897b1abc25e48e392a22386196902a8df7067c0cc81ee84771a2437d854902a20eec1e183c105d208ec4708ed9144123861e183c104760eec19d904d111e212c4428cff111a1d5c443880d0dee078c7a18cc327be254414f88e70cb2369a11dd04d111e212c4428cff111a1d5c37b88e111c627fc661821127be254414f823b0cb2487237dc689218115d614086448ac70e644e4454982a244942a485750df623a438e8a090ac523a619d80f28ac7047c4318395110e2acc5679059255a395456a82350ac62b1237dc5750a92054489288e91cda020c1ca8fcf23d629141828c0714124494474857502a21bec2a48717010639b4394887b072a1e643ab8fcf148a154c11a8f4b130e15fc4768b10930f2c0491a48ed8afe4f7452648e98aea152489290c11dfe28222bac6890aea0cec4c3457591d205442ba8a010afe49aa2bac1510a9223a41ca8987065a21ec42b857511da21cc55586af1606265615687fe8aeb21ec3ab88570aea25441748a7d050217ea4c3d02b0a9123b66dd857f156229cc2a982811f0e2c4a2bac57f082e464480d85752156187c5438a611c9e2a52474c1510a9205fc4c3833b21820eec1e182e9209a23a40f18a2091d3223c425888d0eae221c1b488ed11d208424c3d0c107860f04500885913fd15260a891250a92047c4c38995078630b24cacc812181261e0a88717132a0f0c51a8399130a21644c349958e2e05442a4811f0732430443d803d033a1d5c2a9820b0d5e46448c3454982a24494904839507323cbc7a48859135105462a4815110b709643a39225010606c44a0896d0fff020c15f46698a1634d22a4c151023e1d1c2a4833b1e82096c1f888d3078e0f541ed83dd0cd213e43ff839913061d1c418901519e120c667290c10d5e3b023ffc4f90e8e3d0419d85df08ae184c2b4873512da216c82b454982a20e648e287ff106244943a3854913c22634440887b19fe1d5c4ca89f50e22478457b89bf19db294c4f44995a46a453c27385c319e115260a88399238a1ffc418811f218222043bb8cff1082356442a8c6912fe266c2a4871123c21dc44ca8a53133915264d18621229e15247264c69850242ac69684110da647a462d47ff906244940a8811f073247143ff8bf79cb643023ffc15110620e648e2811f218227149878989050217ec3ff8bd3865a234a418d12502a215ac0a6883120be0e64763800304b602c2418c25702a215ac1cc8553023e1ffe3bb885510621ffc4cb9369139920c64cc936913b11ffe20b91912156268a347c61f1c9d164615687b9049a50b22b5c5b70e8e1c4c45088310fd22d9c211814b0052045c2b585910bbe1a3a1b7cbf700923432079c2c31e3a03ca0a8c36f224a05445e887470fe21a4426b80831f2a0afc16188310ffd05461b7912517a209640a88f950ac7020c5bf91e720210dbe1b78d510ac518761e3832d27c9158e892920906de1d1c49d85b7072a0e6478889930502187460e436f86de1d1c2b18e0504b22f4c4fe8d8707da0f5c1ec808321012f4e2b182592056020c1968ed71eae3e149f684e71ee119a66af8dde8ac71d1c334825704b60cec3528f411da2078c2b183f08cd30dbc3179125241205341ca839913523d244c084170272495c5f7845b24fa1c3c6348f270d5a2fd49e788728ac737e46af455b8502024c60e436f8e8e0dbc12d833b0d4a301c7998f1d19d90dbe892836f0de619a412c8691010606c486185630ab6439c18d4669a4120e6412b877710aa0e544c9866913691dc63798f791f121ebc208877126450dbe8928bd302a248248ea836e97df1c5c1ca8bee86df0e647a4871b10c61ddc45388551efa44cc31090b72322)) (q (ReplayFast.packedGroup 6 0x4a82198c5bb1c2207620e9c68903a50c562438e8884af158c65d41d3872a0cc412b831513d625140ac8d8b0dd6074c731494586620c5412b8945134e27ac5078067130a056477f82851009261644b883b0eee356443188a70d4618e40ac8edd1b1604ac5fe8aa30a0a161c8178281130a297a4f5c94504ae0cc491589a70b0a15e476e89ac934f43044ff89a7141d2516198825711db1bcc2de87471d4d087644b883b0e521f9c3cc8863114e06dc69a8311074a341c0f6821d0796039212bc3950662095c4f588ed062a2b0c7978083128a0cec16a81e318de0a2c2c68d9b02ca3cd40d749459e5e2b0c18a91e310c621ec44b884510ae208441d894521560a042088f87143127ae18a825711da0cc4351904d110e221441a8cff134e43044b8926b140214244c286e925b9269e351833b05aa078c6378fa7051638e46db8481078e394c34d425791da0cc435185b9138e3cf44d3814d04ae0cc44f58545006a2dea4d3c7471a81095e19890c11eee095a476c9a714220e544768a0f15863cbc77f827f1a5a34bc31084111433404475448ed872a27f418a88971076208443d88570e521f5443188450732251459390ab0502161c2088f870a5623b2508c3950dee283c70f49a7866228141ca839913fa0cc439487d51eee27f44d589a7132626041a28281141704e41b54a058e8e16e4351833b1e7a3d0412d83f10db627ee6fc806b1abe3eba18ac31519320cc218ac331062a27ec1ca8331062a25fc24386f713fe2b0c28c91e3185e218c2e188a70e76453c35680071d5127fe37b91e31c3d27ee2d9848718461a8c8dc89c704b61b6c8df8dfb05c90c561ca833113f6121c4ac8a0f066216cc18a49fb941e27ea18ad0c11e5e2b0c18a8e4101063c5c0d749fba18227ec64c89ea93f716cc2ec917093d73ddc5f749cd9b1e33bc7e349cb8502343a4e4c2db1b6d074e16d81d2938f1aac2dc8f3d0dbe1b6c4ad498f98a2352a4c5c6ad000d261e35681b8930b38f40c1903892ff121c07085a10dce043a4b8c3c3078228124adc2d51e8e30347d3876892b3121c35185131dba10b43f58da304563b324a2c9fb14c2296c52f857f128a3fbc0ee8f7a91cf1bdc70f8d2f10c62a9c2c28305082226b464389b490db172430c461d945e4e4456e44958bf6225c196879712e20fc2198c331092a0e54039827f156228441e180b110da15fc2bc808315562ab4470807304fe2ac450883c310da218c1828ab486631a2424a83950162381452c91e3142201cc13f86f71c6621bc453861d06621b4c696461d8fe21a4427385c30d92187439f4331872a01cc13f83311df921967bc907720891256344886500e609fc1e18395073219146978d2d0eee104420b86d30c4235641b5812b11ce23b47c4854320ee14fc42787350e5e1b8c28b8959082216346f490451cbe359424a8c391ee23c424accad1154e2b1a476c9ab157e404456148e798b626ac55f90111f29238e12c86910106430a432c68900e60e541cc898111c621948f18a0f0d4a0a2c142833b05aa33ec7688d870e5e1daa432c39511c60e644c0807304fe35441748d2f1a5a2a9c2088621142a219450e48e3872a0e644c0807304fe284c20b86cd1a5e286470291e291c31bcc288906d27861c3c138877d005d235e5bf889f9eae443a439c477207121968088c868feb11dc162869c8e3b0a946bf4319863222822b1c35f1a59152644f904c899b105c29844bf8de6144c3e48bba897b1ab434b44998d5a4682221c62f1b7d0f4e2c7856e8663284409c8aaa860b229c43784bf246908ee1cc89ca82a30e544d340b1872a3e92039d125047601cc4748a0880e70c1438e807280fb047c76d407391d20c1408f8151224a08ec2a48525112e2f44408817f00fa020c05882c3065a0e545598acf14c6286c276849f012641042fd83f700e62ee2186c3c314990c1611d9125060a28242a48ed9144d0c16892823b060a054458886f70a92387c55383950b0a2c24559856313950c160a8912504760c14198833b218240ac1864331860a1bdc0a891250476471c70f886f061a40ac3ff832d055a2544875430d9f3e154c90443058dee0544892823b0a920f4c16f8e1f1102218c67f886f06620c34553830512b6256424c8b4287a71bdc0a89125047615248e38e1f10de229c18683310af20e54276923515aa158c5a143318dee387c1868b550d5e44cc8a7839510e60f1c2e18acf065a0f4c9c282a517762cda186d2f90b0a27d4276923484830e644d0423b84761c741204305810614443be830506760ae44328cf9015a0bec3968d86860b24c49288305180d0906198833b20560c3411d82410af21614198833b0a920e5446991a7135a1cd4794430d86620cec46b808305720a5425e830d078628bc1b18f50861b05442a48331067608ec46b8083057212f437b8295072a0c3455a8443161512f6198833b11ae020c1208549099a0eec1e184ed097a3b6451444cd82a20cc419d88d701060ae414a82410dee152444b884b061a13b43fa8d33054a2eec8db8df5042a0f1c26647f599f23ab2221cd33054a2eec8db430d8eee215444088411ff21fd47c3841108860d7c2368cbb0a0a14fc29d830d0e6a415a46bc23b0482161437b88d7130a27341e186af1ffa17d492148d7866208ec12085850a92235c76c898291af) (q (ReplayFast.packedGroup 6 0x387c3ac888706c61b446f741698b8202a4101833b13d61e0200dc1d30eda05a400d81c1249602c42c2839513260f0414088e68163492c0e981db209a2234447875710960e641ca80b1117e22ec10841c1a4960e6405886cd1e91006e0e9876d03a605a42a581d3049e006c5bf812b072a157c0bcc3c101ff0a04077c777242a34b200dc1d3049e006c07783e906720cfc30d817881df05a407781d3049e0f5c1ec80ff0b6a412c84581c704d2050c0178d9b05b643da07fc1d3049e413444392d314b1006e0b480ef03a6093c37b871f00360fa41f6832d067e1cb439780ff04d2050c0fc80af0b76080c0df81f71bca1ab4728401b82d203bc0e9824f07b205e42da908b038e050c00d41798dee1c7c44390c106ca2962077d04d110e0e54077416982d223b40bc41bd9f4206b20bcc1690382492c0bc85790b0a3b745cd41798382492c37b816903a6170438f888f109605e411a824704a23dec0de88071ba6034a0bcc1c10dee1c7c446875702d2074c5268179193208b41e383e90b760cb49dc90ee845b492c7e385c7037b0e54919417982d2074c0e086f70e3e22343ab8887106a1a8c11683e9065a0ce48ad86c90d5a139c13d84770902121c76e842d1bca27742f38a4d0d46170425d8179040215040da935b037a14146d9859b121a13bc919417982f208ca116c3c71f8e273476e89dc838305a495381d282d3074c3b681d30b8205a41278251048e070440384af01a507060e98169049e27fc1238251209a22343ab81c1046a08b416e854506563c1c171c62f13790b764ff85e713ba3404171422d83a605a412789ff048e0944826888d0eae07044438853046a08b41f282dd0822190485b861f1e0e222c6fd927d05c50b764ff823503a60b742f682e30a8a0cac78383e78c5e37ec93e432ba09a22343ab885d110e214c37b86211f0e42dc91a91650d5e19943318f1f1bc21fca171c9ff209a223c425817b13ba335c6c68cd119261afc1b9860324550b7635180dd09020bd413d422d84a21a8c3fb89fb07d507063518247065a0f9c6f2915b0fee12f20b4c1c1082205a44ff904d110e214c320861f045a41344468757139a0b941e386ad0f2108b6826888710a619241b38a5882d3074c2e08169045a09a60e1813d040108b60b4822d07d20f641eb81d3137607040fc86a30842261401789bd05b6005a116c339067e2dfc0b481d31376070409e81f9138208b453984211b5216ec16d83d91bf6409a116c16903a626ec09e81f9138207049ae84210b7507de446875722b505a60e981691376020c5bf813d03f20b8c063890d04da0afa0b4c1d313760704351808316fe04f40fb83e9065a0ce41168a73036205a41348de483ef26ec5bf813d03f21a8c6fc81f7095a1a7461287c283ef17048708203027a4d620e0c1d30b82070437b89ff0e3e22343ab81f705ba26e41f48563065a0cfc0df915b0d5a254216ec9ff0b820f1c1ec8d8f139a45943568f070c5e26f47d787ad1aad07de0e985c10d46070437b89ff0e3e22343ab81f707d20cb416e82010d92139c2588d13065a1bdc38f888d0eae33648ad42dd865a1bdc09589ff0e3e221c44687570d92139c6a98a5883ef07040e985c10d4618e41e381f705ba04ac95d8dd114c23e641ef872b064e0cac34c86e70dc20c8e75982ba85bb1bdc4ff871f139a29d20fbc32305ba384c95841c183a617044dd81c103ee4384100809f038606fc0fc89bd13820bd498c41f78382074c4dd85c10d4604f40fc89c105ea29f42dd8485097207dc1da84051fc929f60e989c98b820f5c1ec80df013e462217ac6a3090213649ff41c196fe074c4dd86a3027a07e40e083e9065a4d841168a7301064db44e4422da09a22343ab915b0d5a1f0c6d941c183a626ec351813d1bf236440e08a73010640440d88ebb045a35746d941c183a604f40fc8df91b220bd40e0812b0dee1c7c53aca59110d272604183391bca36744e44a73872a2b0a530cdb107d9296640d83950956391a22ac6a321b5101622a8404949b052495d4a2f8d4617040ec8d9d276a3512510c5c11ba210b45104a298de63ef437386e91ec607fc0a08f72944317045108200930b02044c24a21a6d6437a50cc33b24a928461288247067640d416780df090213d405c4a0f9bae300a4ffc3951e5d27ae70990349393115c23649c1a1de3ebc16d802e937b37ec4a849bb82864aea4dcc6370c6a00546d589b900a643824dcc6370c6a1ba435185c10766005434a84b8934f121c9834985813e0cfc89a49518d463ebc34b82d92345222e35185ed1c12473a25ec481097912be2e0848705ca3bac0e38c23095d201e37386a3090e30bc6d181f326b63f44866883f1d85034e351848705ca031c1928dfb10262f8400f85d701a616a4835903a83831a8c24382e5038237ec2eb47c3921a3f243ff41c18b82121c0e085a885af1a8c3f68ef3064a1a5c16b84d91bf61ae217ac23107be0c8c1958fae80db1a94931806d05ea1a7434c84df08150cce9898768833b1c5c445819c8017074c42980e7001626ec675841120f10c2e4dc89bd15c503be31c8a9f01cf0eec431400b93763cac4e040018c324f7c4a88f43053e171c2e680ef06160ccc6cb87c30002002c40380e708f63cfa4a2c88f109622343ab8887101a3d0c10845bb939236aa2b1c3b506b2) (ReplayFast.packedGroup 6 0x4a488042dd808e0cec61a80b7023e24ec3a38f4107ba0f6c1ea83c71062096c14581a10f29011e19d8046837b3b7403940f78b7e4b5c02082dc808f03dc46993d3008e0ab40de845b04c618c404093c91a5245020dec0f7016e4f4c0fb83dd01020cd20cec5110de64cc42418dbe81ef0cec07b81bd19fa02dc16f811f1062067435283010146198a0dec33b01ee01cc3558301014e02dc3c384c7089d03de07b80b70702006c145828503790e0608f80b701ee0b7c0ce828b050a198a07bc33b016e03dc3558381029a113c02c8d1b07d20fc49d983d507b61cbc1be86b901be02847d390ef0b1a4cc434a8f5c86fb0a2c83281d506fa16346cf851d11910df623e84211f990166355828b050a361469c86b900b23d04748872b06fa028408284bb096e0ffc4aa81711b810df669c8d850e261824742838b1b820e1c229837c80b334e46c286ab07ba09746a78fa7020a03f416090ef06fe0de42c6851d0252220c02c444f816e1f0a1c0c0f705160a1467d8d8a867b04147a240f78d4a02dc16f811f033a02dc1458285023e33ec1c0871301ee0fa41f883c70e5e0cf4428885719fe2234826871b089e170c39f433d8de60a2c13f86430fc6187c3bd41098de602045a49249021205c441f933081ef0a2c07b828b050a0bf45c58d850e2633ec379844f0c12350c69d8225010211d42d88e89067a1a54621438185160a1467d80b704fe0b7c08f83811a360fa41f883c70e5e14d48268887111e2224429884b0fc6052c08c905d13ba187229ac3990d1e320c75840f781ee02b21c0c28b050a33ec0cd8d391b0a1bcc1c080df0c1602043c24381819a0f74110821f1126140c1c3937b0b4e0acc2eb901918d902de70280b6866b1c441ed80df0d4a37a205bc33b27c60cec699808320560cd41428535016e1c4c0b592510fe63604615862a816f0cec81582850a6a020c16083351a66184c3228a19049e25a4054872b1f360e041bc8d75027a02da322c6ab09261bdc08f87ad0f5628ca309c33b20560a1429a8645049e184c4b44535810609f45dd86cd0a6920c61528dea900f015c331477f8e220ab435b92d70b1a265219ac2a9066a0b023b2ce231d4613848db9111044a4cac1598a4480db1a942df8145247e1dfc7aa843508461b9c28b8cfb00da1d9213ed2a704f91f8e13f828505164994324462b919a037a241c14b0ce90da69ac8483005d07de156871107d21ee412693f6831b1bcc289862b0f9220140c6419d833a4134443885303ed067638d819d04160e6435786210fc6232c4ea88cf082e0da42ea885f10de229c332915b229e44cc0c7c313031d1f8e10586af0c7213b41828ffd10a60d8c3f147f38106484a0fbc39921820d8c1b28f8703ee2762309c3d5078e047c30986f70e3e221467f888710a6387c073836315b6385489f461387aa020c08f836d15d206c41dd8c11057209fc34241e186761aac0f044c786761aac08f87f3098e078612d87470b7213ec7a083f10c2630a41ed85df03c11fce8268887111214be2978776898f0e6438b8a3504160f0c43184c7060a27523f7c3db01bd11fe23f80de8f871bdc08f8717007a1eb638f8887218214be1b1881b10a63e1c32188630da20f0c1b2852f14711eae1e1833b023e1ddc44088971ab221543f0879717162ba4424866704fe0d9c82b82fb011a0b140f78c511d7d199e3248f870c86161c31186250a5600fc096894b0839131e37c86210786454c696835f098d07860f08d4f18d5068606f86670bbe115c22791690dd60682322c11f0c8a38143a38f41078e0f543cac399130620c2322c07304fe047c38b87ab007a1e5432247ab80e609fc08f836d0d0a1e565c5811f0f2a288c1b281f68d0b19143428d2d1a5e188420b8b2d154e2c8a3cac3c31465015e051828b00f610d40a480568f2300a41a982a526a1198e61e87ee84fb020c91f8f55086a108c37386eb0a2e36842c682a504fa0ae448382f30cc51e1e6c58b1f02b118764298f870eee2e2c30e861921e114d6039828b050a0cec69991b707071e041c18cfb0ed50e0e19d86f31d2214d429c81af0f560e0c0b181fe8f030a2c142833b0f021cd43978e911b0e0fc47688d5f19f6311431a8405201d1e0667d853a8d9b16f421681590a76019c09f86e70dd6398c2c68b8e8d9300740e2813d24e5198e0a28dd48c071a8c90586030b751906351848508424ffa301c6a3084e12149ff459b8b82029489b45858b82029466f45638d4631ac34b8ef3013e204a2afc1c3077113be1368292897b43cc34b44af890a00ba1f2c2a705810b76142828b0f2a1632133c1c31b6508ce4d386e7095d07062da8e9704cd064e24284210c6a4a620b4c4fd1af9002e344800a816302a4351833b20ae40d4167801b085a3c5446e84851801006e05486a320ae17045088fb68017074c00d8ae50036064c925833b02d2070405885790b0a074c2df8395135a1e1c794800b060a3c1a0dec0671b4105a60e9801b142205a20c9c1d3049e064c0a28d2b037a3eb20c9c1d3049e006c119833b07d20f1c0bf839505ba29cc0418b7f1dfe3d5c0a1827f0b1a320c28d84531d5245cc0fc927d1a5247ec0c942dd872a0b741f2885915750f960e981db0d9a1bdc48a832b928a1c7a16ec395155607dc1b290c08467006c0e9822d849e05a20fbc6f7209a)))) (q (q (ReplayFast.packedGroup 6 0x11b20b3c42302cd06b631781ac86330c647518453005d113613c90b4883b04fc0a388050b1a367c5ce4381850a2e721afc3671a5d0b960a386f3084e14dc6cf880308a102ee2de80bb1ffd0aa661782e5018e368c743822b1025084618c8ea308ba2012105c56f1a3e47720ded2291ff22a7203bc51320b9011e57a8345074900fe1cc820b04221db40de80770552011c8ea871b023e225c3bb8821007e2674a0089990a1203bc298835f0c7a219a01fc87b10ae00fc08f8281245203bc6968f870a56187c72789d885530e640de821100ee082c14e80470eda475401f429d8b5e1db43a387130bb223e428c8e290c2e167c3a58f171d0a0aa4895403f90f6215c08f871706da4c3c4c48281245203bc6968f87007e14ac09686230c4a2f3c46288c10e9a107415687a50926024c762829d184108461cc821100ee011c08f83808423082c3a38047023e094c61a85a30f1a489419c83c707ba037c19a833109fe084219ac5db1a0624e20dec0770416011c3b68639037a10b43c38159009642b20dec1bd0b6e01cc028829300521e440a5912085bb1db42db85131ef231fc24142118cde3f1a105c21100ee011c38b82dd072e0f041408717007a047c0778d2d0ada187c727820a85bb01dc023811f0aca084403b8047023e0e6416e83351332267486083650a91098e140922925b203ba108c4890e3608442268077008e047c38b8399238a12ac3bc899d133e171c3bb924310aa1ab476e826300e6338c4d144ab87321bcc08f8281245203bc6968411025615b430f853f109e1b8c3758e5709560ab44f844ab855a3ad2244c21100ee011c08f856487034714860421180ee011c38b85bf04220e043bc851116ce14ec63f814100ee011c38b8779084624621c0c11f07820a049148fcb01dd08462268077008e047c1088381073226744cf85c721823f1c6a68fb1078e139c301438180ee11341c0821088eb376c2214381823e41344428825110e214c37b839905023b741c08f8713ba1b8c37386eb1f8e44741e382ad0f06278a108c11f08ea4134446888f0eae212c0ed8077008e047c1cc899f117222dc1088996889b144c2d88c7f1ef201dc0238639089a120e3d780290526120a228c2ad239911362268f7900ee011c38b8c991d26114415b877888a33e24208811f245111364ac8077008e047c31c82dd00e609fc48591f90dea0a4c014814b1a22343216ec077008e047c97990c107823ec215bc14102921c4c97985130b621bcc78c891903f237942478e41007607c475c416b8bde114485c416794ba00ba05bcdbb15f901de03b80b71aa209643a3844d02ce16e41f88073056e0b720b3c2590e8e185c7ba84d702ce05ac18f8a451226057a226c077016e354412c87470b5e185c7ba85db0bba37949f283db09fe244c1e5c07305bb227c76b41d9984a13fa0b3c25923b217c4735816723d9038e4c78fc6816f01dc02380b701c60b740ec871302d60c7c6c092511262020c12492a324ba037c61593ed08ae40a403941d985ba0764041830723790b7608f836d042a325451981d9078a0a048f08685245210440c642158e2605ac18f8bf31b02178c7e041d993fa047c1b68c9514662ba4041828111021ca443d80ef1a5a1f843ea88570256187c42481af0366059c12a81ad0cce124c34241ad8e220ab487640e3816e01dc08f904d110e2224023924d23c214ba05bc077008e18e416e81d9016e0f548de9161060e0e1c15282b31cd201ca05bc639008e0b7403b81ad03b227f410a85e710c622044538833016e0ba45478a6b14a62a1a05bc17f0af238845018a69150a11348588083036e34d47b583cb079a0c1c5ea85050996038c6c580b71829085608f82811a5e03bc6968411025615b430f86d10a7e150c37186eb0e5e361c10a82e9010606bc2448b4b15e6294c59f42158a7e1bac3718579010606bc2448aed042a2ce469a8a4089130ab470b8f711d3e19e20ecc63903b211f2241cc9900e511f67bc813f0a2616c463f8f891f863a2473582a51b490c1e8b081b1060e06ba0d6c639008e0b7403b847d023e41344438835035a46f40da833521820f0c93589711c56280a23ec639008e01dc23e447fa3f213ba23ec1ad03b33e7464c82db00e647e414941ad823e493203bc76d0c66093c02381d908fa1c4c0b58319063e484c0d68d8100ee057c09e832107ba00bc24492a288fb093c08f8c9501060f0414081b3025603ba0ecc7f3023e4134443881b10a618cc02390c103b211d423e836306ca413a23eca7913be299c53d850b06a2455a23ac11f0669076608f90c1008e4bcc19a8a6707760d9443c8a688187051474a8e691ef200a40a28675049e26ec2df820101860a9473581d9126a3e72227c4fb0b721a8c25890ad08ee023468c8db503dd06f63f49009029600a414981bc864b1c44317879106490e0642984ab1c7e42aa19ac3c10ae90c661a9871c85bb3b746958713063201cc485876485331ab4792418d8d46121c6a984f50bae1b9c6d18c2f04563b0a094c6f30a26063409491970f922012094c6f30a26063414c83511f5102de72f8072808f1a9402387471e820f741ed825b01be02dc3888de8816f011c19d8c35016e24ec0a6825b0e8e3d041ee83db01be0f5441882dd00e60aec18085b91a1611fc27f848106fe0de405381d51c5a) (ReplayFast.packedGroup 6 0xf848248ee2849b00ec1d2824d048e293406c80db0de641fc19d845f0d7243bc2dd86a308ea243489d86e1145111d65e18d8a88bf0ab48f08bc308e909361d28edd074a093435180b1085a17a40cb838726f63d8c20285bb2275102e24093fe849b1bcc38882ad0c5e1ee45e1824d004a3d8c2138918874b00ec2df807702e20e9406c80db20fe3a3419d872d081606fc8de440b8d7209ec205849108ba00b40158d30874b00ec22f819107d20e9402b85e9070e0a9433145e98b7e05dc01385170a790e962df8077074a46f47b381f1032e14f21d2c3a5044e15b69bd913a88bf379422f91bd1ece065c9bd845d056e16ea22fcde506760e941528227032e4dec15b8da108bb052421a8be8856f122c21192a8844f16fc1138177004e145c15b43a58b7e0e1c5e18227004e0ade9488be880ef1c4415691e10f7209341138077019a091c83f8203070a3b8203bc62f02ee011c0c883e904a237ec3408f24808f18bc19f8de51bf6117a01dc03b07ba0f6c28986f30b7e18e44318881114e1f8402380770e263c6430d82791d761e3439682b723e633a48fc81c51c4d0ade2df82b716cd01de1ee83db25e616fc03b845d038a07e41d2856d0d4a005c16981c11d9e389a2b6c45d0b7e0f7403b81c503f20f6c2f4848d091e037c01782a50ad917a62df83dd00ee1fac25e872d07e207c47bc456d8f1a0204396856c874b0f741e385130de60cec1f08de5091a1fac2e18ecf0d3e24140b5c6f50e7d011e1ee83c725e61c44156862f223a0d042a985bf00ee17a40da86ad008e0e949228aee8077144c31c816b090e3d8c993803b08a905ae0b5907f06763a4a0b5c5bf02e216fc2288077070e4dec22e81c502d500ee28985bf0de61c4415685910f921ee41268f191bca00ec0c883e92376094474282cf1cb1182e15691cd17fe1ee219ac7470669180e12889848bd30ab498086e7123a167e7b3905c8b230ab438887b90b222f0c7b385a689ef1a8c068848109ee2eda29bc6a30e8e30d474687f70672379427f84810ac624e219acc351d1a0ce419a8de488ab115429b82a8881f10c40528fd084f30d4c152827104f2293a202c6a3080a1214207457596a62bc454886210cc105ae152802f0382108c0b5456d802e11fc15c445d8292446a213c62f08ba1214213403b8aca1cb4306862f23c20ab438886f30076242c15b848f0572343402484428acb1e341f583db0c3515263b6856a88ab115429bcda3038a07e2213c427081d11467b3924102cd05c6288924918fe108c6e081711231019e0338da1087605242a14355855a1c4400e807b086a4d4415f86eb23e904be1aa811708a104a6094812f0a6b09643b680830a5f235c42d44fd8a6246ac28392ca86bb34bc3bb836710aa207457f412f825204bc6bb84b704220d745c5803f098e0f041b28a9d152e2a34236c6af10310d766bb803f08da0d8c1dd835d15f62bbc283892489970eec1e18a2a88db0eec573431f87820eec5374295966a11f4541412f8252084425b8d77007e0c7c0978b4116b21a0c283870304ad04be01f817f06da0e6c3ec8d77025e020c19d803f02fe0db41cd87db0f3e11b4341888110821884696827f05720a5435793050cc911b60bf8b47225a427c283896523263adc71b80f1041e08f218fc03f166a2c947c88b2e8423020c18f87f324a224c41248255042a497406f93ed08ae45dc6a1846c825f00fc0978f9d058a084454b8b5908fb1a0c20dc281214d0846263841b0c421a0c3bb8d2d103a084220dcb47153a4c0c896909f0dfe343c92186bf1c6d04be3bb8855025e2a5c9b48b58825f1ddc40e87290faa131c108847d082a106c097863b260a477c7b6858715dd04be3bb885501de190c7c3812f0c4a12744bd874c898f2cd45928b2f150618843419293050237c432144b781060ab49e98e6b067e06b2255c24f1375120e73a880088fb3fa489684478c423a9200cc019073510763578ffc84af188412b421185020d9c10843199be233aa178cd2d06ce35ca172c2810435068e43d877710ae207467581a284233db454641a3a2f22cd2094cd510251059e2d880768253120c31981290d9a2ff420e86a50106108c20287810bd104a62418633007e059c35185bd027e051c0948edd0106362c2168b4921d21b8c37582a509ea13f41c48e6b0fdd04a6351813f028e35dc37991e104220b9409484471bb602ec58e88811b3e110c23b8cff1066385c2828593078e4cd45a641678c66120c0a38d77007e2ff409f84ab01060c6423e8b1d060e46f4178816705820a9489d87350ed5059e0418307237a2ff409f81471aee1bcc0b387352276068c1f0922c85e3145429b8eae8347020c18391bd17fa04fc0a38d7717860e1c0d1816704171cbc1f64167888e020c5a4853b005a10440b3827f05e2082a23ecbbb08fa00b46de44ab97fa22a2244d3d306720f8447b84592791120e0ac863309060cec352808324a206cc0d782551e6612241c1c28b0705122619d8c0705721f1c1bf8e910a85120e6bb8633007e020c7bc8307036646f41248255083e111c0d68f79010606bc0b192510c722c74241827f09120a4c0fc802d04da082c2088543071e2fc2105c87b10ae191c365820b2026490a244c083004201547574483835a3de473e81f902ce150c83b8735071e175c34b87b509b2)) (q (ReplayFast.packedGroup 6 0x3ce2a9833b113a05ac13f80f282e71464389817306a20f547ce91bd05b20e2c0e681771e32037c6f287c101fa04141f5872b20aa1a542d2856108e505ce44e85190e2605cc2d98487185e059c0eb824305ed05ce2a9816d82d64c0c34182e50839059e6d18c2f1e2e08ac61f838a80f3003c0948047007e35dc2a98079113a1c4c38c816702d609fc474416b81de44c498584171a79059e44b8821052a438c0af80d38d0640f203cc55301a61c4c38c814d032601e419d82271fda0fa468d872f07b607546ce816701be40ec1be82bb014e0dfc1bc92fb005d059e050943e80f31a8c44e8863114e059c1e383db1fa61ab403c41678d4622741f487c1067201e435c84d909be036c0bb8bb682bf225c41080ef0aea4014084c281072d034e2a98d391b0a1a8c44e87130e32053435c90ef00f20cec02c82c305f60e847dc8c071d0a029c6e04079852a09ec44b877708ee20ec6ac8079229227b45488281095101de2848872808f01dc0af8129001e16d402380d302ce1c44156862f0b2219e41ee81091bf5059e0948d77007e218c453877710aa00f40d1910912c60d9c140928b1aee0fa40b3833b1519034e094800f1aee057c03b92f3007e00f400d8487064a063420881a2808f04a40078d7702be01dc01f803d0c7208d4123825101a6225c3bb81ad10422154023879d0346427c8b18963255a0d9c58290011619034e128824725e616d4508848701a60c9420786e708a9057e01f8129001e35dc44e814d007a057c62a816b1a6e3f820b5c9db165e08dc51d41679aee00f41f48591067634dc263415f825234e46c2800f1aee00f40a6803f113a2de40cd8c7302be1c44156862f25ae395c6cf807b27a612241f087b882bf1ae43a4909e80ef003c0948d77007a00fc0b385e7163a05ac657816d02e6057c1ee8e8d0e5e01da0b9c863114e00f40d1914f221105b68f885c1112e2084415883b02da276c59281890dfe15520b6c595213206544f6416b82ce091c11a8d77007a2c740af804682cf35dc01e812f829a22742f38b1d18e500ee8d98962801f35dc007402b847e19d2013c7110b7a1e442168355169204bc6274025a5ae1c443c8835519f600bc097853c801f04a401f803b004e16f43518c99004a0f548de91e122c2003c9bd8697085a175c26c84b0804b00941ee85bd005610b419d8d1b0442065c29d404790c6408c453914f16b100ae01583dd0d4616f4216804722761b9c29d4079952e0a04604404781b201e45e18387211a15040b6847880570f741568474804b326401283c7008e3b746f98b1d0055011e3178711055a44743758d8a804b1a8c2de802506760fa46c28d3904ba353c19e4025804a326435185bd085a3b7458e8166804b1a8c2de86f30e220ab431787b9004a011c0ce83e90876361469c825d1a9e041425d4057878e1a8c75d827b1f7209fc159836e804f00ec0948057004e036c1ee816b237a47848b0821f26f6003c912872d0bad05ae0b583dd01b6036435c81730d4a0cec7488d1b0442065c9bd86972032124411f854082e7036c06c86b907ba05cc396873507da08840cb838726f60a944868fbd12121a7a0b9c6b904f612440168635211905ae1ee86f30e220ab431787b917860e240b987c903ee0cec9af912725ae15bc221869d0e6a0d52013c057007604a401f802706a20f548de916106464dec4ae800f0716218c58e86970dea229c665402780ae00ec094803f02d6093401385110e261bcc1c0833b24ba4a8c1bd837f03fe0a2c03d82b88703144438986f311464974951837b1d9607fc31a8c7f00f610d439a838f0d363aec8898b82849b154c013416b807e04a401d8057004e05dc0b8402782be2c7401383c710c6229c015d3050e7d009e0af877710aa05ac352833b044e05dc1f48d851a72353c603827f05162d2467d802b0922175c30f937b0c8e009c901416b963a057c191816b02ef1cbc1268e9082cf059c89d8bc3070e009c2a0416b82ce44ec5e1838702ee009c014913d0a81059e43188a70eee2154373861f26f6009c2a084110c8e453c981415f835a0426040833f27a5015e01d81290212015c0e691bc80af0f7402b85b11dbe05c41ee80db08c211440b38d1b02be4a720b3c19b24d1042631c81290076015c28985b10de605ac1ea83db02ce1c4c78c82791bca037c44b8777102221541c086a51c8a49243b88e8918fe104458b8477094204221c0c63912160204161416782ce22bc7bc436f977e42ba0b5c129007616c401f81710c72015c2d8816b06a23e748de8f47039e0b6c23f8f6706462d249bd807b086a0dbc2468f2321910dbe25e87ea82d7015c2d88167112e1ddc0da88af0f2e21546868411064605ac19d88e907d209fc3f182350c8e4e040f4862106a704c44fc43238e5a0644126ce6507d905ae228856d070d015e28986f30e220ab48f0862f0f923b7c22191f9057e1bcc1b7403b825200fc01d824d00ae0f541ed83dd0de616fc3518e45144210b40a08a2e80af00fc09486f300ae1c4c28882790645015e01d824d07aa0f741e38b1d074a015c152816b06471174331416b99f6052421a8cb480af218c453816b00ae198c113c353070105ae31c82270f5205ac22e86f306450e962df86f306760cfc1f083a526d64d6408c845d24b1117e2df814919b62fa21d2c33b067e) (q (ReplayFast.packedGroup 6 0x3c5a280c300f227dc8948881166633fc2db80250eda2d6c8a785c30b9e2f145a841118eaa107c0cc40d984fe0b1468740c381863b9409780c301b23c0c6bb8163023e07540888881218233fc01e8433229e3e244ee4111a6aa0f0c0888a06818704bc06c800f073227bc108812f001e03641cc89ef15260f0400784b716aa1abc37c8083023e43049218e6d0b862cdc0618f89124210d42118dbc83471bdc2e488792152352a097c2151dca0854781812e822346f40888f9c825f03641cc8215023e04bc1e081a30dee430443190f9060a2c8c1b08eb48347047c553412f8dee047c120899b151604bc35792db1b1a1c7c710888d0eae0a7c0d142418dee047c1b685790b921c7c7e38d8d1a96353444383170cb203c486080e70786491a11dd0c110c60c1210ac0d91aee08541088553001e090408f86f707320f044fa90f913ae3b742ad81bc842b036408f800f042a12dc11d83c121fa387c4318aa7060a2d0a11dca8918a62a6210ac0d9023e003c1cc89a113c20f0455340d99aee08ec0078b571dca08ec6bb800f01b22d5a108c9310422092410a91b6847735dc11d8ee50aa6003c54d83c116b646343578257248614b47fa4257801e2a6c1e089f702e3003c5ad86af231a490c7fa88630b86171c1e3886f16a214646178b1909da1b1c19683e91d2208d40b8911f21ad0936846913b26c20b0211fc711211e0ab43138e56847708ec6bb80d981b2058e0b18711132a4b5c15686b71df1058e0418927224a18a43508437084a0a1c77c8163047e46f46de81c3060d08fe89d8ee9211904be1b0914325ae0a5c31382871cf1036638586f1124e449431486a1086e10942178287053604bc06c8711055a1f72097c03d237a36f40e1812e81b344ec89e908d187603641ed83391d22167c1c3423b9aee003c54d83c1168a08fc25b823a847f003c54d83c1168a17244fb857b204a2c640b58a550b8208fc121d129166508fe0078b45004a08ee7c88b5a82cf0f1c0b342218c52005a10fc39913d227d47bd8c5113cd038e59b80e283af075c316923083af10a44028cc683ab0e644f841bd84762c620d6c5c90339068e53884290c52449415485211df106762fe896f229d066e26d87b48333441c0d94197966a04e452b418d825605620c2c3c3242105de5418139141905ce23b8d1882db0a041e084a882d70f0c9114133882e0d72036d2a700d904260848365108d04a61b1803e8213172437f91931f1e37da079c00317da0b9c63040478c6a070c0fc858d01460a8201fc6831f0e1abc6418f5110a2214c1898cff10de453c36186c50b9a257a007c00f007e011c3a38d7700f20cec7a08c3507aa132a03cc3c3063e0f542d19210808f011c19d803f001e2e2c6bb84cb20fe0d8c1dd8079078e320c57d8763035901e601f8047171635dc00783bb15ea0d8c19d84cb20fe04a41f48251035a02c457d8adf0d063e1c3578900808f003c6bb803f07860c7c8f091bd036a00fc1e08363152e283454e92f312c61abc548882d10a1003e0078747008e094c3c68e8d244a3fb429b83350661011e6bb800f025200fc023807912762272069c1b721a501e601f800f1aee011c3a3833b2306096c7a083d51fda08d41e3807904fe102464181ad15f501e6352833b180e0bec04682c51da6455451540598d4a01642c3827f06020bec04682c503de3d3c75f40598f961f4c3f087971d7e07bc162808d1cb1011e6bb803f0252003c023812b113a40242db8025113a04ac62d8411037a454c1a99380808f35dc01f800f0e8e04a4069805923c21ddc6ac804700f2154c3bb8d59112e208427e863f0b0e270c515813315dd01e601f87771ab2011c094836d0aa601e202cc12901a635dc0078747007e0db402c83d5237a0fac0af810901e64c2a0afc713053a1c62084c3510252053401f836d1d3a3d9c15882b5189a317c0c2828101e6266202cc03f001e35dc06981290e8e0db444b87770f2e356402380f3053a04249c08059212e0a040b591310b0e1044293844f15e1042607785752606142437e825681e701e402c8683179d01e60778281065e01e2069c00f025216dc2a480250252003c2a48d770e8e00fc069835107aa3e7416c92251d3a335412582b5228d034e3bb8d5901a6425c14085870d062bea069c77710aa35640de8c690822034c7c48a9081a728345378a53151901e669b84b480af161c573404795ce379c541400f808e1c4c0078129007e015c03c85190b6a183478c8de50aca1cb4395874504f2034c3bb88630aa6215445380f3034644244b1827f06ce47cc0b640d3a5e6006c6d18ddb081e3f5203cc047001e04a401f8d7700f21ddc4318855114e154c07981a301a623bc88440f3a07a33ac8a791630bea1a0c20e40d390c6229c44b88210346438c884916324422ca203cc00f008e35dc01f8129112e212c2a9807901a6276c5948b2f032a06647bd40d3a42e1a0c90b862106be14ac29482f080f3003c02380571aee00fc094801b00f2034c20881a3021244c2069d1bd037e3e7416d82d907aa17043518193002a462203cc29502be034c02cc7771ab2225c41081a30c7e457a02bc047001e04a401f863900f235dc0b9817701e60f741ed833b171614640a68713090e41946d180df1e2e30fc7dc860b071a016402b417782e62e2c28c871302ce) (ReplayFast.packedGroup 6 0x286289851915822b242e485731002120c456841110963d7c6a94019890e16cc096862f018e006413680a10b4a1b7437186eb0a4230ec20191a4814304b4243801904fe18bc06382c5000e1ab435188b30bba06646fd9151114e023405087b720662992096c1db03ee1b9c0968c2e83ef16cc3518309237d04b624386a3097a1b6c8dc40198032271c502401994ca0f14351892d125207dc85d8ad70502084469680ef0c4618940988137025a0062108c5b90d8213ec5c38f3c83ef0f1435181db0c5e21ec44b87770f761d5c4108d5921762b5c140817105de0b1404686990d5a1b1c2738d23082210b47bb8ac1113a46aa0f0ce2f0dd203820eac5b50d46121c4d38eeb18461b7437386070ac506f67648c271f9106b61e1887a834710bc274862922ce1a9c2eb8ec90e86034427a82f50966013486541a185023bb208fc747023d06662e185d925fe1cea0b8c3c11395047e378811e82d71ab43578b6515b1059e27d8f4482c71ca43cc816b10fe48620aac45b0e1e1622097cf2f136d047e3538d0882070cec1468cfc81ef4e9c4d240e38052007414940d58b7e3da2061c76d007902c6681901c804f0f8401340598d5218b41448652804f3bc476840258b8e35bc802400f99322eec289801f04e21132000c02500022b940138001004a1d1c19d918304b60fac1ed88b1001e016403982850516068202cc02503c2009a007c0270002009470285490e42227419d874707d60f5426583f1046a0f1c0078a5500b22be2000c0251162009c10880b1001e1c5c0cc80c3037a009408f802705be089c5c5855301aa289c0ed8001100e3202000c4ed0dee1c7c6a68887111a223c2e5800081ab430411d8f2c800320343ab884b0001030e012833b004e030c76e801a8187003c38b86f70332047c76e85531cc2417c6408759209a14144438885111e206c67f884b0a662fec10f40b1804e3b946bb8025004e003c10889f716ae2e2c57c83bb0aa605c2013c02501622d3c01340b1804e00947028d77018602c401380250efe003c06a8b45167a2c245a18e6d1b91035600780d516ae2cac08f8e6d0205035600791450106038c19d80d481c739b42b98b3281ab172400780d512d20f1c9ce89651601035600780f701aa2cc408f80e28187009c012827d0162009c012808306760b0c0418285070502c601380251c0a009401380c3016103de06a86af023e48ba058c027004a1b343bf8d770676003c0588b45164228fc08f8e6d07864722058c00f016239b406a40b18dfe003c05880d481c7141c0d185c902a902c6007811f0e3e221467f86ab171602c418489cd0dce1b840b340d596ae29545998b5b027211b2061c5c101521aac19d824f12d212ac82b8f9b04060f54142813d06d102c659b80e3025d009e01288b1004e1c9c012800f0e8e0cec7a08c3507aa289c49d905f01862d1412189f6804f00944588027004a003c6bb833b0162066407b80d51f3e058c5a240f7867641fc38892d727a6234c0fb87910b1a02041ed80f71d163ce206ac00f01aa047c58b8b4516b613b40d640d581aa08d41f483c703aa381c51b41d5a31a2c645a28b5b09da172491d419993de0e645ab40d581aa28dc82685c9111e21840de40d596322d6c35780d482c715ec6bb89f6804f00940138d7702c60a344744163801e058c5ab8b4514aa27dc2e4857b02d5058e007811f1f3e28dc826888f10964304186886d1459009e012800f004e35dc01e876120be030c5ab8b4514aa27dc6b691388187003c08f8a3710f23982013c0250676003c3b08d77004e030c08f8f9f209a22144478cff109625647cf89dd043e04be8a78b5481872d5c5a28a5513ee2d6c6c1896f2525015e2db8ee719f610ac29d40258186015c0128d5104b21db47bb80830795015e061874700ae04bc1298e8d0f1a0cd49128330825f030c0cc829d004a015c10a80c3033207542d781630e8e01cc0978287023e1c5c31486a1124e44ec846824d0822309c234846508ee33742e1821d065e27140b08399131108760a68c7519ce33047dd8444842b030c01280570332097c0eac0731cbe047c0078a090dee0b74730814d20be000c70f85831d8d0666012805701860664772802500ae01cc0618199050e1d1c09781630c521a8489e8926833301cc72f8747023e003c50490c1033215ac730814d20be160c76380028333003c51b812f15d615f4676898c80af030c0cc8335128e0664061829d001e282401281d51cc2417c72d839900ad0756012819905ba030a0ccc94703aa0094061876d001e1bdc292811f0be6282482f8199218228dc2c1871311a223544c689e90e3214244df8345043907564a380250186003c730876d001e06642a48a368333003c5048747023e15145fb815f89f616e46788c2909ee17c2072d06301bd01e62db919e80af34dc4f04025804a3b94061802503321c8403c85f3001e295402b8b3302be0a7457c8b51036e142409c8a9b12ee25e468b8fd918e2315c18885d10ba60b1c0cf80e483331d1c1298c350f1a3a3491283391bca0cd42ef833109fe24e202bcd510a910096061802504be14d412f920500ad058e378823e80af35dc03c87471aee249c892841104fe015c097d1bd07aa3d9c8444057912e208439487d5113a46ac02b40258186009412c876d0106354429740259aee))))) (q (q (q (ReplayFast.packedGroup 6 0x41cc8a1e8333010c0cc42ff85164b9c56b404f851a013a0d3c5c30a01048e0d38e9b1bb2048c8b940a381460bf217bc725165e00041ca8aba85e3088c85240e989c61364235405b80b636542ac403980b603a46ca803885cf392c2f342dd976241c201cc0390ab10ae6041803c854b1a0c34389f6854305340a5811d0a7509c65bd8736831b121c0de407998764cdc017400380f22bec001818d04e20a7e7a382d52742168463783b709be183c3c54271800601e457d818d032e088635282d52742168426f81f3a17a183c7684197831a01e457d8003032e0b3419b83b7044207cc9e54221831a000c0cb833707d1065e0c6807915f6065c00141b78d5636742c28fc4832f1a947a382d50dd2005a0c6c07915f6000c1eb818d16b61aa416a8220831b01e457d83d700061a9416a82a1002e1b9c30f86e90c6e18d41dc804700022b641a18a5707861ca475287d508220e4c1b589f9188a065a03cc29f077601e45a9800300022b640198e0516b101e603c8b3500022b641dd8e0d110101e60c685b50776000456c87290fce01e4707812b242e06d471240798776000456c834b00f2000a0c6c3bb0a4a000456c834b0006065c39480798faa1f9c1b582a5074500ce38083c92435000e00182b914ae00cc5ac8a9d078a000456c80791636024c2768343072627e40c68b5b260606dc1b5812b207e020c2088ebc836f2a7415c8a57078a1f3a0c6c00115b20e4c4fc800308661bcc1b080830a220494328906d04e2311203cc0030572295c0008ad900f22d6c1a19303153a0f143bb81119ab206341b540798006000456c839303ae27e2001c2b9032e000456c834314ae2a741e282ff16b6000c3bb8d5919720daa001c2b900022a7452b8b1b0126065c56c8343166a0f143bb8729072635643cc89f906d64f74088827f046a020c0018f5723a500ce16e8b5b26062a740008ad906861d1c15c8a57078a00cc58d82f700f22d4c2c582f080f30ae454e8a57078a000456c834305ba2d6c981803316360bdc2db807915f60e4c4fc82e70d222d1c2e18668806701e457d82dd16b64c0c0008ad906862a7415c8a57078a0c1c1848b53036e06341b580330fa6142c3cb8e35168d0c26183807905720c52019c36b0f961f4c41987970b3207b40198477011a402a183c2dd16b60bfe9818a9d00022b641a182b914ae0f1417f407985ba2d6c9818a9d00022b641a187470572295c1e28079163632dc17fc1971df901e616e8b5b26062a740008ad906860ae452b83c505ee01e40988d5113f101e615c8a9d14ae0f140008ad906860b745ad930305ee024c3a3836b0fa21f4c3dd8797129207b40f782c5036a08d41db83d707b201e217bc493166a065c884836b23621f4c32388210f450bc61c98f9513f10b7635082dd16a62a7415c8a570de20f140008ad91e7a16dc59a819705df1ddc28483431ab2207496a836b22ba4dd2173c2b914ae06dc54e83c500022b6453f85c307924d3c45287e5166a1e5c71a429f80020a7c56c42dd80022b642d782dd0b5e1a8431482b905ce13dc86842e780022a7415c86f10d4218a452b8b1b0166024c9cf81970006421c60f42dd8bb229fc14f42b98eda0b7459a8a9d07820ae45ac800115b20b9c5ad86a10c520e4c4fc889710761c040c18b530b6a1b2414d41838b8e45240c1924285cf0b7459a8a9d07820ae40008ad9260644247f4903d049e1f3c1e082e586864b4c1b542dd8572000456c854b053d0b5e35688c307450b1e3b485ba85732a741e08b5900022b6438082b911022bec67f823316a64e342e383c724861ab487785bb09560a7a15cc7010aee0f2490d8df7168e2d4c2e1848726750aa60498494854b0b14150c27f06763ab214fc39313f10a7667c8016852b287c09c8ac0852709fc11a87990faa0dac0008343240e0872145c00124110a262e48e03100109f611b860481e703cc88241e5803e0792132c2650672093c041933f1a3909ee0748e7e84cb099413cc4e123b90996041824f267e379212ecd0308ae11ca12bc25101bd094e0a48cfa849b15541b98e1484871abc3808cff108244cc1b890fa848308c46ae423f8c5210f416a8ccf1b36256a113c50b0b9e3c02027c6a90c5222d416a84e905fe031c027421f946645aa10eca1f14ca476c55b412f825e3cbc560858115a507de1e4830b17ae07da10ac4d114c908468b78b0483ef0f244e141d9872a26020d1c72d04c90666103820302323d6a0c5c001001505ae3798f63088504b658e800b166d02863b483b48033031400c8a1f0142121c351931520a61b6c2ee85db03b2158a050c0c50032287c1198aa9031629941de8ad7050205ac569812d082202847858ea5185e229c3658c16831705ac569812d0822031400c8a1f15ae121c35180b909ce062c56c88b301424c9c6ce412d818a006450f8933090e3c541198ad31fa2027c0528d5302d6028499384550c5e0b5a062c4870345006656b801915a6121c0ed816b014206646d18c2f018a170c208812d19d60b147098ad90c5e001c154870f03ee0b5416d83b1039e493c53287fd05022b049f688f316e507de6d181b518e22aa20ccc85710aa21ec38683bf14ca25fc554412d9d923bcc56b862f15b20c648a740c59b4630bc11585c3090e1a8c3e680c51aa63f4456b84e701f6037c4598be315b1) (ReplayFast.packedGroup 6 0x1c941df8307127e3e44431857714a6000c4228ab7161e360c4e780dd097e2c12183c307154d0c961df8f90864715ec475431984924db2031cf1d0096018a18ac72502a10c4e0de912482a3270c000815086231ab418542a18542150a186c5c725110c2e1e4926c856f145415b40678b7e019a04ec09d01a907560ea8232839700a40e540cb8052032a006c6b500190c260bf806a8157012c05543078af2395214fc9d324fd088614f8220859b0cec345828d18f90aa687f91fe82c305743fa816085271094821428b8de61444213844284fb4c4c39a8ce882bf10b476e84fb121e057c0d185131b26370c7eb427184e21c9457a427180020e54552425f879e1b1212ed18f1485096e44e81d320bd092e0008bc8843b037c6ce8081197d085e13f828118f62d42107c0011599055e0ab8b4082c7058c53241b786d600041a189b6833f35bc8cd4195827246d20bcc9cf213a26420bac3d907dd05b63b483b282c70a0456b41318dbe0ee2094c2cd036d048615387fe8223384c17e40f188b61c3c6528fb481cf116c387857121ba38743738cb081cb1ab4872406b872601aa06ac06b00a21c941c98001249627ca035c051000201ac06a83990e4a2b4a06ac725013b035406c806b0002035404e80030dfa2b5c496892901ca299419d86af0d0604a48a68f9124863ff47fa80e706ce2b242e385f5078e0c1c5668e9102c5039e341914d1ffa09fc2768cfd156d039600080d515ae027400182810782453204ec0d500022b5c035805101ca039c532809d060e08dc1e18fb301e1039e317800105020f040b688630e522b0442287d501e206540cf836b02f20d04367894d0ffa1724564409d80020cec1f483c701ce2aa41ec8c03013a0422073c3bb01ce1ca442287d50fce03c475f8195058a161c13f8eac81cb00040358051046a039455483bb01ce2114078c001022215ec0788ac882234ab47bd8ab70033006456640f18c5e00040978fb50ffa14440908e6681cb08d406a800115ae01ac0788251048e04245e483c102da18bc4de8ac101ca13b49568d6b0af6170c3a98ac8821337ec0dc40f1846a03540008ad700d60c1c09883c30e521e640f7808d01e20cec60140f180020c1c1e18863108a360c56487290f3204c45e4821d02da3b7456040d98002002c90440d5928e01ac02880010e4a039406c8399240e2f241e084ed112e1e5c42580d5060e024c37d827c81ab0004078857b025e035456440f189da000486b9025046a170c2e38eb90caa2b3206cc00100d61c944a3833b065a03941cc8bc9078213b443d87570d8e1ab489280d9108503960008399156d023e208892680d7000404789b7001626cc385806a811f00040358723135a01444d886111ace1c2439786e3136a14ec9498411114e214c6758b99136501ae00088bf00a226c44d5806b011e26dc6b489ad01bb1bfc2e485070ae6464c69b8cc5112e490c6fb820f01e220ac262831727e61552047c06b000226ac02889b10afe002c4d986f1011e4494493828d0d42104421791e5135e42444c0814d1e2240c4536408f80021bdc00589b30e5a0a6c00e92010de201444d889ab0afe01ac4318e1f27b61a1c4a689ad0c5226d42e1845b0a3a32c438781210ae101ae000806b1366023c00589b6811f00044d58051136235a44d685730e8a0422035c001078222c44c94051800201ac06e80510e4e26da028c0dd00d61db4028872713210146393805101ba01ac4e785b90e8e1db404786ab1e820cec1e3870112760f0c44e814d04e23fd435e8b771d4d023e03580dd011e01444e7834301ee03944d283c30686044438640e581ba0f0c3b6889d1df9023e03580dd00a2047c4e7405180020144903806b0e4e03744fb80511276276c3a388db0eda17cc7f68f41113a08d41e383c3082e1c046fb81330e5221ec44b8ff50f32203c41086b30d7619b40f7849b0a62023c283821680a3037403580510e4e2692028c76d012603742498ec50e4e02c4035805104fe450c07b405180d603741a1876d012602c41e2800101ca097c7d189f713ca1c1c0288d2f20820f1436085f880a302c42db841118b6243c150812b0a0a01441b58c1d0faa18ec36b40e58eda024c06e80b100d60d0c1e280030e0a0394095836b0fa2215c4b1825f13ed0396058825f221a27dc152850512f903763b6800103a601ac145839501ba01cc4d4828d1cbe416c12f8981029a29b44d540dd80021db40e9811f051502c644e8a8080d70e641c982a90e8e0974035824b0bc218541f684671e2501ae3b682a90e420c1c00083c30262096c3a3806b1e820fac1f68339046a03942dc87290f320872035c2a900d60ce46f283e1016101ae1e382a90e42000412e83090eda0c1c1e1813104b61d1c1f882bb04fe037403587691552161c3e58cff22664b0400140dd81ba13e422b85df01ca11ac67885690b5e16e42088ac102ea2b3474593750526208a184c25b0e8e000415a83f107d6092c19380df08ae177c2b48123218d097612d87470612097406f8de5210a0faa184c74704963f6c0c0425d81ba09720afcc9902bd0aa61c983990eda1c9c183800102620c24154825f15ad0aa6000876d12762f24000828107861d1c3bb8d5910aa0dac36986470552104455b8f8902bd0c2600083990e4e1db418383c3159244a456043078726)) (q (ReplayFast.packedGroup 6 0x229c1b580350a563a9430f90e504261ab477b873b0a324b3a018c2bb0586018c01882b50566019415582a7008201443cd927f0e4a01241f48c3300d6096c6e88045043901ae3cd927f00f6020403580db008901ae06f8efb0462039c01e8c5518ce312463a8c5d0312036431f89f680931e6c93f87250092096c10c82f11a4a01ec073803d189231941b9809c809303f412380df008b3674828404180ca012402080fd08420acc63d803102b20ad4232846900c60a9c1558725008a4d6c6e7802f024e399c02881f5007a0714079404580a20ad439280650062012402080fd02b210841598c7b112a11942348063054e0aac02283eb03223664017872b00d6096c67e8205048e12b46a7807901e60ae4097851d0e0207dc8e585c3018503ce39280f309ca2faa079c235024615a4079406b80ca00c402080fd02b20acc63d82b5112a08d423280630e4a01ac82b8cfd12ae12b410c8d25039615a401e80f381b207c2035c2b505662434035814f05721c3c65281230b8603ca0a7cc5d18c60b8415240f3825e1c040fb80c381b20c7c6fb406b98b2036418480f6808b0bc41118205001a353a020c465009211a403182a70556019401882b505661c941f48c331d720fc485d8747008a010407a8421005e030c12d806b04623c4c01e8ca701a9030e1008dd103860f7a020c03100c60a9c15a8c3300ca3ae402282b321760fa4155872521c20c0412d808100d60f64486804080d7003406f406580c600c415a82b30e4a0aac15380f3029e1db406180650e6a09dc892806a80cb030c85d80d921761db4392806b00ca30ca035c19900cb019411a82b90496035403589cf07824ab20a7c2b3056a00c403182ab054e03cc021872500e6014404e8101008a02c41c9817882033a441788c3281e7312c02880d901e6469c0c882f11d7103ce0288c4b0e4a030c03282b9180e0144046806b13ee273c9d789e513b6105c96390a081d307f4619406580ca1c3c78d40c38b7e0112032c70f00f60204331845b0c3600bc5fa851d194a3484235406380620ad41598cf900ca007c13a82a300c60bec74c82f90e6a064475c8f1d0f8a374487b40638e4a018c159912480cb33e415a82b30aba0fac73d91250e4a018e06c824b000601ac4fb809100b70f0420d40458a8601246ee404181e60a92018c2b500624ecc75c8239008a0acc1f8874700820c0417d8063015209cc67c8c4b0cc646047ad8441023a0c3c33581011e4901061598277056a00c461983e9078e196c02287250082053415081e5030a1fe4232855d0cba4bfc06a806b23a22792020c2b3056a00c41f48041008a1c9404e870101aa0f1c1e08393243627b46fb8ff50b8642fc15381c080831c9413b824a8063011415a82b30e4a03f403280410dce04743fc814f02963e2432885110a2a1db4123802f054e0a8c13980df05f203a4018826f09ea347c34f403180620c240484041856a01946d782350472011415987250082054c02d8f5b0eda07ec1238029018633e433f82af0aba0be419482c9072e04bc01881f7117a30640cb86af19910b2617c87251836449401c80d9178d030e3b687251cce030c392905d03e209de89280d883e3179c97f8b1d1926035404e837312e9010615a823901fa224c6c5853b084601040f8822300a242920f8c1e50de60fac0c887470c12361469c8bc5055e12443358f2480830ad407e88930a7608e40f8824700820a9c151827704e6037c1dc8df920e50a9606c824a84df1c943bc8bea847301143758275023641ec022811b029e01040a5422b84de09b48c58d46844b144c72e4219844a4292109c51d1f15081e210840483bf22ac1b1824311010776285832283a304e450d411597962f9c2a88bdc82270cb4700410b8b7e35ac11a8207196a023455040958d1201f2048c2a513ea0186344800280bb0ef444b405b83e2053201cca6300162992009c3bf0b921bfc2f98307064a13b492286af0d621acc8128a531bee4e4444088970aee35ac2bd83cd104e1f843cb881104723d0c02e8013036a0e7c0ef8213022a3cfc282850d08ee11ec2d688090eea259c6bb891a8027172419284ed0be61bfc1df92450d621acc8128df70aee35ac2bd83cd11021f8444b881104723d0c357879700ba042c9c888270ae6294c0ed839d00263cfc25181ed08ee104401c83f507ee04ac9f9855703a211ec2828f17101214fc2d689430ee9004e2e4832509da17cc37f83bf248a1ac435990251bee15dc6b5857b079a22043f08897102208e47a186af0f2e01740859391104e1ddc0ed839d0122024c04a805b0026044c03081150a8e074478b8bd508ce32720e8cc8b08ce2f3208ac55707f61d42030c5c90d661abc37f86d5069a155c1fa8061206d044e287834f0229042e1df81db073a042c04981df19423c5c64880138432371c3d9801302260b241d4410b8926128c61b80391e3a2f9202ec49303b60e742a28fe31d0e01742f784dd09c2042c0ef84a3082200e41fa8c311e3a2f6a085c10b03a23c5c64f831d19350746646831d1911042e2a68dc71936042c0e8405d89260efc115822f03ba31e402e93f31b8e07b40098113012616720eec1db03ba077c1098c470606302a192c725065e0c941df83070006172437f83312722229c40a8a53041d0cd60008ad686632d943569242865f) (q (ReplayFast.packedGroup 6 0x1c0400d89f7023e27cc11f89a50782031401ac8971076218c453801b13ee1a8431489ed259e060c8a789db1d56000a00dc035139e006c1e083c3077626944c88151015217048858c03141e0f841f1808521c1006e01a89cf003600fc31c80f704fe0cec0f18315009a006c4c891af010d013600d8991006a273c35186390d5a42fc5b2862f13da1a64162803f01ee0b546428314807f1ca43ea81b70256056444e401b806a273c35186390e52218c44087bf0faa229c419803f13b6016c317801b134a03dc0db812b00ee017c3568699009a0b144f98f2105d901de380808680bf00d44e78863114e017c921873d0b860f1c61792cf0b4627ca02dc01110c6229c437885f0c72236c0018091217e44cc31086fd083a19948a7805b031e1b1202fc011006a273c43188a7110220cc01f89db0eee217c31c850500ee000c04890bf229a454c89986210dfa32ec3328283082a4b541a4805e80ef00d44e78863114e2204419803f13b61a8c36e931513e61b9c02686ad100227942a98519136e27b43808182809b1a8c5b2869700ee27b201fc6a30de64c544f98c9913da4b3c8a78003007e14142888d1913ca11dc4c58800807f1a8c379931513e63264967914f000618bc4f68f63007e1ab4877869702d611dc4db8597102a4e340da8151078e366201fd14f0006490c400870113ca0a2c4db4035807e1a944d283c10c7203dc39a8035132217ec3868d59036e04ac44e8b671ef2098c00092ff20061af49214035806a00042d183c7007e1a944d283c1136e1c040d38df6806b013401f86a5134a0f0431c80f7092627cc9d787290faa06dc095808913b6105c01a8fe88113042c7bc92ce809b00fc35289a5078218e407b914d000500fe008863911b602241e083c3077626944c8815105aa442c989827f0116000c85783c7009a00fc4f9408b85aa18bc08480792635022604380110c72236c431886f114e02243178003012242fc8a79133083a016c12f408990c6229c39487e701120c5416b830a811318e4044827f199a03da044c7290faa1c048a681b700060354044808b0d5a490c92285c3259e279415e87531139022e34c8f4d24fa0b144d289e502e21af49224089892601449d787290faa06dc095886310de34bc361813308221ab44ed88650d2d021e00089b6810b2fe40a680a91f6d0206351848105ea1a5a008c0110002002c0438081224a0214044827f051a44bc47f4087924602061ca801080f70f0c183406583f20382008c0110e4e079c05a891100f6019447e80110e8e021c04580850e6e46e42db896b0102254a03dc08501121bcc378895312f201ec3de8948816b019447e80110e8e0214044893b0d4a254c03d87e5109224dc16a80b51d4204c45b481cf27de04e45ba40b591fa021c045808512d6020679d883d0f321f5a03dc06511fa021c04287970fad01e6606806b8d4a0b5419940658eda0042026d3170dbe3d1a008c08b010e0134032872512d601ac4a98f3b107622b403c830911be01ec49b801112c213cc49687010e761ab49c683c72742244404381ba80230194026872500f2022c043896b00d6254c79d8835108a20f43cc88371052142418480b50022030405e80850ae63efc37f8d610bfe20bc90f87d7047a1e7c6f18dcd0892224432f92d480f7022c043804d0e4a25ac03589531e7620f43f3884880f3013403287250b8e25aa035c04d00ca1c944b5808701163dac419806b11fa0f0c440406b809a0194392830911be25ac043808b1ed620f43f38849126e20ec45685c71a5625847df91ef229e1ab448881b9093901963928972809b1c9403288fd12e601ac82581c703aa24fc7a1881123de244416a910b1c5e1ec40268d9a80d724dc043808918e101960438085078601ac4888729112e315c3cc87bf1022254c0f680651edd01ae1e18dff12e6022c0428f3f127e021c044897f18e224da032c41101160214044894912f2470c21c893e8093170435193ff0976029425740459f222b22018c3e91d720442013c001004e3cac3a9800f1f4614440aa8f791f6a03c40b785ed1a723ca43978fec804f009c21a8411001e000439180650016000c018804516ce052c08d81191c5e132c8a9404580621c8c00080650016000c0138433086a108c20885b70b6201ac13f8049005e08ac022406b8e5e1cd401880271dba0cec9074049804e14e42d885b70e6a00c4391800100ca002c00184330846104476e851104fe0cec024804589960112024c2d524c60724768804901a24462018c001001e009c28892f70282108c19d858d006101960138433001e1c8c00082fe80c738c418040498dc238242b390bd08ae36b47684027a4920cec4279079001e1cbc0008c87114207940808cf2801f003c76e8f89009200b40134049801e496c007884f24922ff415b84530e5e228476e9094804f1a9431b8048801f003c0318d2b1dba000439786a51fda1f1c11183e1004e300c16783de80c7018c105800f884614443be8b67027e07e401786a5084634ac76e86f305a6301434e803d091a003c38781f280c71a9421185110efa34ac76e86f30f8e3fec5b38ef5027e3964180826d005d0126169803c808b111c020cad716ae2d440198af8807b1a6448b869c806b00f4000830901aa02744ed834305020f04387845b0a8a1c0439488630faa) (ReplayFast.packedGroup 6 0x18dc1ab91fd002d038e6ab8251038641a487040bf8822139c25286c30baa1ab400380028123025c39680230b821e84548809105b60b6405f86ad0d5e43bc001800d000e038c25383c101fa371493090e1025603fa07ec24722e9038e04b872d0046068c6be8769002902fe04b872d00461b0c27381a31afa4ffc052848509020b1a048c0970e5a008c637801f0d86139c0d18d7d27fe02942408e38803f1ab43578090803b025c396802310de1704071801f003a166c4e880a506ee015427380bf037e12e43618dc50d5a1abc16c809081c7025c3968023114e21bc31c80e309de31bc2dd8d9b078e0ee489981c3000636cc356873d0e02478456640e3812e1cb401180a905aa300c637832d1b361b1471786ad04cd025e004892b004700040118725012e292c566834301c62d4407e810515220a040858b4d0eee35648be836b003604ac04181591d7a38ec587410b812e1c940828a9101fa292c04c8b0f22fa03b400d4105812e1c9407e802716762b343808a4b004624ec5a68b1d1f22004c9218003130e2bc207ec0970e4a038c5a88a4b1652008c09c8acd06861ddc1c98d5900360dac13f82811dfe2a42071c0970e4a00d4392809701fa2c3c0718a91159a0d0c5258023042e1ddc0eb8d5914162ca2080c6af235d03f604b872501c62a44525802301fa2d345668393003613b41a187772082356420880cb1652020c328815b1d79032e09c836b04fe020c93f80cb063503f639280971496038c5488acd0686008c3bb8d5922fa006c12c80ed165204e41b5827f01060b0c06a82bf0672007c14b82ae81db238c3f888a109ce1e3a071c7611f01025e04b88b101c5025e0718927224a1a84314842f084a09fc01e82c5072a025a071c1d325e1031e20b8f09099902660af8158812f285c52f815d155d008e1e18971012e292c1668a4700461c2452440238e8a0d8c011409780020e5450b40758c6e00a416d835701e2031c8c5400981c6002201bc1d11579002601b82c1001200dc395810504d60004679400980ea2d8c01b80fd013203b403a8bad0d7e2ed43398ba308de195c1848e430eb61d743fd87671cde21d45d483f300124ca404b8b7081db01d401b8b9680eb00dc39582ab00ea040422c8d871fce4eca03ac0fd006e01d45ae8b9508de2e4426080ed0cae0c247398e4307e600241fc875d17261d9c9948b6b012f00dc37886f3054e0b0c47993f105be124c04b40758cae03f401b86f10de6042c04c86bd0d822ebc3398b9f08de0a9c16188f306120b7c03a875b0eba1fec3b38e6f174a0ffc99493f110d62db2085c0fd0d822d7a030c68300c103f607e8105806e0b0a07ec72b006e0fc41f58223020a03f4000810b04d60c9c15791d709aa037a085c037058103f601b872b0e7103ae24b8b1681c7020c08040ab9cda467201bc6ef006e031204ac4d704f1011658e818b166d00de19f833b0672020c07e87330e6200047ca80ab01b600dc02282651a3a138426e8bb708de3a0c04a404581fa0004041833f1f2a02ac01b833b0672011204ac6f111e60c6a022c0db00023e5404186db0db21b7c36e8045021639c479184d323b9011637780010de22ecc07582bf171a038c0be8b7d06ea00e404a8ad30782011400140eb8db61cc414e403781b603f439986db0db21b7432b84590cfa475c15880c909ca08342d2810b16c22e845c48bab006e2e9a055c33f06760ce40bf80fd0e661cac36e8de5041209241f680eb1df608a40d485a702162e145b08b8104f63b540ed80ab16dd042e37886ef025903f607e810186121bc437780d9003503f619c833f010606ac06f93ab26d903de1e381b51c3501ae035862f181903ce147912481e30d5c67040b7816e0842073c28115f1037618481d881ab3d5c92940c586120132061cbdf1916061c65640c181063d5c14d40bd8b8e2f8a05ad37f100a18b43268cb30c9d02ce387901108b64b8c479401180220372058c0111ced0276008874c81234564001408b8b5e176453f40899f26185a043c51908ae178c2b3408594aa2d5c2258af880ef37ec0848cbd2341017e7c78d6a80bb448c892405b86b61242026c09d072a006a01fc3d9037e05d41008203125e32ac1db40358612006a015c7011951006e01f8315009a09fc01a801b113a161c6ac805a8037013413f8035132200fc18a801b13ee00ac4e788b1134a05e402889f300ba057440882c515c23cfa02dc3bb0eed00ae01587d5007e0c541dd8728805700d4015801b13ee10e4026827f007e0c541dd81b702560ff486f404d803627dc8a1804d003627dc31490f5006a006c4fb8179016602c2026c01b116227da01ac01b13ee18a402689cf21ea00fc18a83bb003627dc02689cf020648144f9818d00ee00d2026c05b003627dc01f8315077644943bb8d59051a00044db88810fc2124c438804c80b716d44f6801b13ee48144f9803f062a0eec0008033136d00fe00d89f70d4200044db86f1007e1d1c98a8f3d1d4226442db89ed0786276c44e82ee807f27cc02d8991035a1eec40789910786006c4fb803f139e013c89289a502f209fc24f8f0d05d9016e01f93af13e600044db8701003627dc35089cf0c5222d44d283c1257e47bc6ac883b224a09fc14781b7025617ac4f692cf0306042c4ed404d934a0f0413f84cf025606da01fc001136e)))) (q (q (ReplayFast.packedGroup 6 0x1abc93e8002813309643a3808b1b0e2504206876881172d1404585070a162ccc005808f993200c2045c099011e2a6c52a83c500022b5c5a286ff0156002c0458b570b921ddc92186ad0062231c95b40ab811e29545a285cf01322a6c1e286ff110234649218df7106611dc35683c727a206d41db83b5058a1ba434b86a316323d94175408f80022b5c04c8a9b168a1bfc00b800b19a6142c04789f7049e1db4052c3430782002c5ab921b1a32490c68a83c708ee1ab430f92390d2d02665a2800115ae0d0c0488cd301322b9449d8a551666356c70289f68133002c35282d50dfe2d5c04b86ad0d3611dc7a6861f044d025e28588011f7e229c0da883510e60782048c97f0063015400b8a5507862c640458b5701222ccc09c8729113206b444b87990faa229c4078821227213cc56b803106860dac13f84ed1dfe2a6c820849f082211dc80893c7250e000a048c5b10a26005c52a83c316323de47c48c7f025604fc04887290f320004018c3c3006102462d885130b5603c46d24031836a07b40f4808d012608d454d833b0061022e01a874704b2489402ec08b1f29005e19a805d002e025c1198af916ae2a6c1b6809080bb1d1c02e876d012f005c2da8b57012e2be40e3904b01e2015412786c9070a00ba00bc01700f70154000822c802f2c6402a8099002e01ec57c4017849e2b945ab85b5077623d4440880f0fc20cec1f48eb9078e434c00b81b5011a497c2d5409995ca2d5c58c84ed0a2614645a280ab00f62be41dd8cc4812f2a6c000809195ae1c041e485f3077a0e7480f80410aee37dc0da85b526c62d12047c17f00a901ee0e385b505aa0edc13e8bc10ed101d663b80750e02463447d8ad680eb34ac52a802715360f1492186ad0d5e439400140598b720162012c581026a0092004c009088501be00481fe80d30024968406780124c5202ec00901ad016e004813a80b3002479e404b80123622022c0090dd900b6392804b008a00b406c404b8d4e00b402d842d0b7a14ec0ac82a10dce10fa022c035005b1a8c000804b005a062c02d8edd03ae0e5401e402d9932016c2168159028e011405d8477005a27f42de853b0a0a002c68c804b19323b7458e40459cd2012c76e8c99085a01642de853b0dce141402d802d05a6301477986ad08ee0114005805d0996346202ec00b0b2620ec45690b080971a8c02584fb0b7a3dd2025c1590b7a059c025878700b70e44216923f00ab036401a402d80aa00b421686a302d219d402d85bd085a150437586a302d2161405292bb09ea08146e782d902d900b602a8067029210b43518169005a016e04882c680ab3264216805502b20264487810d05a2145c03440558d46326476e8055163a00d42de842d1932002c0ac81471cd214ec1688505030a05cc05d4055885a01d4734892701b100f650d8acf00f62b12011c691045e408200ec6a1192e213200dc6af0ebd002e392800a802f080c1d382fc802b38544a7919a801700540008309072a26bc011800b159622c4079801b0d42093c4a3829b002e09a403782f301d1006e314912527c20c4c493828705b900560048023002a00f4000830915ca2b3419d801b049e0fa475c83c70e0200746fb8ff5163a1ab435780030e1e01ac7928df900b500760008acd007a0c2400d8023049e0cec1f4801d16a20eec1b18af1115601ac001403d95220f043bb8d59003a2d4454882810782008c00080c5159a093c172401d9162008c9028a91003a2bc41de8015161e2d3443d9125101e06f423b808f10d1007600486290d42008c00a801705b6007414990431dde10dc8ff8b291b720f1c59d86ff058a2a441e0912900ba37dc00d832d1c022c7200ec015002e0b6c548802300061abc37e83c10552249a00bc6290d423b2401e83ff124d005600a894716a1005600b8af1012e1cb401180150f6e00740b4809100aa02fc54880c9011a029401187690b76499c63740c98046025c396809102d2170425c84850d2638e42558034817f02a46098c03019206fc8164055a1de008c00b8af1012e1cb400e809100aa16ec00084ab22fd02e61c9801a812313d42054055802e2bc404b872d0046272400ec431002a214c2088ceb0006005c5788421004616ec00686030ed1005e011801715220004184822d0035005e7858015914e005c030801515e21a8c00480230c5e4c545a6801d1676393c93e83111599007640088170d5a23c45664015802e018401185c10c5e00343018769137a06fc07e80f1014200543758206802f21bc011801715e2007402a86ab0f42304c13f84e70d86007c16788dd02560eec0774055802e2bc4453809115e22a441de82c500022b346f683a2803b005c5788411019e0b1400e8a91077a42ac42880010fc20e8c566401d819e0b1443780bf002e2bc401180b90d2a0b4c00e86af0006015419d8cfc80ab008c05c8485015210442e0827f00aa255432488510fc2037c56683c91d7d037e004871108864c8c0938204803b005c57888a70039033e00b8af1114e0246351801f003b0c2c107401790de008c00e8091002e023405280a9095a2a440678c6f1de6366c2af81f8819f104416292aa802f024405f80970e5a008c2e09017002e40ec06782d901fa037a067c0970e5a008c04880bf2076405c00b8485086238e200bc0970e5a008c06780e305b6) (q (ReplayFast.packedGroup 6 0x9a4120804d01ea060208ac245018903ae1238256814705640b1816a80f311f404c4047802e000c20d894901d6068201bc03705aa38bc1db86e900f100de19d80370d4a0b540238c03014601e43e283e8806f0cec01b4113a086000a06dc15b02ae05b2061c45920e9016606d80d10335014e02c801700c2000c02980511c0a1db4082405380a2381400b862100021db40ef811f00fa01940298113059500ee06781310782000401d834301a9024e7ca805080a701f404980d480471db4011812b0e4e3fcc07e404b82be29fa01ac14f0069008e393817302561c9c06290090fe2443401182248013060c384817700a6060c01684350846118c8d480090a221d4c387865d02de054c5b381171b9600bc02592788013118c21a81831ea6118c029802d0a0647ec7ef8423086a060c273841101860364064812f022a05f4035904100e60024601812c825f104423b8869101e21ec47a83c101ba300c03940c380a600b47ef8463084610d423481830186054c0168fe3030e00c41f28d78822b054c1738186818700b428191fb1fba46a432b8d0521aa002408a80ef222e01340bd812f01862f346079333191d045601691a90b8a445c026817b0af6324c4728114828b3bfc02640538306135426c867b055a031402984690311014e0c184d509b219ec0298539028a04fc1538b488313060c26a84d909ae1d3c06d81af09a61dbc39a8f24830f054c01a4185a08202620c1c7250866018400b417d9eaa03120bcc04102a614f20bbcd5100a105d60b3874282e71a4406240598d4601620b8c58f0a4505be2c785ec8017169c005416d8b52002a0b5c5ab001505a6243800a82cf12340054165839a002a0b1c48f0015057e2ec800a82b7071c00541598a3e002a0abc5b50015054e2d8800a82a316bc005414f8a32002a00dc6fd003500fe123803e82330b7c08c414d8d06090a0a5c635040d016e02d858c829303842d0862f078e44cc00141478676078c13f82d50d16005c0018ca30441050613f8281224a005a09ecf25000504ee099836a826b02a41e4808482670d141a1808682630a04067400f801e489a00bc00f002d04be0078156803f003c00f412d801e46b200cc00f0031039e00780e68253003c51e4127801e45ea091c00f2691047e00781628237003c12e4119801e0652088c00f02ed043e0078294821b003c10a4003801e000a085c00f063d0416007818481ff003c26540fd801e2272079c00f043503be007920c81db003c49440e9801e0e6a071c00f1649037e0078ac881bb003c57740d9801e2d0206bc00f160903560078ab6819f003c53b40c9801e2c3205fc00f162902ee0078a308173003c52840ab801e2832054c00f158102960078a828133003c54b4091801e2b4a047c00f15bd022e0078a6e810f003c5544085801e2b9a03ec00f14c901d60078a2a80e7003c546406b801e290a032c00f143d018e0078a3a80bb003c3808ff5078e250405c40579d2e002a020c513001500f635185850c8216ea01cc4c30015003e1ca80410316000402b83c30dee036404181db007243ac01e800f03663d5c02e802d157a4fb4808807d21f10176000805701b2020c02081db031600e401e800f1eae06cc8758ab300e613b488781ad004e1d5c059923515a900e6000818b00ae1c5c06c80830082076c7bb82591c0a2acc0398f5716fe00e4076910e80af1c2c0008717018a020c892828f050e22c402081db00ba280452d805705ee06b44318897060e203c42287971572035411a89471556024c276849f0f2607ac69384770b8606d49e3800a80bb0104892827f124e10441e181390f9e3dfc8d5404180020e5402080dd0316286c8928287051e020c02b82e91162478c02e405784b2015c06a405d8002062c50d91250106218c02e857f060a15e45098a1d11c2285202ec00110c61bdc70f8687129a28742e185c70b92002c3c48a14808300041ca818b00821c5c06c876d0c663f3c55e90eb0dee020c184805d00720f0470f801100fa2b1418c80b325020f9c08382c280bb00040c580d90eda18cc7e78abd0dee020c127891f1fda08b419d872f15660fa477f832b078e2744142807d12ca0b040358ac512da3102020c717018a0004041824f224a22c4350828f053604f499e8f96806f06fc0e180a90d5640d40318128806b169400540318a9e002a007c259049e074c018800f005a01cc50480b31e0a43ac1ca823b15a900c6127824904aa074c1ca8fcf157a286c01b83e707863c141304017802e1db401a800b14aa00c457c900d066900d600b800100ba015200bc055002e2d145ab803115f20eec2bb8334802f00040188ad7002e2954042800b006a000c018810115f100d628c80310e1e116c04385e51cce059404190111bca016c161858d0165005e0188af90776005c020403180ca2a6c01a801714aa022c28c80310b6641948f7879700ea2ccc09c84871b46043c79b81b51bca41bc70c4075811e00d2032c091006b00d403a876d0016022c03a8d2b1666142412784f315ae1c045ab8c77014a09a404c82d50d4a442c00f89d10e76019445384772295026663b87010131029663b800b011601d46958b330a12093c2798ad70e021cbc50c8099814a2a6a03ac08b09e62b5c0058a55013201d463b8b330a12022c1e183430e023454921861f0d5a) (ReplayFast.packedGroup 6 0x1f43808343020a21ec3bb80c524863fd43ab8d590b860f1c1b5803900d209fc892803a812b029428488970eee34544108d5926ea0dac208827f0c7a13a400b4081a24a09fc77e401d820a009c011800f01fa043c380887b11021d5c03792431fea170c2e383c7007201a4001814d002e01fc27686c7003a382a03fc0d7027202ea034c0690d8e0cb41f4877304aa0f9a037c6ad0d5e4394001406989ce21f2033c15102be29fc0624059a3820352022c11f021a0f2407340278e46009c74780530a2200040228155027e3cac01387e908b61c3c2db92e31691009e02c870f08b6009c219829e804f0114000851100b205547958e67034a1d4c013802d10fa02cc04a90c480b3011439180591ed21cd409280b5018901663918027008e005c0018045025600b403c803b8006005c023887b0eae018444d803a808f042c0028104808b1c8c013851111b2213c97b8017082204140229153000501165b381530a2240247338753045e011404a816e808b1c8c46c8054807f0e8c18582c5003d003600286a1001900f643d9125101e09fc24f8f0d02b900be0c280be803701d409c8084801b019c00680050036070c14d400d805a00dc0008028800b1db401e800d078200bc2e086a300de001407781b51a2e00b402c4029861200a2017c03f0eda00f41e0800d006e000401780d501be13b466281270af600a201fc76d00020244017c017007a0a041e0802f06860e4c1b5804d025649da017c03d07821f3a014c54b0099003602a800d028649da006c76d1a560204127807f007a00a431a800d00b2006c0da83c10e521ddc8b687bf10aa11dc34e82c5076201a4023400d8052146c01b876d0c6a34ac040824f002e1cb439a8eb9007e361c1f6832d1bca41241e383af075a122c8338069008a1ab400186f5001900a63b68d2b0102093c03f8da90b7600a431b83d9088200bc75c8de508ae4b32040c6a3010101fe0ad8157014603c41c28da880871abc001402f805e0b6c6d9869d09be341201ec76d00fe139c01b8043015e0284052800100fa026407985c1007a03dc002407f806e026405780430b8e000403e87010142029403f80cf0b8200140da9275107620d445688450e76453c2fe86ad00064394094407f806e010c05780a1014a026403f8017018202f41cb40c18b8e43640ce8411022502f61278043018101fe2498037013202bc2e380a1014a02f420b90d9014200dc1cb8639013202bc2e38be300063cc422d83e700fe11cc2388107144a40aa021c0af006e02642e38037014202bc35180cf01e61a8400b80bd014a105c39a8509013243641cb824f008606d493a88371072207440784cd25d2128a021c26901e2080c1c280431f064c3401740bd814a026403981290b8a067a057c0a1006e029404c806f0d461a8406780f3002e105c05780730252466c49e881b08ee211494180da815f00dc03786a1002e028405286a3019e105c0ab80f302b6000403e814f001605ac2e184770d1a126c1db890310150286050870b002d028601b802d017a03cc05080af000502f60ad804108be0342057c037017a0262050c037000200b42a5804d013203cc2df807d015e03442e381dd014103462df815b014603c43d39272815f02bc0ad804108bd02be01b8001005a152c026809901e616fc03e85c7015e117c2828511064601ca057c09900fa01340da8d5501433ca4039405980b2000c03380a080b31bf40338058814318bc03782f70b8e00dc05283c1110233fc05084770d2e1ab439d8741105a1c041e381b5210602a2050c037014a01bc8f7883b05ee3dac0da801a80b30bdc03785c7006e029435783c12485006e01b8001010201bc002872f00b2006c05280d701520f042e387010f263e3c90d401b80b21cbc0408037000201bc28480a1078203cc03e85c7004a1c04026824f24aa361c105832d078e1da43af801b1ae21ab400188a7106a02ba050c06f0002225c4408821107633fc803804d049e082c1e380a0815f3c946f484770e1e03bc2c940a18b8e452418687df08ee0a6202cc72f006e0004037809905ee02441e08509257e1c041c9888125aa013467f861f049e361c10583c70ed23fd48c2913300b21ab406c9199000502062e08005036a00dc03780010102026404882f723de0f0438083430a1220ec3bb8d170726219c2cc80ef009a187c23b84ab0d3a0b6c0c98da8810301bc2e38037000206d404080a9014a1c048f783c11076490c7b5809f8d5a1abc23b813c810301bc2e38037000206fc0da8fef106e20ec40e88ad23de401c8a7807d009a000c70d824f05c60f1c3e0406f82b60452006c65700c234fa002d1bd006e03c400280d1009208041c29047025a003419080c5029636a2006c00d0e2a05b40fc802f00de10040404049849e0312002c037022e04540758203070a03e43f68005013e03d48498d04800b03c400280af01420d6402440f9822e03ac1008385040603c408a812f01f603e407a815902ce094c190811d02e21004203846e82cf045c7fb83ab070a059c0b6c2690189059e03781f90bae1a5c33882c082b3045c0758203070a04bc07c83e8825f00dc05780a1025b1bac0a58d9a822b055c08b811502ce036c0b584e52329045e16c83b9076e1ba49d8411582ae028c0788115040608041c28dab1b3600bc1dc8057022e))) (q (ReplayFast.packedGroup 6 0xc3178005004e032402c880102561ab4003817907a619da00dc001018a001400a80199ee2015200ac0272352020c238911709aa3f72009c003000a440c001800500260a1c14786270c9633ec6a4401380064f640024011800a009c06480bf01aa15dc047400f805a0012001c0050e16014c009800d000a00b438580170022003c00181471f2201e2009c005005a00443858003002e1bf435780132486000c35780050e16005c0168011001e009c2e180ef0b9200c40da802b0159004e002802700250046002870b002e00b4001802707760044009c0a702462f8a008c0050e16011c0068146801f000c00280270192036427680610839002e04c85c900e5001e35686af02790016003800b001e022c0098271000a01d400d80ff004a1ca413f8799180e02340f782370289003e007836500220f0c19d80110d4a001416a801f0002019438080631cb2078c010827f078e0f6439e88a710a6206c0278147002e01dc0638fa70175003e008800100261ca43ea8015001e00740484015800a218c43780110002006416a86a5002a043c00f870124863fd401c83c700fe00842768feb1805005600887290faa005400ec34306d609fc66640158eee2074440883310c6229c00880010152052419d847703c6452400a4019800a1ddc40e8863114e004400082d50d4a4bfc00f88012486038c03585c70272333400ac27f003100460038013000a041404c801d1efe0052003c14100460b7c00e83c10026001400882f700c6038c8f7870d10c620ec6ac88a71f22200400186ad23c218bc054834306d600cc003847719ee05a2019c005035a203c3dd83c10026046404a8f3f20c20bb2008c00505be008c00e803300d6141c009821f01720f048f78863061220ac45386ff0b920934008403380460b7c00e83c1002604e48f7870d10423564000915f06d60d0c09340238782008c012c00b000a006c3bb8d59000204ea011c00b002609c400280750782039c011803d011d008e0058cb901cd004e03380010016004c012808a8027001408287470046002c3bb8d5900260214054801d07260d0c071804d06d60a044a08d8700ba005c1e387690d5a46140ba4013800a04143bb881d1ab200cc011800b00a2024c00e801302664dd41b584110196039a019c005001601d4012c01d0125002e00283bb0002002c012806300ca1c041e4804300ce02ec05180aa804b03140058025078e2502012c00b077622043f080d302a2031400582590e8e00041ce83f101122502005c3bb000a002c00088810fc2218c45382f70172024438083c902020c2c1d1804300061ab416280bf2342028c04c400f800a008c007401382a2012a005c0c500260eec44087e110c6229c2f9839d004a000409a809b0152434c0a78815036a170c01f8735001500960008005004a00d40558013077601943808033079201a4051804300fd00d61a28001027217dc0098025000a0eec43188a7073a01a4086807d0102010c18580e50075004e012817f000a0eec39487d5112e20841a2801500260274035813906d60a040408016804b05fc1dd800511021f8443188a7004a004c04e806b0002037c080830b01420e8a009c0630026038a012c3bb004a1d8400b8f5900063d848a640258676001401286a9051a469a012c00507761ca43ea8863114e005c77f827f0b0e4534000810f00060c2c7878814802b001405281111eda01ca002c00515ca00dc0248271010a005408186a9051a01c40538003004a03040ce85c300ae0a42012c5810289005600280370092021457282710676005c03d808f014e105c2ea8003004a013412783e9078e005406e870f010612dc77f90111eae016a012c017000a00dc024808500f6023c20b8ae5014e09c401285812146055c40f881b101e211424d861908ee170c01a812280f701ec0024049800a0eec45887290faa012413f8587025649dc02a4049800a0cec1dd88810fc23ab41628ebf078e01241f440ad8002024201fc03f0151011601f8090800b0014022827f2249029e13884ed011d0116006810b0e521f5405380c4800b011402a80470e521f5400280a7800204cc8f49276808b1db400280170502022c052804701321ca443183090fce229c026809d049e01cc04187f316fe0c6408f8045025629841d1830b008600ec39682c50d5a4562050c2c50932000a021c7010142010c7fa40a38e5221ec7fa87e7101e1ab43578ebf00060b1431788430d3e005c23b841710ee48a2050c70111023fd43f086ad07460b146fe409d8aee004204dc0a900660bda01cc5c30b8e00e204ac54501ae02dc03f8d3680df020c01390c303623e84018406786763804028402185aa0ecc1ab83592742168426f83b700ce01bc0b28021014e12ba010c0ad00423412037c2d507660d649d085a109be0edc3528109177a183c0b48ed080cf0b541d98359076e1684066809b177a058c6cd401d801a000400e8105004e019c8f788810eee208467f8d59012a02741b583090d9e0d0c026806f24863fd42e383c71282024204ec10504fe0a0400b86a109d210449ba90bb00061abc8a785c705ee0174054409580ce0074034c10523de2084013814100331ddc6ac836b06120d0c1a3834901da02a400c80e901aa46ac3ec841908260272033c01d020a009c03e83430e020254033806f0132) (q (ReplayFast.packedGroup 4 0x4ac1b5827f02410026002802d0012003400280270002000c31781b91db20b5460680e10d5a002c1e180b900d602ec27680970512054c02081630af647dc71c804d04aa01ba005c009000618bc07081b90d5a00140068ed9004e000497f8005004e490c7fa80ef078e054c02081631e8e47dc6cd4009801e004c37286e3001a000c00280091dde002c07980170502139c082800100060014013872910c61f5402a88a702fe13b406480bb01aa016470a880109d613c40418137062e0f441b886bb23ba13240588bd8801703cc00b828109ce02fc05c85fb00aa3dc436084112451002600180051dde005c00780130dc600340828001000a009c062877710c635644228009003210440058015019204c400e80590e5e4baa00ac105112e20440028027093640fc23b80070235002e01780b8800f0074922872d000d002600b8005004e46a400a80830822002488b9229046a02640058600802700140168013001a0004062801b0e5a361c0018005004e020c0618f8d049237943b48190803b218c4538e150b92017a00dc105112e204400280270036104400e80f300e60264067849b013e491200ec1050006007c00e862f017e058405c401f8502005a00ec8971022218c45387290faa00040018005004e18bc00e816100d6491404f8868803b) (ReplayFast.packedGroup 3 0x1c940028177000600240028027005a001c08588811066000413880dd014e0034396801c80030014013800301de00b40008009000e042c43188a70016142c69a881500520192005c005004e003a003c0050006009c077800900021a9400588631102229c419800d000e003e40a80de800f0004002802d0006002401380ef0016004435288810e521f9c43188a71066003402284ed19ea11dc003400d800a009c077827101ba491404f8cf480170014016802701fe0eec036827101ba021c05381dd0099000e002804102fa00140018eef000a002400080ff0082054c00187290faa04cc02a876b02f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37474 : (runProg 6 (evenMask 217) (s37474,get4 s37474 0) p37474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3981 := (m.poolC true [11, 21] [2] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h46 h54 h56 h63 h64 h69 h84 h94 h96 h100 h108 h116 h117 h127
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u120 := (R u56 Z2878 56)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37474 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3647,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z701 u94 94),Z4927,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1694 65),Z6896,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2478 u46 46) u64 64)⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3841,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u26 Z882 26),Z5272,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u117 Z1900 117),(R Z7198 u108 108),(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z2665⟩,⟨⟨(R u71 Z367 71),Z4199,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1128 u94 94),Z5711,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u100 Z2074 100),(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z547,Z4736,Z547,Z547⟩,⟨Z1385,Z6282,Z1385,Z1385⟩,Z2255,Z3425⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3713,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z736 71),Z4968,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1739 100),(R Z6969 u116 116),(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R u57 Z2509 57)⟩,⟨⟨Z289,Z3879,Z289,Z289⟩,⟨Z943,Z5421,Z943,Z943⟩,⟨(R (R Z1949 u46 46) u54 54),Z7389,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u126 (R u117 Z2803 117) 126)⟩,⟨⟨(R u65 Z427 65),Z4346,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1167 71),Z5755,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u121 Z2128 121),(R (R Z3118 u108 108) u116 116)⟩,⟨⟨(R u28 Z566 28),Z4778,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1461,Z6642,Z1461,Z1461⟩,Z2336,Z3472⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z783 u32 32),Z5024,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1763,Z7039,Z1763,Z1763⟩,(R (R Z2581 u54 54) u58 58)⟩,⟨⟨(R u7 Z310 7),Z4009,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z5471,(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨(R u7 Z1984 7),(R (R Z7628 u108 108) u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u56 Z2897 56)⟩,⟨⟨Z473,Z4554,Z473,Z473⟩,⟨Z1235,Z5800,Z1235,Z1235⟩,Z2187,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z629,Z4821,Z629,Z629⟩,⟨(R u62 (R u26 Z1518 26) 62),Z6741,(R u62 (R u26 Z1518 26) 62),(R u62 (R u26 Z1518 26) 62)⟩,(R u126 Z2394 126),Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3787,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z814 1),Z5215,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1817,Z7107,Z1817,Z1817⟩,Z2632⟩,⟨⟨Z334,Z4053,Z334,Z334⟩,⟨Z1077,Z5542,Z1077,Z1077⟩,⟨(R u71 Z2021 71),(R Z7812 u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2955 121)⟩,⟨⟨Z519,Z4615,Z519,Z519⟩,⟨(R u28 (R u26 Z1291 26) 28),Z6018,(R u28 (R u26 Z1291 26) 28),(R u28 (R u26 Z1291 26) 28)⟩,Z2233,Z3355⟩,⟨⟨Z655,Z4870,Z655,Z655⟩,⟨(R u96 Z1640 96),(R Z6867 u116 116),(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z2434,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3670,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z705,Z4931,Z705,Z705⟩,⟨(R u65 Z1701 65),Z6900,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2484⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3860,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z897,Z5279,Z897,Z897⟩,⟨Z1908,Z7273,Z1908,Z1908⟩,(R u56 Z2677 56)⟩,⟨⟨Z386,Z4223,Z386,Z386⟩,⟨(R u7 Z1137 7),Z5719,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u57 Z2089 57),(R u121 Z3046 121)⟩,⟨⟨(R u28 Z552 28),Z4742,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R Z1389 u92 92),Z6390,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R Z2266 u36 36),Z3443⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z745 71),Z4974,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1744,(R Z6988 u108 108),Z1744,Z1744⟩,(R u121 (R u117 Z2538 117) 121)⟩,⟨⟨Z293,Z3883,Z293,Z293⟩,⟨(R u84 Z948 84),Z5429,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1955,(R Z7464 u108 108),Z1955,Z1955⟩,(R u126 Z2816 126)⟩,⟨⟨Z436,Z4361,Z436,Z436⟩,⟨(R u71 Z1174 71),Z5766,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2145,(R (R u62 (R (R (R (R Z3194 u46 46) u54 54) u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R Z593 u92 92),Z4802,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z1472 u61 61),(R Z6666 u116 116),(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R Z2345 u125 125),Z3503⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3761,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u96 Z790 96),Z5031,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R Z1788 u36 36),(R Z7049 u108 108),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R Z2586 u54 54) u58 58)⟩,⟨⟨(R u7 Z317 7),Z4018,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1046 u53 53),Z5479,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1992 7),Z7659,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩,⟨⟨Z484,Z4567,Z484,Z484⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5817,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,Z2194,Z3317⟩,⟨⟨Z637,Z4852,Z637,Z637⟩,⟨(R u63 Z1566 63),Z6749,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u63 Z2407 63),Z3550⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3800,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u1 Z827 1),Z5226,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1857 100),(R Z7150 u116 116),(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z2651⟩,⟨⟨(R u7 Z339 7),Z4081,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1098 u54 54),Z5552,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2032,(R Z7837 u108 108),Z2032,Z2032⟩,(R u121 Z2962 121)⟩,⟨⟨Z526,Z4642,Z526,Z526⟩,⟨(R u26 Z1305 26),Z6054,(R u26 Z1305 26),(R u26 Z1305 26)⟩,(R Z2237 u108 108),Z3376⟩,⟨⟨(R Z675 u46 46),Z4877,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),(R (R Z6879 u108 108) u116 116),(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,Z2449,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3677,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z714 7),Z4955,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1712,Z6920,Z1712,Z1712⟩,Z2500⟩,⟨⟨Z265,Z3866,Z265,Z265⟩,⟨Z909,Z5290,Z909,Z909⟩,⟨(R Z1919 u69 69),Z7284,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u117 Z2758 117)⟩,⟨⟨(R u1 Z398 1),Z4247,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1145 7),Z5732,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u121 Z2112 121),(R u121 Z3059 121)⟩,⟨⟨(R u28 Z556 28),Z4749,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1393,Z6506,Z1393,Z1393⟩,Z2310,Z3451⟩⟩,⟨⟨⟨Z35,Z3732,Z35,Z35⟩,⟨(R u71 Z751 71),Z5010,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1751 100),Z7017,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u121 Z2547 121)⟩,⟨⟨(R Z297 u69 69),Z3967,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u84 Z997 84),Z5457,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1971,(R Z7508 u108 108),Z1971,Z1971⟩,(R u63 (R u56 Z2833 56) 63)⟩,⟨⟨(R u26 Z452 26),Z4386,(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u56 Z1198 56),Z5774,(R u56 Z1198 56),(R u56 Z1198 56)⟩,(R (R Z2161 u46 46) u58 58),(R u126 Z3204 126)⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z4806,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨Z1490,(R Z6690 u108 108),Z1490,Z1490⟩,(R u126 Z2380 126),Z3519⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3775,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u96 Z798 96),Z5040,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u100 Z1792 100),(R Z7064 u108 108),(R u100 Z1792 100),(R u100 Z1792 100)⟩,(R Z2610 u116 116)⟩,⟨⟨(R u71 Z322 71),Z4025,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1054,Z5489,Z1054,Z1054⟩,⟨(R u7 Z1997 7),(R Z7727 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2945 57)⟩,⟨⟨(R Z491 u90 90),Z4582,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u121 Z1274 121),Z5826,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2207,Z3325⟩,⟨⟨(R Z646 u69 69),Z4859,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u63 Z1572 63),Z6772,(R u63 Z1572 63),(R u63 Z1572 63)⟩,(R u63 Z2415 63),Z3568⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3828,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u65 Z847 65),Z5259,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z7164,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,Z2657⟩,⟨⟨(R u7 Z343 7),Z4093,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1103,Z5564,Z1103,Z1103⟩,⟨(R u56 Z2050 56),(R (R Z7849 u108 108) u116 116),(R u56 Z2050 56),(R u56 Z2050 56)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z535,Z4666,Z535,Z535⟩,⟨(R u28 Z1346 28),(R Z6094 u116 116),(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2241,Z3386⟩,⟨⟨Z679,Z4884,Z679,Z679⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),Z6887,(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,(R Z2453 u127 127),Z3611⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3707,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z722 7),Z4959,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1730,Z6950,Z1730,Z1730⟩,Z2504⟩,⟨⟨Z284,Z3875,Z284,Z284⟩,⟨(R Z938 u20 20),Z5298,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1937,(R Z7373 u108 108),Z1937,Z1937⟩,(R (R u117 Z2767 117) u125 125)⟩,⟨⟨(R u65 Z418 65),Z4334,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1158 71),Z5741,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u121 Z2121 121),(R u28 Z3080 28)⟩,⟨⟨(R u28 Z562 28),Z4774,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u28 (R u26 Z1410 26) 28),(R Z6594 u116 116),(R u28 (R u26 Z1410 26) 28),(R u28 (R u26 Z1410 26) 28)⟩,(R (R Z2320 u46 46) u61 61),Z3458⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3738,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z773,Z5016,Z773,Z773⟩,⟨Z1755,(R Z7029 u116 116),Z1755,Z1755⟩,Z2560⟩,⟨⟨(R u7 Z305 7),Z3983,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5464,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1975,(R Z7520 u116 116),Z1975,Z1975⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨(R u26 Z459 26),Z4531,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u96 (R u84 Z1213 84) 96),Z5791,(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,Z2180,(R u63 Z3231 63)⟩,⟨⟨Z620,Z4816,Z620,Z620⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6727 u108 108),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u126 Z2388 126),Z3530⟩⟩,⟨⟨⟨Z88,Z3782,Z88,Z88⟩,⟨(R u96 Z803 96),Z5211,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u100 Z1797 100),Z7083,(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2619⟩,⟨⟨(R u71 Z330 71),Z4031,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u117 Z1064 117),Z5501,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2013 71),(R (R Z7792 u108 108) u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2949 121)⟩,⟨⟨Z514,Z4597,Z514,Z514⟩,⟨(R u121 Z1280 121),Z5845,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2226,Z3337⟩,⟨⟨(R Z651 u69 69),Z4863,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u96 Z1582 96),(R Z6816 u116 116),(R u96 Z1582 96),(R u96 Z1582 96)⟩,Z2428,Z3582⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3832,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u65 Z854 65),Z5268,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1894 u53 53),Z7183,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R Z2661 u116 116)⟩,⟨⟨(R u71 Z363 71),Z4103,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1123 u94 94),Z5575,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u100 Z2061 100),(R u57 Z3020 57)⟩,⟨⟨Z543,Z4687,Z543,Z543⟩,⟨Z1378,(R Z6154 u108 108),Z1378,Z1378⟩,Z2248,Z3413⟩,⟨⟨Z689,Z4896,Z689,Z689⟩,⟨(R u1 Z1672 1),Z6892,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2463,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3649,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z702 u94 94),Z4928,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1695 65),(R Z6897 u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2479 u64 64)⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3854,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u26 Z884 26),Z5275,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1902,Z7224,Z1902,Z1902⟩,(R u56 Z2667 56)⟩,⟨⟨(R u71 Z368 71),Z4211,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1129,Z5712,Z1129,Z1129⟩,(R Z2080 u120 120),(R u57 Z3032 57)⟩,⟨⟨Z548,Z4737,Z548,Z548⟩,⟨Z1386,(R Z6334 u108 108),Z1386,Z1386⟩,Z2258,Z3427⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3715,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z739 71),Z4969,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1740 100),(R Z6978 u108 108),(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u57 Z2515 57)⟩,⟨⟨Z290,Z3880,Z290,Z290⟩,⟨(R u84 Z944 84),Z5422,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7392 u108 108),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u126 (R u117 Z2806 117) 126)⟩,⟨⟨(R u65 Z428 65),Z4347,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1169 71),Z5756,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2131,(R (R Z3120 u92 92) u108 108)⟩,⟨⟨Z573,Z4779,Z573,Z573⟩,⟨(R Z1469 u61 61),(R Z6646 u116 116),(R Z1469 u61 61),(R Z1469 u61 61)⟩,Z2339,Z3498⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3758,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z784 u32 32),Z5027,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1765,Z7042,Z1765,Z1765⟩,(R (R Z2582 u54 54) u58 58)⟩,⟨⟨(R u7 Z314 7),Z4010,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),Z5474,(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨(R u7 Z1986 7),(R Z7632 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩,⟨⟨Z477,Z4557,Z477,Z477⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5802,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,(R Z2188 u108 108),(R u126 Z3302 126)⟩,⟨⟨Z631,Z4824,Z631,Z631⟩,⟨(R u62 (R u26 Z1519 26) 62),(R Z6744 u108 108),(R u62 (R u26 Z1519 26) 62),(R u62 (R u26 Z1519 26) 62)⟩,Z2401,Z3546⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3789,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u1 Z817 1),Z5216,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1845 100),(R Z7124 u108 108),(R u100 Z1845 100),(R u100 Z1845 100)⟩,Z2634⟩,⟨⟨(R u7 Z335 7),Z4055,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1079,Z5544,Z1079,Z1079⟩,⟨(R u71 Z2022 71),Z7818,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2956 121)⟩,⟨⟨Z522,Z4623,Z522,Z522⟩,⟨(R u28 (R u26 Z1299 26) 28),(R Z6022 u116 116),(R u28 (R u26 Z1299 26) 28),(R u28 (R u26 Z1299 26) 28)⟩,Z2234,Z3357⟩,⟨⟨Z657,Z4871,Z657,Z657⟩,⟨(R u96 Z1641 96),(R Z6870 u108 108),(R u96 Z1641 96),(R u96 Z1641 96)⟩,Z2438,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3671,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u7 Z707 7),Z4932,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1703 65),Z6912,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2488⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3861,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z902 84),Z5280,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u117 Z1909 117),Z7275,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R (R Z2690 u20 20) u36 36)⟩,⟨⟨Z387,Z4227,Z387,Z387⟩,⟨(R u7 Z1139 7),Z5720,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u57 Z2095 57),(R u121 Z3047 121)⟩,⟨⟨Z553,Z4744,Z553,Z553⟩,⟨(R Z1390 u92 92),(R Z6394 u116 116),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R Z2267 u36 36),Z3445⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3722,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z746 71),Z4977,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1746,(R Z6990 u116 116),Z1746,Z1746⟩,(R u121 Z2541 121)⟩,⟨⟨(R Z294 u69 69),Z3884,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z950 84),Z5454,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1956,Z7465,Z1956,Z1956⟩,(R u126 Z2818 126)⟩,⟨⟨Z440,Z4362,Z440,Z440⟩,⟨(R u71 Z1175 71),Z5768,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2151,(R u126 Z3200 126)⟩,⟨⟨(R Z594 u108 108),Z4803,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1484,Z6678,Z1484,Z1484⟩,(R Z2346 u125 125),Z3505⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u96 Z794 96),Z5034,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R Z1789 u36 36),Z7050,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2605⟩,⟨⟨(R u71 Z319 71),Z4021,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1049 u53 53),Z5482,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1993 7),(R Z7663 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2939 57)⟩,⟨⟨(R Z487 u90 90),Z4569,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u57 Z1248 57),Z5818,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2196,Z3318⟩,⟨⟨Z638,Z4853,Z638,Z638⟩,⟨(R u63 Z1568 63),(R Z6760 u108 108),(R u63 Z1568 63),(R u63 Z1568 63)⟩,(R u63 Z2409 63),Z3563⟩⟩,⟨⟨⟨Z141,Z3823,Z141,Z141⟩,⟨(R u65 Z840 65),Z5228,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),Z7155,(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,Z2652⟩,⟨⟨(R u7 Z340 7),Z4082,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1100 u54 54),Z5553,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u56 Z2038 56),(R Z7843 u108 108),(R u56 Z2038 56),(R u56 Z2038 56)⟩,(R u121 Z2963 121)⟩,⟨⟨Z529,Z4643,Z529,Z529⟩,⟨(R (R u26 Z1313 26) u58 58),Z6058,(R (R u26 Z1313 26) u58 58),(R (R u26 Z1313 26) u58 58)⟩,(R Z2238 u108 108),Z3382⟩,⟨⟨(R Z676 u46 46),Z4878,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),Z6884,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,(R Z2450 u127 127),Z3608⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3679,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z716 7),Z4956,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1717,Z6926,Z1717,Z1717⟩,(R Z2501 u108 108)⟩,⟨⟨Z267,Z3868,Z267,Z267⟩,⟨(R Z915 u90 90),Z5292,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1924,(R Z7287 u108 108),Z1924,Z1924⟩,(R u117 Z2761 117)⟩,⟨⟨(R u1 Z401 1),Z4326,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u7 Z1146 7),Z5733,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u121 Z2115 121),(R u121 Z3060 121)⟩,⟨⟨Z557,Z4769,Z557,Z557⟩,⟨(R u28 (R u26 Z1397 26) 28),Z6510,(R u28 (R u26 Z1397 26) 28),(R u28 (R u26 Z1397 26) 28)⟩,(R (R Z2316 u46 46) u61 61),Z3452⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z754,Z5012,Z754,Z754⟩,⟨(R u100 Z1752 100),(R Z7023 u108 108),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u121 Z2548 121)⟩,⟨⟨(R Z298 u69 69),Z3974,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z999 84),Z5458,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1972,(R Z7510 u116 116),Z1972,Z1972⟩,(R u63 (R u56 Z2834 56) 63)⟩,⟨⟨Z453,Z4403,Z453,Z453⟩,⟨(R (R Z1203 u20 20) u32 32),Z5777,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,(R (R Z2162 u46 46) u58 58),(R u126 Z3205 126)⟩,⟨⟨(R (R Z598 u92 92) u108 108),Z4807,(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z6702 u116 116),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u126 Z2382 126),Z3524⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3776,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u96 Z800 96),Z5042,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u100 Z1793 100),Z7077,(R u100 Z1793 100),(R u100 Z1793 100)⟩,Z2611⟩,⟨⟨(R u71 Z327 71),Z4026,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u117 Z1056 117),Z5492,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2007 71),(R (R Z7728 u108 108) u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z2946 57)⟩,⟨⟨(R Z492 u90 90),Z4583,(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R u121 Z1276 121),Z5830,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2210,Z3326⟩,⟨⟨(R Z647 u69 69),Z4860,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1574 u32 32),(R Z6775 u108 108),(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R u63 Z2417 63),Z3569⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3829,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u65 Z849 65),Z5261,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),(R Z7167 u108 108),(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,Z2658⟩,⟨⟨(R u7 Z344 7),Z4095,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1105,Z5567,Z1105,Z1105⟩,⟨(R Z2052 u36 36),(R (R Z7851 u108 108) u116 116),(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z538,Z4667,Z538,Z538⟩,⟨(R u28 Z1347 28),Z6114,(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2243,Z3388⟩,⟨⟨Z680,Z4887,Z680,Z680⟩,⟨Z1659,Z6888,Z1659,Z1659⟩,Z2454,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3708,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z723 7),Z4960,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1732,(R Z6955 u108 108),Z1732,Z1732⟩,(R Z2505 u108 108)⟩,⟨⟨Z285,Z3876,Z285,Z285⟩,⟨(R Z940 u20 20),Z5301,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1945 u46 46) u54 54),Z7378,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R (R u117 Z2769 117) u125 125)⟩,⟨⟨(R u65 Z421 65),Z4337,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1161 71),Z5745,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u121 Z2123 121),(R u28 Z3081 28)⟩,⟨⟨(R u28 Z563 28),Z4775,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),Z6610,(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,(R Z2321 u61 61),Z3469⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3739,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z776,Z5019,Z776,Z776⟩,⟨Z1756,(R Z7031 u108 108),Z1756,Z1756⟩,Z2563⟩,⟨⟨(R u7 Z306 7),Z3989,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z5466,(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨Z1976,Z7602,Z1976,Z1976⟩,(R u56 Z2884 56)⟩,⟨⟨Z462,Z4535,Z462,Z462⟩,⟨(R u96 (R u84 Z1219 84) 96),Z5794,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,(R Z2183 u108 108),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z625,Z4817,Z625,Z625⟩,⟨(R u62 (R u26 Z1507 26) 62),Z6731,(R u62 (R u26 Z1507 26) 62),(R u62 (R u26 Z1507 26) 62)⟩,(R u126 Z2390 126),Z3531⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3783,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u96 Z804 96),Z5212,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u100 Z1799 100),Z7084,(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2620⟩,⟨⟨(R u71 Z331 71),Z4041,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u117 Z1067 117),Z5533,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2016 71),Z7798,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2951 121)⟩,⟨⟨Z515,Z4599,Z515,Z515⟩,⟨(R Z1282 u90 90),Z5855,(R Z1282 u90 90),(R Z1282 u90 90)⟩,Z2228,Z3351⟩,⟨⟨Z652,Z4866,Z652,Z652⟩,⟨(R u96 Z1584 96),Z6864,(R u96 Z1584 96),(R u96 Z1584 96)⟩,Z2429,Z3583⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3833,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u65 Z856 65),Z5269,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1897 u53 53),(R Z7184 u108 108),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R Z2662 u116 116)⟩,⟨⟨(R u71 Z364 71),Z4114,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1124 u94 94),Z5579,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u100 Z2067 100),(R u57 Z3021 57)⟩,⟨⟨Z544,Z4701,Z544,Z544⟩,⟨Z1379,(R Z6162 u116 116),Z1379,Z1379⟩,Z2249,Z3415⟩,⟨⟨Z691,Z4922,Z691,Z691⟩,⟨(R u1 Z1675 1),Z6893,(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2472,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z703 u94 94),Z4929,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1698 65),Z6898,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2480 u46 46) u64 64)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3858,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z891 84),Z5277,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u117 Z1903 117),(R Z7244 u108 108),(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2668⟩,⟨⟨(R u71 Z369 71),Z4215,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1132 7),Z5715,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2083,(R u57 Z3033 57)⟩,⟨⟨(R u28 Z549 28),Z4740,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1387,Z6338,Z1387,Z1387⟩,Z2261,Z3428⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3716,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z740 71),Z4972,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1741 100),(R Z6980 u116 116),(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u57 Z2516 57)⟩,⟨⟨Z291,Z3881,Z291,Z291⟩,⟨(R u84 Z945 84),Z5424,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1951,(R Z7430 u108 108),Z1951,Z1951⟩,(R u126 (R u117 Z2807 117) 126)⟩,⟨⟨(R u65 Z430 65),Z4350,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1171 71),Z5759,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2136,(R (R (R Z3121 u92 92) u108 108) u116 116)⟩,⟨⟨Z574,Z4782,Z574,Z574⟩,⟨(R Z1470 u61 61),Z6654,(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R Z2342 u125 125),Z3500⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3759,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z785,Z5029,Z785,Z785⟩,⟨Z1779,Z7044,Z1779,Z1779⟩,(R Z2584 u58 58)⟩,⟨⟨(R u7 Z315 7),Z4011,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1023,Z5475,Z1023,Z1023⟩,⟨(R u7 Z1987 7),(R Z7639 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩,⟨⟨Z479,Z4562,Z479,Z479⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5805,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,Z2189,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨Z632,Z4849,Z632,Z632⟩,⟨(R u62 Z1520 62),(R Z6746 u116 116),(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2402,Z3547⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3793,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u1 Z823 1),Z5220,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1848 100),(R Z7141 u108 108),(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2635⟩,⟨⟨(R u7 Z336 7),Z4062,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1082,Z5546,Z1082,Z1082⟩,⟨(R u71 Z2023 71),(R Z7827 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2957 121)⟩,⟨⟨Z523,Z4631,Z523,Z523⟩,⟨(R u28 (R u26 Z1300 26) 28),Z6030,(R u28 (R u26 Z1300 26) 28),(R u28 (R u26 Z1300 26) 28)⟩,Z2235,Z3359⟩,⟨⟨Z663,Z4874,Z663,Z663⟩,⟨(R u96 Z1642 96),Z6875,(R u96 Z1642 96),(R u96 Z1642 96)⟩,Z2440,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3672,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z710 7),Z4935,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1704 65),(R Z6913 u108 108),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2489⟩,⟨⟨Z247,Z3862,Z247,Z247⟩,⟨(R u84 Z903 84),Z5283,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u117 Z1911 117),Z7278,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u117 Z2755 117)⟩,⟨⟨(R u1 Z389 1),Z4231,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1141 7),Z5723,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u57 Z2097 57),(R u121 Z3048 121)⟩,⟨⟨(R u28 Z554 28),Z4745,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1391 u92 92),Z6438,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R Z2268 u36 36),Z3447⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3727,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z748 71),Z5006,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1749 100),(R Z7005 u108 108),(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u121 Z2542 121)⟩,⟨⟨(R Z295 u69 69),Z3885,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z952 84),Z5455,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1957,Z7471,Z1957,Z1957⟩,Z2825⟩,⟨⟨(R u26 Z446 26),Z4363,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1182,Z5769,Z1182,Z1182⟩,(R (R Z2157 u46 46) u58 58),(R u126 Z3201 126)⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z4804,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨Z1485,(R Z6682 u116 116),Z1485,Z1485⟩,(R Z2347 u125 125),Z3506⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z795,Z5036,Z795,Z795⟩,⟨(R Z1790 u36 36),(R Z7051 u116 116),(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R Z2607 u116 116)⟩,⟨⟨(R u71 Z320 71),Z4022,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1051,Z5486,Z1051,Z1051⟩,⟨(R u7 Z1995 7),(R Z7682 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2940 57)⟩,⟨⟨(R Z489 u90 90),Z4570,(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R u57 Z1253 57),Z5821,(R u57 Z1253 57),(R u57 Z1253 57)⟩,Z2198,Z3319⟩,⟨⟨Z641,Z4854,Z641,Z641⟩,⟨(R u63 Z1569 63),Z6761,(R u63 Z1569 63),(R u63 Z1569 63)⟩,(R u63 Z2411 63),Z3564⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3826,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u65 Z843 65),Z5230,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u100 Z1866 100) u108 108),Z7158,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,Z2655⟩,⟨⟨(R u7 Z341 7),Z4083,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1101 u54 54),Z5554,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u56 Z2044 56),(R (R Z7844 u108 108) u116 116),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z531,Z4651,Z531,Z531⟩,⟨Z1341,Z6082,Z1341,Z1341⟩,(R Z2239 u108 108),Z3384⟩,⟨⟨(R Z677 u46 46),Z4881,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),Z6885,(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,(R Z2451 u127 127),Z3609⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3689,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z719 7),Z4957,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1720,Z6929,Z1720,Z1720⟩,(R Z2502 u108 108)⟩,⟨⟨Z268,Z3873,Z268,Z268⟩,⟨Z917,Z5293,Z917,Z917⟩,⟨Z1925,(R (R Z7288 u108 108) u116 116),Z1925,Z1925⟩,(R u117 Z2764 117)⟩,⟨⟨Z410,Z4329,Z410,Z410⟩,⟨(R u7 Z1148 7),Z5736,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 Z2117 121),(R Z3069 u127 127)⟩,⟨⟨(R u28 Z558 28),Z4770,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 (R u26 Z1398 26) 28),Z6514,(R u28 (R u26 Z1398 26) 28),(R u28 (R u26 Z1398 26) 28)⟩,(R (R Z2318 u46 46) u61 61),Z3455⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z758,Z5014,Z758,Z758⟩,⟨(R u100 Z1753 100),(R Z7025 u116 116),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u121 (R u117 Z2550 117) 121)⟩,⟨⟨(R u7 Z302 7),Z3975,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z1002 84),Z5459,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1973,Z7513,Z1973,Z1973⟩,(R u117 Z2863 117)⟩,⟨⟨(R u26 Z456 26),Z4414,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u84 Z1209 84),Z5781,(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2167,(R u126 Z3207 126)⟩,⟨⟨Z599,Z4808,Z599,Z599⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z6710 u116 116),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u126 Z2384 126),Z3527⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3778,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u96 Z801 96),Z5045,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u100 Z1794 100),(R Z7078 u108 108),(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R Z2612 u116 116)⟩,⟨⟨(R u71 Z328 71),Z4027,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u117 Z1058 117),Z5494,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2010 71),(R Z7729 u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z2947 57)⟩,⟨⟨Z493,Z4590,Z493,Z493⟩,⟨(R u121 Z1277 121),Z5838,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2212,Z3328⟩,⟨⟨(R Z649 u69 69),Z4861,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u96 Z1580 96),Z6776,(R u96 Z1580 96),(R u96 Z1580 96)⟩,(R u63 Z2418 63),Z3570⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3830,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u65 Z851 65),Z5263,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R Z7168 u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,Z2659⟩,⟨⟨(R u71 Z361 71),Z4099,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1108,Z5570,Z1108,Z1108⟩,(R u100 Z2057 100),Z3018⟩,⟨⟨Z540,Z4675,Z540,Z540⟩,⟨(R u28 Z1349 28),Z6122,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2245,Z3390⟩,⟨⟨Z682,Z4889,Z682,Z682⟩,⟨(R u1 Z1663 1),Z6889,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2459,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3710,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z725 7),Z4961,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1734 u36 36),(R Z6957 u116 116),(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R Z2506 u108 108)⟩,⟨⟨Z287,Z3877,Z287,Z287⟩,⟨(R Z941 u20 20),Z5305,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1946 u46 46),Z7380,(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R (R u117 Z2770 117) u125 125)⟩,⟨⟨(R u65 Z422 65),Z4342,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1163 71),Z5753,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u121 Z2125 121),(R u28 Z3091 28)⟩,⟨⟨Z564,Z4776,Z564,Z564⟩,⟨Z1447,(R Z6622 u116 116),Z1447,Z1447⟩,Z2330,Z3470⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3741,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z779 u32 32),Z5022,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1757,Z7037,Z1757,Z1757⟩,Z2570⟩,⟨⟨(R u7 Z308 7),Z3990,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5467,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1977,Z7615,Z1977,Z1977⟩,(R u56 Z2885 56)⟩,⟨⟨Z467,Z4546,Z467,Z467⟩,⟨(R u96 Z1222 96),Z5796,(R u96 Z1222 96),(R u96 Z1222 96)⟩,(R Z2185 u108 108),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z626,Z4819,Z626,Z626⟩,⟨(R u62 Z1509 62),Z6732,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u126 Z2391 126),Z3533⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3784,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z806,Z5213,Z806,Z806⟩,⟨Z1805,(R Z7091 u108 108),Z1805,Z1805⟩,Z2623⟩,⟨⟨(R u71 Z332 71),Z4042,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1070 u69 69),Z5537,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u71 Z2018 71),(R Z7804 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2952 121)⟩,⟨⟨Z517,Z4603,Z517,Z517⟩,⟨(R u28 (R u26 Z1289 26) 28),Z5986,(R u28 (R u26 Z1289 26) 28),(R u28 (R u26 Z1289 26) 28)⟩,Z2230,Z3352⟩,⟨⟨Z653,Z4868,Z653,Z653⟩,⟨(R u96 Z1585 96),(R Z6865 u108 108),(R u96 Z1585 96),(R u96 Z1585 96)⟩,Z2431,Z3585⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3835,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z859,Z5270,Z859,Z859⟩,⟨Z1898,Z7185,Z1898,Z1898⟩,(R Z2663 u116 116)⟩,⟨⟨(R u71 Z365 71),Z4115,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1126 u94 94),Z5708,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u100 Z2069 100),(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z545,Z4703,Z545,Z545⟩,⟨Z1381,Z6222,Z1381,Z1381⟩,Z2252,Z3422⟩,⟨⟨Z693,Z4923,Z693,Z693⟩,⟨(R u65 Z1689 65),Z6894,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2475 u46 46) u64 64),Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3663,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z704 u94 94),Z4930,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1700 65),(R Z6899 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2482⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3859,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z894 84),Z5278,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u117 Z1905 117),Z7262,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u56 Z2671 56)⟩,⟨⟨(R u71 Z370 71),Z4219,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1135 7),Z5718,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u57 Z2086 57),(R u57 Z3034 57)⟩,⟨⟨Z551,Z4741,Z551,Z551⟩,⟨(R Z1388 u92 92),Z6382,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R Z2264 u36 36),Z3430⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3718,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z742 71),Z4973,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1743,Z6983,Z1743,Z1743⟩,(R u121 Z2535 121)⟩,⟨⟨Z292,Z3882,Z292,Z292⟩,⟨(R u84 Z947 84),Z5425,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1954,Z7463,Z1954,Z1954⟩,(R u126 Z2815 126)⟩,⟨⟨(R u65 Z431 65),Z4351,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1172 71),Z5761,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2138,(R (R (R Z3123 u92 92) u108 108) u116 116)⟩,⟨⟨Z577,Z4799,Z577,Z577⟩,⟨(R Z1471 u61 61),Z6662,(R Z1471 u61 61),(R Z1471 u61 61)⟩,(R Z2344 u125 125),Z3501⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3760,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u96 Z787 96),Z5030,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R Z1787 u36 36),Z7048,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R Z2585 u54 54) u58 58)⟩,⟨⟨(R u7 Z316 7),Z4014,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1025,Z5476,Z1025,Z1025⟩,⟨(R u7 Z1990 7),(R Z7641 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩,⟨⟨Z481,Z4563,Z481,Z481⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5809,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,Z2191,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨Z635,Z4850,Z635,Z635⟩,⟨Z1553,Z6748,Z1553,Z1553⟩,(R u63 Z2404 63),Z3548⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3795,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u1 Z825 1),Z5225,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1851 100),(R Z7148 u108 108),(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2637⟩,⟨⟨(R u7 Z337 7),Z4065,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1088,Z5549,Z1088,Z1088⟩,⟨Z2030,(R (R Z7828 u108 108) u116 116),Z2030,Z2030⟩,(R u121 Z2961 121)⟩,⟨⟨Z525,Z4641,Z525,Z525⟩,⟨(R u28 (R u26 Z1302 26) 28),Z6038,(R u28 (R u26 Z1302 26) 28),(R u28 (R u26 Z1302 26) 28)⟩,(R Z2236 u108 108),Z3373⟩,⟨⟨(R Z674 u46 46),Z4876,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u96 Z1652 96),(R Z6878 u108 108),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R Z2448 u127 127),Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3675,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z713 7),Z4952,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1706,Z6914,Z1706,Z1706⟩,Z2495⟩,⟨⟨Z262,Z3863,Z262,Z262⟩,⟨(R u84 Z906 84),Z5285,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u117 Z1914 117),Z7280,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2757 117)⟩,⟨⟨(R u1 Z392 1),Z4235,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1143 7),Z5730,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u57 Z2099 57),(R u121 Z3058 121)⟩,⟨⟨Z555,Z4746,Z555,Z555⟩,⟨(R Z1392 u92 92),(R Z6442 u116 116),(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2295,Z3449⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3729,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u71 Z749 71),Z5007,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1750 100),(R Z7012 u108 108),(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u121 (R u117 Z2544 117) 121)⟩,⟨⟨(R Z296 u69 69),Z3955,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z969,Z5456,Z969,Z969⟩,⟨Z1969,(R Z7483 u108 108),Z1969,Z1969⟩,(R u63 (R u56 Z2830 56) 63)⟩,⟨⟨(R u26 Z450 26),Z4382,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u56 Z1186 56),Z5772,(R u56 Z1186 56),(R u56 Z1186 56)⟩,(R (R Z2159 u46 46) u58 58),(R u126 Z3202 126)⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z4805,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨Z1487,Z6686,Z1487,Z1487⟩,(R u126 Z2377 126),Z3517⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3764,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z796 96),Z5037,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1791,Z7052,Z1791,Z1791⟩,(R Z2608 u116 116)⟩,⟨⟨(R u71 Z321 71),Z4023,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u117 Z1053 117),Z5488,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1996 7),(R Z7723 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2941 57)⟩,⟨⟨(R Z490 u90 90),Z4571,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u57 Z1254 57),Z5823,(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2204,Z3322⟩,⟨⟨Z644,Z4857,Z644,Z644⟩,⟨(R u63 Z1571 63),(R Z6762 u116 116),(R u63 Z1571 63),(R u63 Z1571 63)⟩,(R u63 Z2413 63),Z3566⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3827,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u65 Z845 65),Z5233,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z7163 u108 108),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,Z2656⟩,⟨⟨(R u7 Z342 7),Z4086,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1102 u54 54),Z5557,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2045,(R Z7845 u108 108),Z2045,Z2045⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z532,Z4655,Z532,Z532⟩,⟨(R u28 Z1342 28),Z6090,(R u28 Z1342 28),(R u28 Z1342 28)⟩,(R Z2240 u108 108),Z3385⟩,⟨⟨(R Z678 u46 46),Z4883,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u96 (R Z1656 u94 94) 96),Z6886,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,(R Z2452 u127 127),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3690,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z720 7),Z4958,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1729,(R Z6942 u108 108),Z1729,Z1729⟩,(R Z2503 u108 108)⟩,⟨⟨Z270,Z3874,Z270,Z270⟩,⟨Z935,Z5296,Z935,Z935⟩,⟨Z1931,(R Z7289 u108 108),Z1931,Z1931⟩,(R (R u117 Z2766 117) u125 125)⟩,⟨⟨(R u65 Z415 65),Z4330,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1149 7),Z5738,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u121 Z2119 121),Z3071⟩,⟨⟨(R u28 Z560 28),Z4773,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1404 28),(R Z6526 u116 116),(R u28 Z1404 28),(R u28 Z1404 28)⟩,(R (R Z2319 u46 46) u61 61),Z3456⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3737,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z771,Z5015,Z771,Z771⟩,⟨(R u100 Z1754 100),Z7028,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u121 (R u117 Z2551 117) 121)⟩,⟨⟨(R u7 Z304 7),Z3981,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1008 84),Z5462,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1974,(R Z7518 u108 108),Z1974,Z1974⟩,(R u117 Z2864 117)⟩,⟨⟨(R u26 Z457 26),Z4415,(R u26 Z457 26),(R u26 Z457 26)⟩,⟨(R u96 Z1210 96),Z5790,(R u96 Z1210 96),(R u96 Z1210 96)⟩,Z2171,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨Z609,Z4811,Z609,Z609⟩,⟨(R (R Z1497 u94 94) u125 125),Z6713,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u126 Z2386 126),Z3528⟩⟩,⟨⟨⟨Z87,Z3780,Z87,Z87⟩,⟨Z802,Z5049,Z802,Z802⟩,⟨(R u100 Z1796 100),Z7079,(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z2613⟩,⟨⟨(R u71 Z329 71),Z4030,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u117 Z1062 117),Z5497,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u71 Z2012 71),(R Z7791 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z503,Z4594,Z503,Z503⟩,⟨(R u121 Z1279 121),Z5841,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2215,Z3335⟩,⟨⟨(R Z650 u69 69),Z4862,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u96 Z1581 96),(R Z6789 u108 108),(R u96 Z1581 96),(R u96 Z1581 96)⟩,Z2423,Z3581⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3831,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u65 Z853 65),Z5266,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1871,(R Z7169 u108 108),Z1871,Z1871⟩,(R Z2660 u116 116)⟩,⟨⟨(R u71 Z362 71),Z4102,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1114,Z5572,Z1114,Z1114⟩,Z2058,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z541,Z4685,Z541,Z541⟩,⟨Z1358,Z6126,Z1358,Z1358⟩,Z2246,Z3405⟩,⟨⟨Z683,Z4892,Z683,Z683⟩,⟨(R u1 Z1666 1),Z6890,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2461,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3712,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z733 71),Z4964,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1736 u36 36),(R Z6967 u108 108),(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2507⟩,⟨⟨Z288,Z3878,Z288,Z288⟩,⟨(R Z942 u20 20),Z5420,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7383,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R (R u117 Z2771 117) u125 125)⟩,⟨⟨(R u65 Z424 65),Z4345,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1165 71),Z5754,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u121 Z2126 121),(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u28 Z565 28),Z4777,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1459,Z6634,Z1459,Z1459⟩,Z2334,Z3471⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3754,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z780,Z5023,Z780,Z780⟩,⟨Z1758,Z7038,Z1758,Z1758⟩,Z2576⟩,⟨⟨(R u7 Z309 7),Z3991,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z5468,(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R u7 Z1981 7),(R Z7627 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u56 Z2888 56)⟩,⟨⟨Z470,Z4547,Z470,Z470⟩,⟨(R u96 (R u84 Z1225 84) 96),Z5797,(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,(R Z2186 u108 108),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z628,Z4820,Z628,Z628⟩,⟨(R u62 Z1510 62),Z6733,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u126 Z2393 126),Z3534⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3786,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z811,Z5214,Z811,Z811⟩,⟨Z1808,(R Z7093 u116 116),Z1808,Z1808⟩,Z2625⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4043,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1076,Z5540,Z1076,Z1076⟩,⟨(R u71 Z2019 71),Z7809,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2953 121)⟩,⟨⟨Z518,Z4614,Z518,Z518⟩,⟨(R u28 (R u26 Z1290 26) 28),Z6010,(R u28 (R u26 Z1290 26) 28),(R u28 (R u26 Z1290 26) 28)⟩,Z2232,Z3353⟩,⟨⟨Z654,Z4869,Z654,Z654⟩,⟨(R Z1605 u127 127),Z6866,(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2432,Z3586⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3837,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z864,Z5271,Z864,Z864⟩,⟨Z1899,(R Z7186 u116 116),Z1899,Z1899⟩,(R Z2664 u116 116)⟩,⟨⟨(R u71 Z366 71),Z4195,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1127 u94 94),Z5710,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2071,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z546,Z4734,Z546,Z546⟩,⟨Z1384,Z6258,Z1384,Z1384⟩,Z2254,Z3424⟩,⟨⟨(R Z699 u94 94),Z4926,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1692 65),Z6895,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z2477 u46 46) u64 64),Z3645⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37474 ok37474)
