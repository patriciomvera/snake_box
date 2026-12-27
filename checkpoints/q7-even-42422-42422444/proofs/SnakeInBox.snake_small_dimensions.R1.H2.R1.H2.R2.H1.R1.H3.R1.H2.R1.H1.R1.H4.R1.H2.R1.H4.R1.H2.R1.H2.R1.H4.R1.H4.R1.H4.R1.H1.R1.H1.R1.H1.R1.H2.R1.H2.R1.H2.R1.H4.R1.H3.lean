import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s36632 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035913685531148316) (lf 936857586492899398) (lf 90117)) (node (lf 6375858207) (lf 100063611633704) (lf 6375858207) (lf 6375858207)) (node (lf 106115691323553) (lf 8053850196) (lf 106115691323553) (lf 106115691323553)) (node (lf 129207851638955) (lf 8560226075896518934540) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 9731907717) (lf 864791193341919286) (lf 9731907717) (lf 9731907717)) (node (lf 56628540203047) (lf 15302492332) (lf 56628540203047) (lf 56628540203047)) (node (lf 12101532530700077023300) (lf 1103492971191943216) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15973728446) (lf 7674539171474529533974) (lf 15973728446) (lf 15973728446))) (node (node (lf 9731940489) (lf 126450682986507) (lf 9731940489) (lf 9731940489)) (node (lf 4228243499) (lf 119854821228596) (lf 4228243499) (lf 4228243499)) (node (lf 114912791199888) (lf 6125039683181291503624) (lf 114912791199888) (lf 114912791199888)) (node (lf 3260711) (lf 7674728324857902694426) (lf 3260711) (lf 3260711))) (node (node (lf 1319061) (lf 7084387479601361141788) (lf 1319061) (lf 1319061)) (node (lf 855784546461073558) (lf 128658162794554) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332689952801) (lf 7010429357724455305228) (lf 53332689952801) (lf 53332689952801)) (node (lf 3490133) (lf 7305676356389798494246) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597573) (lf 11543150603) (lf 8781560010671462629438) (lf 1597573)) (node (lf 53328528777233) (lf 119852807913512) (lf 53328528777233) (lf 53328528777233)) (node (lf 6644342851) (lf 15704457312) (lf 6644342851) (lf 6644342851)) (node (lf 16040911023) (lf 6051252713483388846100) (lf 16040911023) (lf 16040911023))) (node (node (lf 95118293082253) (lf 102260219002891) (lf 95118293082253) (lf 95118293082253)) (node (lf 57727112241189) (lf 837769590141796404) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912724082885) (lf 1103509466014089296) (lf 114912724082885) (lf 114912724082885)) (node (lf 3211529) (lf 7305703369191469744150) (lf 3211529) (lf 3211529))) (node (node (lf 10403094675) (lf 9060679776) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 837769594302578742) (lf 1450033) (lf 1450033)) (node (lf 1827027) (lf 6272640657369000624136) (lf 1827027) (lf 1827027)) (node (lf 3424565) (lf 7231916398394055458848) (lf 3424565) (lf 3424565))) (node (node (lf 85232590957989897410068490) (lf 85768350007324) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 855787295844221098) (lf 105561170018368) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15772442787) (lf 6125012663782550487052) (lf 15772442787) (lf 15772442787)) (node (lf 3514795) (lf 7453340380972290916390) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409392645) (lf 15302230027) (lf 1409392645) (lf 1409392645)) (node (lf 2885984291) (lf 119858310889524) (lf 2885984291) (lf 2885984291)) (node (lf 1459205866317692932) (lf 1103478675124649996) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 679987) (lf 7674593213570546450452) (lf 679987) (lf 679987))) (node (node (lf 385035) (lf 105562176749632) (lf 385035) (lf 385035)) (node (lf 129204361732267) (lf 128655343173684) (lf 129204361732267) (lf 129204361732267)) (node (lf 5436465227) (lf 5682263782215928414216) (lf 5436465227) (lf 5436465227)) (node (lf 3326223) (lf 7453376400973216923670) (lf 3326223) (lf 3326223))) (node (node (lf 46732801122309) (lf 85766739132444) (lf 46732801122309) (lf 46732801122309)) (node (lf 3959873587) (lf 100063611879478) (lf 3959873587) (lf 3959873587)) (node (lf 1558297154224209946) (lf 7674638242969750470664) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3309887) (lf 8781532972581023940640) (lf 3309887) (lf 3309887))) (node (node (lf 18143888187405) (lf 981870488727535644) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638576148527) (lf 15704162376) (lf 34638576148527) (lf 34638576148527)) (node (lf 128108608643271) (lf 8781370831999322030092) (lf 128108608643271) (lf 128108608643271)) (node (lf 3424633) (lf 909828291207708714) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1105927) (lf 119852807651339) (lf 1105927) (lf 1105927)) (node (lf 1315073083908046852) (lf 981886984891613242) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 12027736542807803314182) (lf 1103478676735262756) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 25233924200) (lf 7305793440084505690132) (lf 25233924200) (lf 25233924200))) (node (node (lf 1695879) (lf 126452897726536) (lf 1695879) (lf 1695879)) (node (lf 95119232770189) (lf 8053653556) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714443) (lf 6124994647185017716744) (lf 16040714443) (lf 16040714443)) (node (lf 3375389) (lf 7453223280784909303834) (lf 3375389) (lf 3375389))) (node (node (lf 1499287) (lf 837755296490618908) (lf 1499287) (lf 1499287)) (node (lf 34638307581975) (lf 112162668970042) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832738461) (lf 7674737322161552801800) (lf 14832738461) (lf 14832738461)) (node (lf 3260743) (lf 7453250307880231714852) (lf 3260743) (lf 3260743))) (node (node (lf 6936696433977169445004) (lf 15704883240) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12819325087) (lf 13691191380) (lf 12819325087) (lf 12819325087)) (node (lf 7047274569) (lf 882806691430170636) (lf 7047274569) (lf 7047274569)) (node (lf 94568470110236) (lf 7305793455477668479024) (lf 94568470110236) (lf 94568470110236))))) (node (node (node (node (lf 286727) (lf 85769960259595) (lf 1071967774337515594) (lf 286727)) (node (lf 14966595743) (lf 102262634922024) (lf 14966595743) (lf 14966595743)) (node (lf 106115288670369) (lf 126451891093588) (lf 106115288670369) (lf 106115288670369)) (node (lf 129207784521898) (lf 6493929535256949604372) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 221195) (lf 100064618610742) (lf 221195) (lf 221195)) (node (lf 88859811120685952419553286) (lf 15302230100) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12175256455500754599946) (lf 134702926594110) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 3195139) (lf 7674566193072293806102) (lf 3195139) (lf 3195139))) (node (node (lf 10805715081) (lf 8053751819) (lf 10805715081) (lf 10805715081)) (node (lf 7449600047) (lf 8053850164) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 7231844327605877866504) (lf 6107603027) (lf 6107603027)) (node (lf 3162411) (lf 8560199061995336056858) (lf 3162411) (lf 3162411))) (node (node (lf 12416458889) (lf 837755299040804892) (lf 12416458889) (lf 12416458889)) (node (lf 34638576050203) (lf 112163071524928) (lf 34638576050203) (lf 34638576050203)) (node (lf 193520556703776) (lf 7674512144379207122956) (lf 193520556703776) (lf 193520556703776)) (node (lf 3440987) (lf 7453277330577507614758) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1204363) (lf 102266124582919) (lf 7674755369545411149892) (lf 1204363)) (node (lf 10625756950164884652048) (lf 8053751848) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13356277955) (lf 1103458883646619656) (lf 13356277955) (lf 13356277955)) (node (lf 7449944145) (lf 7010483405318030360596) (lf 7449944145) (lf 7449944145))) (node (node (lf 112710479093893) (lf 125356808290315) (lf 112710479093893) (lf 112710479093893)) (node (lf 26940786647049) (lf 981884780365135924) (lf 26940786647049) (lf 26940786647049)) (node (lf 112713566560397) (lf 5460866824533992112136) (lf 112713566560397) (lf 112713566560397)) (node (lf 3326217) (lf 891813891356016662) (lf 3326217) (lf 3326217))) (node (node (lf 12013723795) (lf 15705341963) (lf 12013723795) (lf 12013723795)) (node (lf 11215908654132681310224) (lf 1053947878135300150) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1826967) (lf 7231871349203642138632) (lf 1826967) (lf 1826967)) (node (lf 3359031) (lf 855785095008075808) (lf 3359031) (lf 3359031))) (node (node (lf 120407060603027) (lf 125358017052700) (lf 120407060603027) (lf 120407060603027)) (node (lf 855786745484361882) (lf 981890279936835648) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 128108474179749) (lf 7305604284502109274124) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211631) (lf 7453376409769309945894) (lf 3211631) (lf 3211631)))) (node (node (node (lf 4630683653) (lf 11543707659) (lf 4630683653) (lf 4630683653)) (node (lf 11208532131) (lf 15704883252) (lf 11208532131) (lf 11208532131)) (node (lf 112163408068740) (lf 1103509461987557396) (lf 112163408068740) (lf 112163408068740)) (node (lf 2007219) (lf 7305703368091958116372) (lf 2007219) (lf 2007219))) (node (node (lf 647215) (lf 105561169854475) (lf 647215) (lf 647215)) (node (lf 129204361715875) (lf 105558753935412) (lf 129204361715875) (lf 129204361715875)) (node (lf 5302214727) (lf 828743704423596040) (lf 5302214727) (lf 5302214727)) (node (lf 3162391) (lf 7674755344256643710998) (lf 3162391) (lf 3162391))) (node (node (lf 10537312389) (lf 125354794876956) (lf 10537312389) (lf 10537312389)) (node (lf 12282388643) (lf 1035927976699232310) (lf 12282388643) (lf 12282388643)) (node (lf 121510733373595) (lf 891813890416492552) (lf 121510733373595) (lf 121510733373595)) (node (lf 3440961) (lf 8781541979780278698016) (lf 3440961) (lf 3440961))) (node (node (lf 1279039888305586188) (lf 85769960816668) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 11732417495893667069982) (lf 1035947767908483144) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 128108608413863) (lf 7305658327697637818380) (lf 128108608413863) (lf 128108608413863)) (node (lf 3539321) (lf 7453376411968333201450) (lf 3539321) (lf 3539321)))) (node (node (node (lf 581639) (lf 15301246987) (lf 581639) (lf 581639)) (node (lf 125355869642914) (lf 102266125090874) (lf 125355869642914) (lf 125355869642914)) (node (lf 15503843527) (lf 1103512761596231716) (lf 15503843527) (lf 15503843527)) (node (lf 2007261) (lf 7674737328758622568468) (lf 2007261) (lf 2007261))) (node (node (lf 7600842271574581133446) (lf 13690896395) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 103915460010125) (lf 15302492212) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712209) (lf 7231799291609604079624) (lf 1712209) (lf 1712209)) (node (lf 3522845) (lf 7453250302382673575962) (lf 3522845) (lf 3522845))) (node (node (lf 10805764245) (lf 85767544537116) (lf 10805764245) (lf 10805764245)) (node (lf 11437512780695877238806) (lf 128656552181818) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332690034719) (lf 8781559980984648679432) (lf 53332690034719) (lf 53332690034719)) (node (lf 3490121) (lf 8560081973902582349860) (lf 3490121) (lf 3490121))) (node (node (lf 8117414155484147122316) (lf 105557411659816) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1581121) (lf 15302492256) (lf 1581121) (lf 1581121)) (node (lf 8121032777) (lf 1044936278015803404) (lf 8121032777) (lf 8121032777)) (node (lf 837755301658050588) (lf 8560181059691454447664) (lf 837755301658050588) (lf 837755301658050588))))) (node (node (node (node (lf 286739) (lf 102263909990440) (lf 7305793463174249873470) (lf 286739)) (node (lf 12819095703) (lf 5637734440) (lf 12819095703) (lf 12819095703)) (node (lf 9445602264933595545776) (lf 128657490968666) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7449927727) (lf 6051225691885624573972) (lf 7449927727) (lf 7449927727))) (node (node (lf 1269899) (lf 1035927979182309430) (lf 1269899) (lf 1269899)) (node (lf 127005875364007) (lf 128657491591258) (lf 127005875364007) (lf 127005875364007)) (node (lf 129206375243971) (lf 1103492972131467326) (lf 129206375243971) (lf 129206375243971)) (node (lf 3326211) (lf 7674584207470803320854) (lf 3326211) (lf 3326211))) (node (node (lf 14027071633) (lf 128657490919435) (lf 14027071633) (lf 14027071633)) (node (lf 12819243183) (lf 128658296324148) (lf 12819243183) (lf 12819243183)) (node (lf 1728707) (lf 8191075019440519381000) (lf 1728707) (lf 1728707)) (node (lf 3309867) (lf 828753601639006240) (lf 3309867) (lf 3309867))) (node (node (lf 828750302433935496) (lf 864776895999770652) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1414164371814563866) (lf 125358017347648) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15504023779) (lf 5682272791614206427148) (lf 15504023779) (lf 15504023779)) (node (lf 3211615) (lf 882806693175001126) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1597587) (lf 11543830600) (lf 8191291228506517274698) (lf 1597587)) (node (lf 12953329823) (lf 15301804072) (lf 12953329823) (lf 12953329823)) (node (lf 13624729795) (lf 1103478674856214536) (lf 13624729795) (lf 13624729795)) (node (lf 860209) (lf 7674566191972782178324) (lf 860209) (lf 860209))) (node (node (lf 7526974222789667537028) (lf 102263910498362) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 10920940892388331929636) (lf 100063611633716) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 121510062301325) (lf 6124949611188743929864) (lf 121510062301325) (lf 121510062301325)) (node (lf 3260685) (lf 1044936278686892054) (lf 3260685) (lf 3260685))) (node (node (lf 7748434236364146507923) (lf 128658296324107) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105564995961004) (lf 125358017265718) (lf 105564995961004) (lf 105564995961004)) (node (lf 14161600663) (lf 8560036922513145774088) (lf 14161600663) (lf 14161600663)) (node (lf 3359035) (lf 1044936279357980704) (lf 3359035) (lf 3359035))) (node (node (lf 8043492070650799079562) (lf 981870486714220572) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953559213) (lf 1035933475465379904) (lf 12953559213) (lf 12953559213)) (node (lf 1099005867796758692) (lf 6125039685380314759180) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3482023) (lf 8191264187117543702566) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221568645) (lf 102263641554996) (lf 13221568645) (lf 13221568645)) (node (lf 11476983971) (lf 100067101540406) (lf 11476983971) (lf 11476983971)) (node (lf 125358017388676) (lf 1103490770423824406) (lf 125358017388676) (lf 125358017388676)) (node (lf 134155586912434) (lf 855785094202769428) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 1302673) (lf 5637734407) (lf 1302673) (lf 1302673)) (node (lf 8633859947400709554314) (lf 1035933474257109044) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449731143) (lf 7453151213295266594824) (lf 7449731143) (lf 7449731143)) (node (lf 3293463) (lf 6051252716781923729434) (lf 3293463) (lf 3293463))) (node (node (lf 1252017190627065862) (lf 94568469397532) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 837769598262853778) (lf 125356540362806) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 120410684874907) (lf 1044936277747367944) (lf 120410684874907) (lf 120410684874907)) (node (lf 3547567) (lf 8560226086891635212320) (lf 3547567) (lf 3547567))) (node (node (lf 103914386186389) (lf 1035913684256079900) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953575611) (lf 15704260680) (lf 12953575611) (lf 12953575611)) (node (lf 131407143297191) (lf 828759097855049740) (lf 131407143297191) (lf 131407143297191)) (node (lf 3383707) (lf 8560199070791429079082) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1630343) (lf 15704580148) (lf 1630343) (lf 1630343)) (node (lf 1368103) (lf 128655746760768) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 1103496269055787046) (lf 40136939708425) (lf 40136939708425)) (node (lf 17248936159) (lf 8560199058696801173524) (lf 17248936159) (lf 17248936159))) (node (node (lf 3288473613) (lf 15302492299) (lf 3288473613) (lf 3288473613)) (node (lf 846771849111306380) (lf 119852807913524) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6510223433) (lf 8559964864919107715080) (lf 6510223433) (lf 6510223433)) (node (lf 3277089) (lf 891813891624452122) (lf 3277089) (lf 3277089))) (node (node (lf 10805764233) (lf 128653329858588) (lf 10805764233) (lf 10805764233)) (node (lf 101717107859607) (lf 125356808503354) (lf 101717107859607) (lf 101717107859607)) (node (lf 1576312102422429726) (lf 5534689831825006821388) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3342667) (lf 1044936279626416164) (lf 3342667) (lf 3342667))) (node (node (lf 2214846487) (lf 6442876968) (lf 2214846487) (lf 2214846487)) (node (lf 1441187619047604256) (lf 126457528385638) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15638249700) (lf 7674728317161321299980) (lf 15638249700) (lf 15638249700)) (node (lf 85770967253020) (lf 909831590682116158) (lf 85770967253020) (lf 85770967253020))))) (node (node (node (node (lf 1106053) (lf 15301959720) (lf 7674737351848366751806) (lf 1106053)) (node (lf 1318945) (lf 8053653544) (lf 1318945) (lf 1318945)) (node (lf 9445602263833815416992) (lf 1035947769116541018) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 131407411994799) (lf 7010456383720266088468) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 9887580933094851559428) (lf 100064887242806) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1035927981531652230) (lf 15705342124) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 129207314768067) (lf 1103509465208782916) (lf 129207314768067) (lf 129207314768067)) (node (lf 3514795) (lf 7674593214670058078230) (lf 3514795) (lf 3514795))) (node (node (lf 1543675923) (lf 15301959776) (lf 1543675923) (lf 1543675923)) (node (lf 16040452267) (lf 837769591886659638) (lf 16040452267) (lf 16040452267)) (node (lf 186922681647172) (lf 6493992579054663139336) (lf 186922681647172) (lf 186922681647172)) (node (lf 3260721) (lf 7305676353091263610912) (lf 3260721) (lf 3260721))) (node (node (lf 50031738740763) (lf 1053947876390469660) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911276715) (lf 105559559405632) (lf 105015911276715) (lf 105015911276715)) (node (lf 15772475619) (lf 7453160222693544607756) (lf 15772475619) (lf 15772475619)) (node (lf 3375457) (lf 999900283486847014) (lf 3375457) (lf 3375457)))) (node (node (node (lf 872488965) (lf 11543863380) (lf 872488965) (lf 872488965)) (node (lf 12953329809) (lf 102266124582964) (lf 12953329809) (lf 12953329809)) (node (lf 15235375299) (lf 1103496267042521096) (lf 15235375299) (lf 15235375299)) (node (lf 974931) (lf 7674584206371291693076) (lf 974931) (lf 974931))) (node (node (lf 253969) (lf 105562176651328) (lf 253969) (lf 253969)) (node (lf 1342097980609806346) (lf 981886979388424244) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 990906280989769868) (lf 7305541231908302716936) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 3211535) (lf 7305793441184017317910) (lf 3211535) (lf 3211535))) (node (node (lf 46732801122323) (lf 15704457227) (lf 46732801122323) (lf 46732801122323)) (node (lf 1466419) (lf 100062001266742) (lf 1466419) (lf 1466419)) (node (lf 52232909840411) (lf 828759097586614280) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522875) (lf 7674701306558673305632) (lf 3522875) (lf 3522875))) (node (node (lf 1286173) (lf 85769960718364) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 13691191368) (lf 1564735) (lf 1564735)) (node (lf 57731273252903) (lf 7010483400919983849484) (lf 57731273252903) (lf 57731273252903)) (node (lf 3539315) (lf 8781587019075087368230) (lf 3539315) (lf 3539315)))) (node (node (node (lf 11074183301) (lf 9060286516) (lf 11074183301) (lf 11074183301)) (node (lf 15235113123) (lf 100067101835318) (lf 15235113123) (lf 15235113123)) (node (lf 56630151028807) (lf 1103490771094913056) (lf 56630151028807) (lf 56630151028807)) (node (lf 7986798647) (lf 936849887495585812) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433739) (lf 15301410823) (lf 1433739) (lf 1433739)) (node (lf 97318390292645) (lf 119852807815220) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966989007) (lf 8781316786604770230280) (lf 14966989007) (lf 14966989007)) (node (lf 3244315) (lf 7010483408616565243930) (lf 3244315) (lf 3244315))) (node (node (lf 12282159251) (lf 125355869569052) (lf 12282159251) (lf 12282159251)) (node (lf 1387137825643986964) (lf 864793391090106426) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 990912328639266970) (lf 7305793433487435923464) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293509) (lf 7305658340891777351716) (lf 3293509) (lf 3293509))) (node (node (lf 103914654638221) (lf 11543314472) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953575583) (lf 15704457288) (lf 12953575583) (lf 12953575583)) (node (lf 1071984270166769830) (lf 7453277316283856453644) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 9060483083) (lf 936849889374634032) (lf 9060483083) (lf 9060483083)))) (node (node (node (lf 9740205138888510980100) (lf 9329115188) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 56628003282983) (lf 15302230088) (lf 56628003282983) (lf 56628003282983)) (node (lf 57729796874309) (lf 134702523875376) (lf 57729796874309) (lf 57729796874309)) (node (lf 17181819102) (lf 5903651740395191353366) (lf 17181819102) (lf 17181819102))) (node (node (lf 5435957257) (lf 13691191307) (lf 5435957257) (lf 5435957257)) (node (lf 3288719399) (lf 8053751860) (lf 3288719399) (lf 3288719399)) (node (lf 12396644407632502259728) (lf 7305604282303086018568) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3227941) (lf 1044936278955327514) (lf 3227941) (lf 3227941))) (node (node (lf 1237129) (lf 1026920781068025884) (lf 1237129) (lf 1237129)) (node (lf 855785096552530086) (lf 1026940574290886714) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14967070927) (lf 6124985642184786214924) (lf 14967070927) (lf 14967070927)) (node (lf 3342673) (lf 7453376408669798318116) (lf 3342673) (lf 3342673))) (node (node (lf 4228112411) (lf 8053489704) (lf 4228112411) (lf 4228112411)) (node (lf 106115691421857) (lf 119854821228628) (lf 106115691421857) (lf 106115691421857)) (node (lf 1908964) (lf 8781541968785162420236) (lf 1908964) (lf 1908964)) (node (lf 981870490002604060) (lf 909834889216999492) (lf 981870490002604060) (lf 981870490002604060)))))) (node (node (node (node (node (lf 155653) (lf 128653329661963) (lf 1044943977549987910) (lf 155653)) (node (lf 10805829787) (lf 864793387331960872) (lf 10805829787) (lf 10805829787)) (node (lf 141300197744801) (lf 126459138850900) (lf 141300197744801) (lf 141300197744801)) (node (lf 130857656139978) (lf 8781587004781436207116) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 79174032212100) (lf 100064618414134) (lf 79174032212100) (lf 79174032212100)) (node (lf 88858040197222780681601030) (lf 15705145516) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663051) (lf 1103496269726875696) (lf 1663051) (lf 1663051)) (node (lf 2105537) (lf 6493974572352735019030) (lf 2105537) (lf 2105537))) (node (node (lf 10805715085) (lf 15704162315) (lf 10805715085) (lf 10805715085)) (node (lf 7449468971) (lf 15301607476) (lf 7449468971) (lf 7449468971)) (node (lf 14027440272) (lf 6493974564656153624584) (lf 14027440272) (lf 14027440272)) (node (lf 3309863) (lf 7453376403172240179226) (lf 3309863) (lf 3309863))) (node (node (lf 12416360585) (lf 918836589034422300) (lf 12416360585) (lf 12416360585)) (node (lf 12953526455) (lf 125356808798266) (lf 12953526455) (lf 12953526455)) (node (lf 193520556818512) (lf 7231790286609372577804) (lf 193520556818512) (lf 193520556818512)) (node (lf 3539285) (lf 7453250308979743342630) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1204359) (lf 11543863348) (lf 7674737355146901635140) (lf 1204359)) (node (lf 53330676293661) (lf 6443139112) (lf 53330676293661) (lf 53330676293661)) (node (lf 5033746499) (lf 126459138998374) (lf 5033746499) (lf 5033746499)) (node (lf 1076488969238724782) (lf 6125039689778361270292) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 112710479126669) (lf 102263910203450) (lf 112710479126669) (lf 112710479126669)) (node (lf 26940786663433) (lf 864791188308672564) (lf 26940786663433) (lf 26940786663433)) (node (lf 121510062301387) (lf 1103512764549021776) (lf 121510062301387) (lf 121510062301387)) (node (lf 3227913) (lf 7453277321781414592534) (lf 3227913) (lf 3227913))) (node (node (lf 12013707411) (lf 8053850123) (lf 12013707411) (lf 12013707411)) (node (lf 35737416622121) (lf 864791189650931766) (lf 35737416622121) (lf 35737416622121)) (node (lf 1728711) (lf 6494001586253917896712) (lf 1728711) (lf 1728711)) (node (lf 3473717) (lf 7305703374689027883040) (lf 3473717) (lf 3473717))) (node (node (lf 102815008792731) (lf 125354795139100) (lf 102815008792731) (lf 102815008792731)) (node (lf 855787295844221082) (lf 981890278326222912) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 128108474425541) (lf 6272586616372495335436) (lf 128108474425541) (lf 128108474425541)) (node (lf 3539297) (lf 7305793449980110340134) (lf 3539297) (lf 3539297)))) (node (node (node (lf 2483134469) (lf 126455380754443) (lf 2483134469) (lf 2483134469)) (node (lf 6644080675) (lf 11543511092) (lf 6644080675) (lf 6644080675)) (node (lf 125907840311491) (lf 1103490769752735756) (lf 125907840311491) (lf 125907840311491)) (node (lf 1666396739890462770) (lf 7453250299084138692628) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 385031) (lf 125357210992651) (lf 385031) (lf 385031)) (node (lf 102815948431523) (lf 102262634922036) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465223) (lf 5903624711100845686792) (lf 5436465223) (lf 5436465223)) (node (lf 3178773) (lf 7674737329858134196246) (lf 3178773) (lf 3178773))) (node (node (lf 10182836931262867980292) (lf 85767544438812) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3959840803) (lf 981884780768084022) (lf 3959840803) (lf 3959840803)) (node (lf 1558295504352788506) (lf 8560081958509419560968) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3350935) (lf 7453376406470775062560) (lf 3350935) (lf 3350935))) (node (node (lf 1279039888305635348) (lf 125354795335708) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 34638576148511) (lf 8053751880) (lf 34638576148511) (lf 34638576148511)) (node (lf 128108608643239) (lf 7453223273088327909388) (lf 128108608643239) (lf 128108608643239)) (node (lf 3449251) (lf 1044936280029069354) (lf 3449251) (lf 3449251)))) (node (node (node (lf 73735) (lf 119856096297012) (lf 73735) (lf 73735)) (node (lf 125905692565667) (lf 102266124894266) (lf 125905692565667) (lf 125905692565667)) (node (lf 12027736546106405347334) (lf 1103490771363348516) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 2105589) (lf 7674728321559367811092) (lf 2105589) (lf 2105589))) (node (node (lf 1433759) (lf 15704580168) (lf 1433759) (lf 1433759)) (node (lf 103915460059277) (lf 13690896436) (lf 103915460059277) (lf 103915460059277)) (node (lf 14966972615) (lf 6272568599774962565128) (lf 14966972615) (lf 14966972615)) (node (lf 3391773) (lf 828753601236353050) (lf 3391773) (lf 3391773))) (node (node (lf 100615985488019) (lf 864776894657495068) (lf 100615985488019) (lf 100615985488019)) (node (lf 65424633159703) (lf 981896881435787322) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510666272924) (lf 8560181037701221892104) (lf 121510666272924) (lf 121510666272924)) (node (lf 3293511) (lf 828759099465662500) (lf 3293511) (lf 3293511))) (node (node (lf 8117288054694580748428) (lf 11543707688) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12819292335) (lf 125358956970074) (lf 12819292335) (lf 12819292335)) (node (lf 7047274537) (lf 891813890684928012) (lf 7047274537) (lf 7047274537)) (node (lf 85765396856839) (lf 7674728336952530599984) (lf 85765396856839) (lf 85765396856839))))) (node (node (node (node (lf 155659) (lf 85771236081692) (lf 999913478834339920) (lf 155659)) (node (lf 10671579287) (lf 105558753935400) (lf 10671579287) (lf 10671579287)) (node (lf 141300197695665) (lf 15704457300) (lf 141300197695665) (lf 141300197695665)) (node (lf 1071985919098699946) (lf 7305586274501646270484) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 352267) (lf 125356539822091) (lf 352267) (lf 352267)) (node (lf 88859811120685952352403462) (lf 15704883284) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410416455883) (lf 134703731900490) (lf 120410416455883) (lf 120410416455883)) (node (lf 3227907) (lf 8560009908611962896406) (lf 3227907) (lf 3227907))) (node (node (lf 11879456905) (lf 119855827910746) (lf 11879456905) (lf 11879456905)) (node (lf 91277957943850287122169894) (lf 126459138850868) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5704933443) (lf 7305631303900850290696) (lf 5704933443) (lf 5704933443)) (node (lf 3195179) (lf 7305649331493499338784) (lf 3195179) (lf 3195179))) (node (node (lf 1319049) (lf 1026922980091314204) (lf 1319049) (lf 1319049)) (node (lf 32439015923739) (lf 105558754000960) (lf 32439015923739) (lf 32439015923739)) (node (lf 1859683) (lf 8191020978444014092300) (lf 1859683) (lf 1859683)) (node (lf 3490139) (lf 7674638259462424887334) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1335435) (lf 102266124582923) (lf 8560226106682844512324) (lf 1335435)) (node (lf 10625756967207516225552) (lf 119853210615848) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 13624713411) (lf 1103464381204840456) (lf 13624713411) (lf 13624713411)) (node (lf 7449944113) (lf 7231844334202947633172) (lf 7449944113) (lf 7449944113))) (node (node (lf 112711552835717) (lf 1035930175722176523) (lf 112711552835717) (lf 112711552835717)) (node (lf 57727649128485) (lf 100062001020980) (lf 57727649128485) (lf 57727649128485)) (node (lf 121509793849485) (lf 5534653800828964536328) (lf 121509793849485) (lf 121509793849485)) (node (lf 3178765) (lf 909828289865531414) (lf 3178765) (lf 3178765))) (node (node (lf 14161207443) (lf 15705342091) (lf 14161207443) (lf 14161207443)) (node (lf 106114751783085) (lf 981884780365283382) (lf 106114751783085) (lf 106114751783085)) (node (lf 1630359) (lf 7305658325498614562824) (lf 1630359) (lf 1630359)) (node (lf 3408183) (lf 891813892027105312) (lf 3408183) (lf 3408183))) (node (node (lf 120409073885339) (lf 1035940074951065628) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953559227) (lf 128655746138176) (lf 12953559227) (lf 12953559227)) (node (lf 1099005867797004484) (lf 7453178237092054122508) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3285391) (lf 7674737338654227218470) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9463472261) (lf 11543863416) (lf 9463472261) (lf 9463472261)) (node (lf 11476967587) (lf 11543707700) (lf 11476967587) (lf 11476967587)) (node (lf 1026932878448541828) (lf 1103478675795738646) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1859795) (lf 7453277320681902964756) (lf 1859795) (lf 1859795))) (node (node (lf 81605370723245044590002182) (lf 105562445381696) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129205167055019) (lf 981890277923356724) (lf 129205167055019) (lf 129205167055019)) (node (lf 6375989323) (lf 7010429355525432049672) (lf 6375989323) (lf 6375989323)) (node (lf 3211543) (lf 8191291199919214952470) (lf 3211543) (lf 3211543))) (node (node (lf 85771907383428) (lf 1035913683047612444) (lf 85771907383428) (lf 85771907383428)) (node (lf 12282388627) (lf 128655075049526) (lf 12282388627) (lf 12282388627)) (node (lf 122610245066955) (lf 909828288926007304) (lf 122610245066955) (lf 122610245066955)) (node (lf 3473729) (lf 7674755349754201849888) (lf 3473729) (lf 3473729))) (node (node (lf 88521223397525) (lf 1035953269090598940) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691405495) (lf 128657490919496) (lf 106115691405495) (lf 106115691405495)) (node (lf 131407143526599) (lf 7453232280287582666764) (lf 131407143526599) (lf 131407143526599)) (node (lf 3187075) (lf 7674737340853250474026) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122439) (lf 126450682724363) (lf 1122439) (lf 1122439)) (node (lf 1026915284114751620) (lf 105564659679296) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035941177349128326) (lf 1103478676869480486) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2007229) (lf 8560181044298291658772) (lf 2007229) (lf 2007229))) (node (node (lf 1187857) (lf 119860458373131) (lf 1187857) (lf 1187857)) (node (lf 846773498580123812) (lf 126457528238132) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 53331750412361) (lf 7305586267904576503816) (lf 53331750412361) (lf 53331750412361)) (node (lf 3178785) (lf 7305703371390492999706) (lf 3178785) (lf 3178785))) (node (node (lf 10134659209) (lf 981870486713958428) (lf 10134659209) (lf 10134659209)) (node (lf 101717107957927) (lf 112162669264954) (lf 101717107957927) (lf 101717107957927)) (node (lf 12913153249393756454942) (lf 8191291192222633558024) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162443) (lf 891813892295540772) (lf 3162443) (lf 3162443))) (node (node (lf 8117414157133615890572) (lf 4832264232) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 35738356162593) (lf 13691191392) (lf 35738356162593) (lf 35738356162593)) (node (lf 8121032745) (lf 7453340366678639755276) (lf 8121032745) (lf 8121032745)) (node (lf 837755296490422283) (lf 8560226095687728234544) (lf 837755296490422283) (lf 837755296490422283))))) (node (node (node (node (lf 548883) (lf 9060286504) (lf 7453367415764194721854) (lf 548883)) (node (lf 14966579351) (lf 15301410856) (lf 14966579351) (lf 14966579351)) (node (lf 9445602264933595545760) (lf 119854821277786) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1648378493358686254) (lf 6125012668180596998164) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1400971) (lf 128655074705419) (lf 1400971) (lf 1400971)) (node (lf 819750800901554310) (lf 119858311135322) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129207314784459) (lf 1103509464806129726) (lf 129207314784459) (lf 129207314784459)) (node (lf 3350935) (lf 828753600967917590) (lf 3350935) (lf 3350935))) (node (node (lf 14027202705) (lf 119854821228555) (lf 14027202705) (lf 14027202705)) (node (lf 16040468655) (lf 126451891093556) (lf 16040468655) (lf 16040468655)) (node (lf 1728659) (lf 8560009900915381501960) (lf 1728659) (lf 1728659)) (node (lf 3522863) (lf 7305658338692754096160) (lf 3522863) (lf 3522863))) (node (node (lf 1269787) (lf 8043645193033766928412) (lf 1269787) (lf 1269787)) (node (lf 1414162721943142426) (lf 128656552230976) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15772459235) (lf 5903633720499123699724) (lf 15772459235) (lf 15772459235)) (node (lf 3277151) (lf 891813892429758502) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597603) (lf 13691617291) (lf 8781695128555888640080) (lf 1597603)) (node (lf 10805813393) (lf 126451891093544) (lf 10805813393) (lf 10805813393)) (node (lf 14161600707) (lf 1103489669972656136) (lf 14161600707) (lf 14161600707)) (node (lf 663601) (lf 8781370836397368541204) (lf 663601) (lf 663601))) (node (node (lf 7527046280383705464964) (lf 105562176553024) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1400875) (lf 864793387331960884) (lf 1400875) (lf 1400875)) (node (lf 121509793800333) (lf 6493884492663606050824) (lf 121509793800333) (lf 121509793800333)) (node (lf 3293453) (lf 1071957876451164182) (lf 3293453) (lf 3293453))) (node (node (lf 1220629) (lf 128658296627302) (lf 1220629) (lf 1220629)) (node (lf 97318457409680) (lf 128656552149046) (lf 97318457409680) (lf 97318457409680)) (node (lf 14966907031) (lf 7305676339897124077576) (lf 14966907031) (lf 14966907031)) (node (lf 3391803) (lf 7231979448788838760480) (lf 3391803) (lf 3391803))) (node (node (lf 8043618172539944263818) (lf 85768350105628) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953559197) (lf 128655746334784) (lf 12953559197) (lf 12953559197)) (node (lf 1892455) (lf 6272613637970259607564) (lf 1892455) (lf 1892455)) (node (lf 3359091) (lf 8560199068592405823526) (lf 3359091) (lf 3359091)))) (node (node (node (lf 10000375941) (lf 102258474123275) (lf 10000375941) (lf 10000375941)) (node (lf 12013854883) (lf 981884785868357686) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 1103509462121775126) (lf 1630279) (lf 1630279)) (node (lf 2007269) (lf 882806691967041556) (lf 2007269) (lf 2007269))) (node (node (lf 1433745) (lf 9060384840) (lf 1433745) (lf 1433745)) (node (lf 8633913991695816810634) (lf 128655745876020) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7449862223) (lf 7674512142180183867400) (lf 7449862223) (lf 7449862223)) (node (lf 3326231) (lf 6125039693076896153626) (lf 3326231) (lf 3326231))) (node (node (lf 1252030384766599174) (lf 819749700650844188) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 29140480991253) (lf 1035927977907241014) (lf 29140480991253) (lf 29140480991253)) (node (lf 999920078253867210) (lf 1071957875511640072) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3178821) (lf 8781587015776552484896) (lf 3178821) (lf 3178821))) (node (node (lf 103914386186381) (lf 128653330415644) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691372703) (lf 126459138850888) (lf 106115691372703) (lf 106115691372703)) (node (lf 1071984270166999238) (lf 7010555458514021908492) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 9060024331) (lf 8781559999676346351658) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 1122313) (lf 15703900171) (lf 1122313) (lf 1122313)) (node (lf 25841275035683) (lf 105564659974208) (lf 25841275035683) (lf 25841275035683)) (node (lf 57729796874311) (lf 1103509463195516966) (lf 57729796874311) (lf 57729796874311)) (node (lf 17248936127) (lf 8781559987581718446100) (lf 17248936127) (lf 17248936127))) (node (node (lf 5435957261) (lf 126457528238091) (lf 5435957261) (lf 5435957261)) (node (lf 846773498580074636) (lf 6443139124) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 53331750363153) (lf 5903651732698609958920) (lf 53331750363153) (lf 53331750363153)) (node (lf 3326241) (lf 909828290133966874) (lf 3326241) (lf 3326241))) (node (node (lf 12416458903) (lf 85769960456220) (lf 12416458903) (lf 12416458903)) (node (lf 105015642841255) (lf 128655343386682) (lf 105015642841255) (lf 105015642841255)) (node (lf 14967070927) (lf 5682263784414951669772) (lf 14967070927) (lf 14967070927)) (node (lf 3178833) (lf 7305766427282834440228) (lf 3178833) (lf 3178833))) (node (node (lf 4228128799) (lf 15301247016) (lf 4228128799) (lf 4228128799)) (node (lf 175926222913568) (lf 15705145464) (lf 175926222913568) (lf 175926222913568)) (node (lf 15638249700) (lf 8781532961585907662860) (lf 15638249700) (lf 15638249700)) (node (lf 112160655245323) (lf 936853188446388286) (lf 112160655245323) (lf 112160655245323))))) (node (node (node (node (lf 1138821) (lf 126453166161960) (lf 8560181067388035842110) (lf 1138821)) (node (lf 35736342749213) (lf 15302492200) (lf 35736342749213) (lf 35736342749213)) (node (lf 1597507) (lf 128657491165274) (lf 1597507) (lf 1597507)) (node (lf 16040943823) (lf 7305604288900155785236) (lf 16040943823) (lf 16040943823))) (node (node (lf 9887580933094851559428) (lf 864793387331960843) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8486322024707295297670) (lf 15302230136) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8043708269824413548682) (lf 1103496271203270726) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3547567) (lf 7453250300183650320406) (lf 3547567) (lf 3547567))) (node (node (lf 1812111379) (lf 126452897726560) (lf 1812111379) (lf 1812111379)) (node (lf 12819226791) (lf 8043618185729653817398) (lf 12819226791) (lf 12819226791)) (node (lf 186922681647124) (lf 828752500516749320) (lf 186922681647124) (lf 186922681647124)) (node (lf 3309873) (lf 7453250305681208459296) (lf 3309873) (lf 3309873))) (node (node (lf 85231410240267290920763402) (lf 864776898415689756) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911276699) (lf 125357211156544) (lf 105015911276699) (lf 105015911276699)) (node (lf 15504007363) (lf 7674521151578461880332) (lf 15504007363) (lf 15504007363)) (node (lf 3408225) (lf 1044936279760633894) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1409359877) (lf 119858310889483) (lf 1409359877) (lf 1409359877)) (node (lf 864779649745649808) (lf 105564659515444) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 8338874188302428700867) (lf 1103509461182251016) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 974899) (lf 828753600833699860) (lf 974899) (lf 974899))) (node (node (lf 385041) (lf 105558753935371) (lf 385041) (lf 385041)) (node (lf 1342104577880973322) (lf 102261024309300) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 990904631520952460) (lf 7453115184498247565320) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3244303) (lf 7453367393773962166294) (lf 3244303) (lf 3244303))) (node (node (lf 29139004465157) (lf 15704612984) (lf 29139004465157) (lf 29139004465157)) (node (lf 3691421747) (lf 125356540067894) (lf 3691421747) (lf 3691421747)) (node (lf 50033349713947) (lf 7231916385199915925512) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211583) (lf 7305793446681575456800) (lf 3211583) (lf 3211583))) (node (node (lf 18143888236565) (lf 981870487116922908) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356244535) (lf 119852807913544) (lf 35738356244535) (lf 35738356244535)) (node (lf 61029808136231) (lf 7305631306099873546252) (lf 61029808136231) (lf 61029808136231)) (node (lf 3252619) (lf 7305703380186586021930) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221666949) (lf 13690634251) (lf 13221666949) (lf 13221666949)) (node (lf 8338730055520019054755) (lf 102266124697658) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630151012419) (lf 1103492970118201376) (lf 56630151012419) (lf 56630151012419)) (node (lf 206716307161192) (lf 1044936278552674324) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1695883) (lf 15301926984) (lf 1695883) (lf 1695883)) (node (lf 103915728511147) (lf 6443040820) (lf 103915728511147) (lf 103915728511147)) (node (lf 16040730831) (lf 5682272789415183171592) (lf 16040730831) (lf 16040730831)) (node (lf 3277083) (lf 7305631313796454940698) (lf 3277083) (lf 3277083))) (node (node (lf 1237139) (lf 128654404452380) (lf 1237139) (lf 1237139)) (node (lf 169328347742228) (lf 102261024423994) (lf 169328347742228) (lf 169328347742228)) (node (lf 999919527894007962) (lf 7674728314962298044424) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162439) (lf 7453232293481722200100) (lf 3162439) (lf 3162439))) (node (node (lf 121506840682637) (lf 13691617320) (lf 121506840682637) (lf 121506840682637)) (node (lf 105015911309471) (lf 13690994772) (lf 105015911309471) (lf 105015911309471)) (node (lf 1071983720075411622) (lf 7674638245168773726220) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 126452897726475) (lf 1044936280431722544) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 79791760605864921497911300) (lf 837769590141796363) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56628540153895) (lf 11543707720) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535120437257) (lf 1103486374122078256) (lf 44535120437257) (lf 44535120437257)) (node (lf 17181819070) (lf 828747003898052630) (lf 17181819070) (lf 17181819070))) (node (node (lf 3288604689) (lf 9060483156) (lf 3288604689) (lf 3288604689)) (node (lf 4228259887) (lf 119853210615860) (lf 4228259887) (lf 4228259887)) (node (lf 14027440332) (lf 7453178234893030866952) (lf 14027440332) (lf 14027440332)) (node (lf 3162407) (lf 7453340374375221149722) (lf 3162407) (lf 3162407))) (node (node (lf 1515671) (lf 8486322014807327686684) (lf 1515671) (lf 1515671)) (node (lf 855785096552530070) (lf 981886981401952314) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 14967070879) (lf 6272559594774731063308) (lf 14967070879) (lf 14967070879)) (node (lf 3375445) (lf 7674737337554715590692) (lf 3375445) (lf 3375445))) (node (node (lf 6375596059) (lf 864791188308672552) (lf 6375596059) (lf 6375596059)) (node (lf 106115691389105) (lf 15301607508) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407411962059) (lf 7674755338759085572108) (lf 131407411962059) (lf 131407411962059)) (node (lf 85770967449628) (lf 936856486981271620) (lf 85770967449628) (lf 85770967449628)))))) (node (node (node (node (node (lf 286725) (lf 128653330571292) (lf 936859785516154954) (lf 286725)) (node (lf 10805829783) (lf 102260219002920) (lf 10805829783) (lf 10805829783)) (node (lf 106115557171377) (lf 15705342036) (lf 106115557171377) (lf 106115557171377)) (node (lf 130857656139946) (lf 5682272796012252938260) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1138699) (lf 981884780365135883) (lf 1138699) (lf 1138699)) (node (lf 88859811084653856798556166) (lf 13691617400) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1486230763019452426) (lf 1103509463866605616) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 3162371) (lf 7305631311597431685142) (lf 3162371) (lf 3162371))) (node (node (lf 11879456909) (lf 15704612948) (lf 11879456909) (lf 11879456909)) (node (lf 4228243495) (lf 126450683084852) (lf 4228243495) (lf 4228243495)) (node (lf 14027423888) (lf 828750301493461000) (lf 14027423888) (lf 14027423888)) (node (lf 3326247) (lf 7674737332057157451802) (lf 3326247) (lf 3326247))) (node (node (lf 1220745) (lf 837755298235498524) (lf 1220745) (lf 1220745)) (node (lf 12886417590) (lf 1035930176930496570) (lf 12886417590) (lf 12886417590)) (node (lf 193520556818464) (lf 7305577262904345001996) (lf 193520556818464) (lf 193520556818464)) (node (lf 3359067) (lf 828759099599880230) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1335431) (lf 100067101294603) (lf 8191246189211708604484) (lf 1335431)) (node (lf 53330676293649) (lf 15301509160) (lf 53330676293649) (lf 53330676293649)) (node (lf 5570617411) (lf 15705342072) (lf 5570617411) (lf 5570617411)) (node (lf 909393) (lf 6272613642368306118676) (lf 909393) (lf 909393))) (node (node (lf 112711552868493) (lf 981886979388424203) (lf 112711552868493) (lf 112711552868493)) (node (lf 57727649128487) (lf 112162400288820) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912724082829) (lf 1103509466953613406) (lf 114912724082829) (lf 114912724082829)) (node (lf 3260681) (lf 7674638250666331865110) (lf 3260681) (lf 3260681))) (node (node (lf 14161191059) (lf 126459138850827) (lf 14161191059) (lf 14161191059)) (node (lf 4362477615) (lf 1026926280371077174) (lf 4362477615) (lf 4362477615)) (node (lf 1728663) (lf 828753600028393480) (lf 1728663) (lf 1728663)) (node (lf 3506485) (lf 7453277327278972731424) (lf 3506485) (lf 3506485))) (node (node (lf 120407194837147) (lf 128653330022428) (lf 120407194837147) (lf 120407194837147)) (node (lf 855787295844155546) (lf 1026940574693539904) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 128108474425509) (lf 828747003226963980) (lf 128108474425509) (lf 128108474425509)) (node (lf 3424615) (lf 7453367402570055188518) (lf 3424615) (lf 3424615)))) (node (node (node (lf 4630618117) (lf 15704883211) (lf 4630618117) (lf 4630618117)) (node (lf 2886000675) (lf 15302230068) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311429) (lf 1103509461450686476) (lf 125907840311429) (lf 125907840311429)) (node (lf 2007267) (lf 7010555462912068419604) (lf 2007267) (lf 2007267))) (node (node (lf 385055) (lf 1035933474257109003) (lf 385055) (lf 385055)) (node (lf 129204227498147) (lf 105557948629044) (lf 129204227498147) (lf 129204227498147)) (node (lf 6376005711) (lf 6124985639985762959368) (lf 6376005711) (lf 6376005711)) (node (lf 3195157) (lf 8560181045397803286550) (lf 3195157) (lf 3195157))) (node (node (lf 10182981046450943836164) (lf 981870486713860124) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3959840787) (lf 1026940574022451254) (lf 3959840787) (lf 3959840787)) (node (lf 122610379350219) (lf 855785093397463048) (lf 122610379350219) (lf 122610379350219)) (node (lf 3375425) (lf 7674737335355692335136) (lf 3375425) (lf 3375425))) (node (node (lf 1279039888305635340) (lf 1035913683048071196) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 96111964126363120197550110) (lf 119853210615880) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 131407277777095) (lf 7674584201973245181964) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473785) (lf 7453340383171314171946) (lf 3473785) (lf 3473785)))) (node (node (node (lf 188423) (lf 9060483124) (lf 188423) (lf 188423)) (node (lf 125905692565637) (lf 125356809224250) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027736546106338197510) (lf 1103496268921569316) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2105565) (lf 8781532965983954173972) (lf 2105565) (lf 2105565))) (node (node (lf 1695903) (lf 9060679752) (lf 1695903) (lf 1695903)) (node (lf 103915728511141) (lf 119860458373172) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040714439) (lf 6493929528659879837704) (lf 16040714439) (lf 16040714439)) (node (lf 3440925) (lf 7305658335394219212826) (lf 3440925) (lf 3440925))) (node (node (lf 12282159251) (lf 85766739230748) (lf 12282159251) (lf 12282159251)) (node (lf 11437512784544503578662) (lf 112162669068346) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1826911) (lf 7674755336560062316552) (lf 1826911) (lf 1826911)) (node (lf 3342663) (lf 7305703376888051138596) (lf 3342663) (lf 3342663))) (node (node (lf 8117414157133615939732) (lf 100059182432296) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12819292319) (lf 128657491853402) (lf 12819292319) (lf 12819292319)) (node (lf 66527500755017) (lf 909828289194442764) (lf 66527500755017) (lf 66527500755017)) (node (lf 85765396856843) (lf 7453376415266868084784) (lf 85765396856843) (lf 85765396856843))))) (node (node (node (node (lf 286731) (lf 9328558120) (lf 1044949475108126800) (lf 286731)) (node (lf 12819095707) (lf 1035933474257109032) (lf 12819095707) (lf 12819095707)) (node (lf 141300197630113) (lf 125358956085338) (lf 141300197630113) (lf 141300197630113)) (node (lf 1957999) (lf 7453160227091591118868) (lf 1957999) (lf 1957999))) (node (node (lf 614411) (lf 125356540518454) (lf 614411) (lf 614411)) (node (lf 100617059360931) (lf 11543707732) (lf 100617059360931) (lf 100617059360931)) (node (lf 129206509478091) (lf 134704134553680) (lf 129206509478091) (lf 129206509478091)) (node (lf 3252619) (lf 7305649325995941199894) (lf 3252619) (lf 3252619))) (node (node (lf 14026940553) (lf 125358956036107) (lf 14026940553) (lf 14026940553)) (node (lf 11879702699) (lf 15705342004) (lf 11879702699) (lf 11879702699)) (node (lf 6107586627) (lf 7453205256490795139080) (lf 6107586627) (lf 6107586627)) (node (lf 3244331) (lf 7453223284083444187168) (lf 3244331) (lf 3244331))) (node (node (lf 1515681) (lf 1053944577855537180) (lf 1515681) (lf 1515681)) (node (lf 1414164371814629418) (lf 125357211058240) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6913024067) (lf 8559955859918876213260) (lf 6913024067) (lf 6913024067)) (node (lf 3539291) (lf 8560081975002093977638) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1597579) (lf 102266125246522) (lf 8560226107782356140102) (lf 1597579)) (node (lf 10805829789) (lf 119854821228584) (lf 10805829789) (lf 10805829789)) (node (lf 14161584323) (lf 1103472077786349576) (lf 14161584323) (lf 14161584323)) (node (lf 7449747505) (lf 7305631310497920057364) (lf 7449747505) (lf 7449747505))) (node (node (lf 112711552966797) (lf 128655343837242) (lf 112711552966797) (lf 112711552966797)) (node (lf 57727112224777) (lf 125356539822132) (lf 57727112224777) (lf 57727112224777)) (node (lf 121510062301381) (lf 5682227753418909384712) (lf 121510062301381) (lf 121510062301381)) (node (lf 3195149) (lf 936849887629803542) (lf 3195149) (lf 3195149))) (node (node (lf 12013756563) (lf 15301804043) (lf 12013756563) (lf 12013756563)) (node (lf 106114751766673) (lf 125356539969590) (lf 106114751766673) (lf 106114751766673)) (node (lf 14967005383) (lf 7453232278088559411208) (lf 14967005383) (lf 14967005383)) (node (lf 3424567) (lf 909828290536620064) (lf 3424567) (lf 3424567))) (node (node (lf 120409073868947) (lf 128656551936028) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685107373) (lf 128658162843712) (lf 12685107373) (lf 12685107373)) (node (lf 1099005867797004452) (lf 7674539165976971395084) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3309935) (lf 8560181054193896308774) (lf 3309935) (lf 3309935)))) (node (node (node (lf 10000343173) (lf 100059182432267) (lf 10000343173) (lf 10000343173)) (node (lf 12013838499) (lf 837769597792239670) (lf 12013838499) (lf 12013838499)) (node (lf 125357547602052) (lf 134702523662358) (lf 125357547602052) (lf 125357547602052)) (node (lf 1859763) (lf 7674638249566820237332) (lf 1859763) (lf 1859763))) (node (node (lf 1187979) (lf 13691314248) (lf 1187979) (lf 1187979)) (node (lf 129205167022243) (lf 105559559241780) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449731147) (lf 7231790284410349322248) (lf 7449731147) (lf 7449731147)) (node (lf 3227927) (lf 8560226081394077073430) (lf 3227927) (lf 3227927))) (node (node (lf 1237015) (lf 128653329760284) (lf 1237015) (lf 1237015)) (node (lf 12550824099) (lf 1035953270835429430) (lf 12550824099) (lf 12550824099)) (node (lf 122610245066907) (lf 936849886690279432) (lf 122610245066907) (lf 122610245066907)) (node (lf 3506497) (lf 8191264183819008819232) (lf 3506497) (lf 3506497))) (node (node (lf 88521223397517) (lf 128658162548764) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691405487) (lf 119854821228616) (lf 106115691405487) (lf 106115691405487)) (node (lf 131407143526567) (lf 7674593209172499939340) (lf 131407143526567) (lf 131407143526567)) (node (lf 3219847) (lf 7674755355251759988778) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1237127) (lf 126453166161972) (lf 1237127) (lf 1237127)) (node (lf 125355399856260) (lf 981890283426496576) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535120453701) (lf 134702523793446) (lf 44535120453701) (lf 44535120453701)) (node (lf 1810621) (lf 8781541973183208931348) (lf 1810621) (lf 1810621))) (node (node (lf 1140957193) (lf 15302492295) (lf 1140957193) (lf 1140957193)) (node (lf 792728653582860428) (lf 15705145396) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465225) (lf 7453160220494521352200) (lf 5436465225) (lf 5436465225)) (node (lf 3211553) (lf 7453277323980437848090) (lf 3211553) (lf 3211553))) (node (node (lf 12416376981) (lf 85768349843484) (lf 12416376981) (lf 12416376981)) (node (lf 105015777091751) (lf 981886979388637242) (lf 105015777091751) (lf 105015777091751)) (node (lf 12913153249393756454942) (lf 8560226073697495678984) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195211) (lf 909828290805055524) (lf 3195211) (lf 3195211))) (node (node (lf 1302559) (lf 13690634280) (lf 1302559) (lf 1302559)) (node (lf 175926223028272) (lf 15705342156) (lf 175926223028272) (lf 175926223028272)) (node (lf 7047028777) (lf 7305793435686459179020) (lf 7047028777) (lf 7047028777)) (node (lf 837755301926486044) (lf 8781695110963702595632) (lf 837755301926486044) (lf 837755301926486044))))) (node (node (node (node (lf 548899) (lf 13691314216) (lf 7674728344649111994430) (lf 548899)) (node (lf 14966841503) (lf 126450682888232) (lf 14966841503) (lf 14966841503)) (node (lf 9445602264933595480224) (lf 128658163056730) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16040943847) (lf 6272586620770541846548) (lf 16040943847) (lf 16040943847))) (node (node (lf 1663115) (lf 128655075401782) (lf 1663115) (lf 1663115)) (node (lf 1035923583015338118) (lf 15302230112) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129206509461699) (lf 1103490773510832196) (lf 129206509461699) (lf 129206509461699)) (node (lf 3449251) (lf 7305658333195195957270) (lf 3449251) (lf 3449251))) (node (node (lf 7674638256168252833928) (lf 119856096542810) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11745452199) (lf 15704457268) (lf 11745452199) (lf 11745452199)) (node (lf 14698569923) (lf 8781370829800298774536) (lf 14698569923) (lf 14698569923)) (node (lf 3178801) (lf 7453232291282698944544) (lf 3178801) (lf 3178801))) (node (node (lf 32437673631771) (lf 1026926278626246684) (lf 32437673631771) (lf 32437673631771)) (node (lf 105016045559979) (lf 112163071918144) (lf 105016045559979) (lf 105016045559979)) (node (lf 15369789635) (lf 6493929530858903093260) (lf 15369789635) (lf 15369789635)) (node (lf 3318163) (lf 909828290939273254) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 13691617419) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12953329821) (lf 15704457256) (lf 12953329821) (lf 12953329821)) (node (lf 15235342531) (lf 1103490769484300296) (lf 15235342531) (lf 15235342531)) (node (lf 7047094321) (lf 7305649324896429572116) (lf 7047094321) (lf 7047094321))) (node (node (lf 7527046286980775231620) (lf 112163071459339) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 32438747488291) (lf 112162668757044) (lf 32438747488291) (lf 32438747488291)) (node (lf 990906280989769924) (lf 828739306377019400) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 3326221) (lf 7453340372176197894166) (lf 3326221) (lf 3326221))) (node (node (lf 29139004465171) (lf 126451891093515) (lf 29139004465171) (lf 29139004465171)) (node (lf 105564995960976) (lf 112162400829494) (lf 105564995960976) (lf 105564995960976)) (node (lf 122059885166742) (lf 7453250292487068925960) (lf 122059885166742) (lf 122059885166742)) (node (lf 3440955) (lf 7305766425083811184672) (lf 3440955) (lf 3440955))) (node (node (lf 8043618171440365453450) (lf 125354795237404) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12684992669) (lf 119860458373192) (lf 12684992669) (lf 12684992669)) (node (lf 61029942616135) (lf 6493974566855176880140) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391859) (lf 8781559997477323096102) (lf 3391859) (lf 3391859)))) (node (node (node (lf 11074117765) (lf 102263909990452) (lf 11074117765) (lf 11074117765)) (node (lf 15235080355) (lf 1035927981396901942) (lf 15235080355) (lf 15235080355)) (node (lf 43435608825923) (lf 1103490770692259866) (lf 43435608825923) (lf 43435608825923)) (node (lf 8121147495) (lf 891813891221798932) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695889) (lf 5637734411) (lf 1695889) (lf 1695889)) (node (lf 8633913990596238000266) (lf 105561169854516) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14027448523) (lf 8191020976244990836744) (lf 14027448523) (lf 14027448523)) (node (lf 3162395) (lf 6272613645666841002010) (lf 3162395) (lf 3162395))) (node (node (lf 1252030385236402182) (lf 837764099160358940) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 169328347856932) (lf 128655075246134) (lf 169328347856932) (lf 169328347856932)) (node (lf 999920078253867162) (lf 7453340364479616499720) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195205) (lf 6494001601647080685604) (lf 3195205) (lf 3195205))) (node (node (lf 121506572230797) (lf 11543150632) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953575607) (lf 15705342024) (lf 12953575607) (lf 12953575607)) (node (lf 1071984270166999206) (lf 7231916387398939181068) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 105562176487435) (lf 891813893100847152) (lf 105562176487435) (lf 105562176487435)))) (node (node (node (lf 40134926016521) (lf 15704612916) (lf 40134926016521) (lf 40134926016521)) (node (lf 30239321546787) (lf 11543412808) (lf 30239321546787) (lf 30239321546787)) (node (lf 44535120453641) (lf 1103478677137915946) (lf 44535120453641) (lf 44535120453641)) (node (lf 17248805055) (lf 8560226080294565445652) (lf 17248805055) (lf 17248805055))) (node (node (lf 2214731785) (lf 15705145355) (lf 2214731785) (lf 2214731785)) (node (lf 1433647) (lf 15301509172) (lf 1433647) (lf 1433647)) (node (lf 5436416017) (lf 6125012661583527231496) (lf 5436416017) (lf 5436416017)) (node (lf 3178789) (lf 936849887898239002) (lf 3178789) (lf 3178789))) (node (node (lf 1319063) (lf 6863008536317934354460) (lf 1319063) (lf 1319063)) (node (lf 100617327796375) (lf 102262635135034) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827035) (lf 5903624713299868942348) (lf 1827035) (lf 1827035)) (node (lf 3211601) (lf 7453340379872779288612) (lf 3211601) (lf 3211601))) (node (node (lf 6375612447) (lf 126450682724392) (lf 6375612447) (lf 6375612447)) (node (lf 106115691421881) (lf 119853210615892) (lf 106115691421881) (lf 106115691421881)) (node (lf 15638249700) (lf 7453376395475658784780) (lf 15638249700) (lf 15638249700)) (node (lf 85770967351324) (lf 1044939579503476798) (lf 85770967351324) (lf 85770967351324))))) (node (node (node (node (lf 1204357) (lf 15704612904) (lf 7674755366246876266558) (lf 1204357)) (node (lf 53328528793629) (lf 15705145384) (lf 53328528793629) (lf 53328528793629)) (node (lf 4765294659) (lf 15301804128) (lf 4765294659) (lf 4765294659)) (node (lf 16040943791) (lf 7453178241490100633620) (lf 16040943791) (lf 16040943791))) (node (node (lf 1206973497100812292) (lf 102263641669690) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 26940786663461) (lf 126455380901990) (lf 26940786663461) (lf 26940786663461)) (node (lf 8634004080183119200394) (lf 1103509465343000646) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 3383707) (lf 7010555464011580047382) (lf 3383707) (lf 3383707))) (node (node (lf 1812127763) (lf 126450683084811) (lf 1812127763) (lf 1812127763)) (node (lf 16040452263) (lf 837769592691966006) (lf 16040452263) (lf 16040452263)) (node (lf 1531270608053633044) (lf 7453223270889304653832) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3375413) (lf 828759099197227040) (lf 3375413) (lf 3375413))) (node (node (lf 85232590831888008332066826) (lf 85767544700956) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911211163) (lf 1035933474257272896) (lf 105015911211163) (lf 105015911211163)) (node (lf 15504007331) (lf 8781325796003048243212) (lf 15504007331) (lf 15504007331)) (node (lf 3440993) (lf 1071957877524906022) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2483101701) (lf 119858311290970) (lf 2483101701) (lf 2483101701)) (node (lf 1335331) (lf 13691617332) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 1103512759717183496) (lf 1613893) (lf 1613893)) (node (lf 811091) (lf 7305658332095684329492) (lf 811091) (lf 811091))) (node (node (lf 647185) (lf 105562445086784) (lf 647185) (lf 647185)) (node (lf 10994520702000933650442) (lf 125356808290356) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 990906280989720716) (lf 7674476113383164837896) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 3260687) (lf 7674728322658879438870) (lf 3260687) (lf 3260687))) (node (node (lf 46731190509573) (lf 85765396955164) (lf 46731190509573) (lf 46731190509573)) (node (lf 3959857203) (lf 1035927976699134006) (lf 3959857203) (lf 3959857203)) (node (lf 1558297154224275530) (lf 7305703361494888349704) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244351) (lf 7674728328156437577760) (lf 3244351) (lf 3244351))) (node (node (lf 18143888236557) (lf 1026940572277620764) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356244527) (lf 6443139144) (lf 35738356244527) (lf 35738356244527)) (node (lf 108203214782563847118798918) (lf 7453205258689818394636) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375481) (lf 7453277332776530870314) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13221798021) (lf 5637570571) (lf 13221798021) (lf 13221798021)) (node (lf 1351717) (lf 112162669690938) (lf 1351717) (lf 1351717)) (node (lf 12027628456416746422278) (lf 1103509462792863776) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 206716307161192) (lf 7305766418486741418004) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1302663) (lf 15301410827) (lf 1302663) (lf 1302663)) (node (lf 97318390292621) (lf 15301410868) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893198023) (lf 5903633718300100444168) (lf 13893198023) (lf 13893198023)) (node (lf 3293467) (lf 7453205266386399789082) (lf 3293467) (lf 3293467))) (node (node (lf 12282224791) (lf 94568469954588) (lf 12282224791) (lf 12282224791)) (node (lf 1499191) (lf 125356808405050) (lf 1499191) (lf 1499191)) (node (lf 14832853197) (lf 8560172030501967134728) (lf 14832853197) (lf 14832853197)) (node (lf 3211591) (lf 7674593222366639472676) (lf 3211591) (lf 3211591))) (node (node (lf 103914386137229) (lf 11543412776) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819325111) (lf 15302492244) (lf 12819325111) (lf 12819325111)) (node (lf 1908841) (lf 8560081960708442816524) (lf 1908841) (lf 1908841)) (node (lf 85771235426332) (lf 7305766433879904206896) (lf 85771235426332) (lf 85771235426332)))) (node (node (node (lf 9740205152082650513412) (lf 837769595577647158) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 30239724199971) (lf 13691617364) (lf 30239724199971) (lf 30239724199971)) (node (lf 57729259970569) (lf 1103489672657010736) (lf 57729259970569) (lf 57729259970569)) (node (lf 17181687998) (lf 7305604289999667413014) (lf 17181687998) (lf 17181687998))) (node (node (lf 5436088337) (lf 9328918612) (lf 5436088337) (lf 5436088337)) (node (lf 7449485359) (lf 125358956036148) (lf 7449485359) (lf 7449485359)) (node (lf 114912791199888) (lf 7674539163777948139528) (lf 114912791199888) (lf 114912791199888)) (node (lf 3211559) (lf 7305793443383040573466) (lf 3211559) (lf 3211559))) (node (node (lf 10805747849) (lf 1053942378832248860) (lf 10805747849) (lf 10805747849)) (node (lf 828762948696850582) (lf 125356808601658) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1827023) (lf 6493920523659648335884) (lf 1827023) (lf 1827023)) (node (lf 3391829) (lf 7674755351953225105444) (lf 3391829) (lf 3391829))) (node (node (lf 4228112407) (lf 100062001020968) (lf 4228112407) (lf 4228112407)) (node (lf 106115691389089) (lf 126450683084884) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407411962027) (lf 8191264172823892541452) (lf 131407411962027) (lf 131407411962027)) (node (lf 125354794778631) (lf 1044942878038360132) (lf 125354794778631) (lf 125354794778631)))))) (node (node (node (node (node (lf 548869) (lf 85770967646236) (lf 1044946176573243466) (lf 548869)) (node (lf 12819112095) (lf 981886979388424232) (lf 12819112095) (lf 12819112095)) (node (lf 106115557105825) (lf 15301804116) (lf 106115557105825) (lf 106115557105825)) (node (lf 130857655943338) (lf 5903633724897170210836) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 106507) (lf 981884783653765174) (lf 106507) (lf 106507)) (node (lf 88859811120682653817520134) (lf 11543511124) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1486237360290619402) (lf 1103512762401538096) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 3187075) (lf 7453205264187376533526) (lf 3187075) (lf 3187075))) (node (node (lf 14026940557) (lf 8053751815) (lf 14026940557) (lf 14026940557)) (node (lf 7449468967) (lf 15704260660) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 7010483398720960593928) (lf 1728595) (lf 1728595)) (node (lf 3457321) (lf 7674755346455666966554) (lf 3457321) (lf 3457321))) (node (node (lf 1515669) (lf 8043618171436002656284) (lf 1515669) (lf 1515669)) (node (lf 1531963) (lf 128655343681594) (lf 1531963) (lf 1531963)) (node (lf 1585320401457250336) (lf 7453151215494289850380) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3391835) (lf 7305703377987562766374) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597575) (lf 100067101990966) (lf 8560181070686570725444) (lf 1597575)) (node (lf 10625612834976808796176) (lf 15704162344) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 6644359235) (lf 128658296471654) (lf 6644359235) (lf 6644359235)) (node (lf 909361) (lf 828750302298767380) (lf 909361) (lf 909361))) (node (node (lf 95118293049477) (lf 981886982677020730) (lf 95118293049477) (lf 95118293049477)) (node (lf 57727112241161) (lf 100061195714612) (lf 57727112241161) (lf 57727112241161)) (node (lf 121509793849541) (lf 1103512766159634536) (lf 121509793849541) (lf 121509793849541)) (node (lf 3293449) (lf 8560081966206000955414) (lf 3293449) (lf 3293449))) (node (node (lf 10403111059) (lf 126459139154022) (lf 10403111059) (lf 10403111059)) (node (lf 4362477609) (lf 8486367065097252634678) (lf 4362477609) (lf 4362477609)) (node (lf 1827015) (lf 7010510420318724866056) (lf 1827015) (lf 1827015)) (node (lf 3522869) (lf 7674638256163890004000) (lf 3522869) (lf 3522869))) (node (node (lf 102814874558611) (lf 85769960620060) (lf 102814874558611) (lf 102814874558611)) (node (lf 846779546229620890) (lf 1053962172457762880) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 125909316706469) (lf 7010456379322219577356) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457383) (lf 7674728331454972461094) (lf 3457383) (lf 3457383)))) (node (node (node (lf 2483200005) (lf 15704883339) (lf 2483200005) (lf 2483200005)) (node (lf 6644129827) (lf 126455380754484) (lf 6644129827) (lf 6644129827)) (node (lf 125358017388738) (lf 1103492969312894996) (lf 125358017388738) (lf 125358017388738)) (node (lf 2007251) (lf 7231916391796985692180) (lf 2007251) (lf 2007251))) (node (node (lf 647199) (lf 128655745875979) (lf 647199) (lf 647199)) (node (lf 129205167038635) (lf 112163071459380) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449747535) (lf 6493920521460625080328) (lf 7449747535) (lf 7449747535)) (node (lf 3227925) (lf 8781541974282720559126) (lf 3227925) (lf 3227925))) (node (node (lf 10537312403) (lf 85768349745180) (lf 10537312403) (lf 10537312403)) (node (lf 12550856883) (lf 981884782378696758) (lf 12550856883) (lf 12550856883)) (node (lf 121510733439179) (lf 882806691161735176) (lf 121510733439179) (lf 121510733439179)) (node (lf 3408193) (lf 8560181050895361425440) (lf 3408193) (lf 3408193))) (node (node (lf 1279038238836817932) (lf 128653330219036) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11732417495893935505438) (lf 125358956036168) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 131407277777063) (lf 828753600296828940) (lf 131407277777063) (lf 131407277777063)) (node (lf 3506553) (lf 7453367404769078444074) (lf 3506553) (lf 3506553)))) (node (node (node (lf 319495) (lf 9328918580) (lf 319495) (lf 319495)) (node (lf 94569074278532) (lf 128655344107578) (lf 94569074278532) (lf 94569074278532)) (node (lf 15503777987) (lf 1103509463061299236) (lf 15503777987) (lf 15503777987)) (node (lf 2105533) (lf 7453376399873705295892) (lf 2105533) (lf 2105533))) (node (node (lf 1695919) (lf 9329115208) (lf 1695919) (lf 1695919)) (node (lf 97318390243469) (lf 13690994740) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845519) (lf 828744803935240200) (lf 16040845519) (lf 16040845519)) (node (lf 3490077) (lf 7453232287984164061210) (lf 3490077) (lf 3490077))) (node (node (lf 12282224791) (lf 112160655441948) (lf 12282224791) (lf 12282224791)) (node (lf 11437512784544503578646) (lf 125358017298490) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332690034767) (lf 8191264170624869285896) (lf 53332690034767) (lf 53332690034767)) (node (lf 3457353) (lf 7674638258362913259556) (lf 3457353) (lf 3457353))) (node (node (lf 8117414157133615939724) (lf 102258474123304) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7084410014100092207262) (lf 119860458618970) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 66527500754985) (lf 936849886958714892) (lf 66527500754985) (lf 66527500754985)) (node (lf 819740903416971292) (lf 7674737344151785357360) (lf 819740903416971292) (lf 819740903416971292))))) (node (node (node (node (lf 548875) (lf 100059182333963) (lf 1071984267011932264) (lf 548875)) (node (lf 14966579355) (lf 13690798120) (lf 14966579355) (lf 14966579355)) (node (lf 7121298999747529801888) (lf 1035947767908532314) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7449927759) (lf 7674521155976508391444) (lf 7449927759) (lf 7449927759))) (node (node (lf 1155211) (lf 1035927976698888203) (lf 1155211) (lf 1155211)) (node (lf 127005875298467) (lf 119858310938714) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410282221763) (lf 134705745166440) (lf 120410282221763) (lf 120410282221763)) (node (lf 3318163) (lf 7453223278585886048278) (lf 3318163) (lf 3318163))) (node (node (lf 11879587985) (lf 1035947767908483083) (lf 11879587985) (lf 11879587985)) (node (lf 11879702695) (lf 15301804084) (lf 11879702695) (lf 11879702695)) (node (lf 1794259) (lf 7674566185375712411656) (lf 1794259) (lf 1794259)) (node (lf 3260715) (lf 7674584212968361459744) (lf 3260715) (lf 3260715))) (node (node (lf 1515657) (lf 837755300651417628) (lf 1515657) (lf 1515657)) (node (lf 1414164371814629402) (lf 112163071623232) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6913024035) (lf 8781316788803793485836) (lf 6913024035) (lf 6913024035)) (node (lf 3162463) (lf 855785095410728998) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1335443) (lf 105564659515403) (lf 8781587036667273412678) (lf 1335443)) (node (lf 106113677910173) (lf 126459138850856) (lf 106113677910173) (lf 106113677910173)) (node (lf 15235326147) (lf 1103473177297993736) (lf 15235326147) (lf 15235326147)) (node (lf 860241) (lf 7453205263087864905748) (lf 860241) (lf 860241))) (node (node (lf 6346382602072256233604) (lf 102262634921995) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 57727649128457) (lf 128655074705460) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912724033677) (lf 5903588682303826657288) (lf 114912724033677) (lf 114912724033677)) (node (lf 3244301) (lf 999900282413105174) (lf 3244301) (lf 3244301))) (node (node (lf 14161240211) (lf 15301959800) (lf 14161240211) (lf 14161240211)) (node (lf 864788446912544912) (lf 1035927976699035702) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14967005335) (lf 7674593206973476683784) (lf 14967005335) (lf 14967005335)) (node (lf 3522871) (lf 936849888300892192) (lf 3522871) (lf 3522871))) (node (node (lf 6862900449933387776138) (lf 112160655999004) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12685107357) (lf 125357211451456) (lf 12685107357) (lf 12685107357)) (node (lf 1099004218327990436) (lf 6051252709085342334988) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3457393) (lf 7674755353052736733222) (lf 3457393) (lf 3457393)))) (node (node (node (lf 11074084997) (lf 100064886702132) (lf 11074084997) (lf 11074084997)) (node (lf 15235063971) (lf 112162401255478) (lf 15235063971) (lf 15235063971)) (node (lf 1026932878448541828) (lf 1103489670912180246) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1728691) (lf 8560081965106489327636) (lf 1728691) (lf 1728691))) (node (node (lf 1187975) (lf 13691347016) (lf 1187975) (lf 1187975)) (node (lf 6862972516324592599178) (lf 125357210992692) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6375989319) (lf 7305577260705321746440) (lf 6375989319) (lf 6375989319)) (node (lf 3277079) (lf 8781587010278994346006) (lf 3277079) (lf 3277079))) (node (node (lf 10256632915856606773254) (lf 85769960357916) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12550824083) (lf 128658162761782) (lf 12550824083) (lf 12550824083)) (node (lf 122610245001371) (lf 999900281473581064) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522881) (lf 8781559994178788212768) (lf 3522881) (lf 3522881))) (node (node (lf 86322065875085) (lf 125354795532316) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691405471) (lf 15301607496) (lf 106115691405471) (lf 106115691405471)) (node (lf 127008828350631) (lf 7453250294686092181516) (lf 127008828350631) (lf 127008828350631)) (node (lf 3416479) (lf 8191264189316566958122) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1368199) (lf 15703900167) (lf 1368199) (lf 1368199)) (node (lf 125355869642884) (lf 125357211877440) (lf 125355869642884) (lf 125355869642884)) (node (lf 57729259987013) (lf 1103490771497566246) (lf 57729259987013) (lf 57729259987013)) (node (lf 140753864720572) (lf 7674755343157132083220) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 2214731789) (lf 15302492171) (lf 2214731789) (lf 2214731789)) (node (lf 846773498580123788) (lf 13691191348) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6510223439) (lf 7674521149379438624776) (lf 6510223439) (lf 6510223439)) (node (lf 3244321) (lf 855785094605422618) (lf 3244321) (lf 3244321))) (node (node (lf 1237141) (lf 125354794975260) (lf 1237141) (lf 1237141)) (node (lf 105015777091735) (lf 102261024522298) (lf 105015777091735) (lf 105015777091735)) (node (lf 1576312652513787934) (lf 8781587002582412951560) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3244363) (lf 936849888569327652) (lf 3244363) (lf 3244363))) (node (node (lf 2214846491) (lf 119852807651368) (lf 2214846491) (lf 2214846491)) (node (lf 175926223028256) (lf 15302492280) (lf 175926223028256) (lf 175926223028256)) (node (lf 66527500509225) (lf 7453367388276404027404) (lf 66527500509225) (lf 66527500509225)) (node (lf 864776899690758172) (lf 891817192172601406) (lf 864776899690758172) (lf 864776899690758172))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060483112) (lf 7453376422963449479230) (lf 77978150488493595035746308)) (node (lf 8191210140627843104918) (lf 15704064040) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9445602264933327044768) (lf 125358956281946) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 131407411994831) (lf 828747003763834900) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1155085) (lf 100063611633675) (lf 1155085) (lf 1155085)) (node (lf 1035927981061849222) (lf 11543707744) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129207314800843) (lf 1103496271069052996) (lf 129207314800843) (lf 129207314800843)) (node (lf 3482023) (lf 7453232285785140805654) (lf 3482023) (lf 3482023))) (node (node (lf 1204243) (lf 15301927008) (lf 1204243) (lf 1204243)) (node (lf 12819226795) (lf 918836590779252790) (lf 12819226795) (lf 12819226795)) (node (lf 14698569875) (lf 6125057697579801018376) (lf 14698569875) (lf 14698569875)) (node (lf 3244337) (lf 7674593220167616217120) (lf 3244337) (lf 3244337))) (node (node (lf 50031738724379) (lf 8486367050803601473564) (lf 50031738724379) (lf 50031738724379)) (node (lf 103916399583387) (lf 981890277923520576) (lf 103916399583387) (lf 103916399583387)) (node (lf 15369789603) (lf 7305586270103599759372) (lf 15369789603) (lf 15369789603)) (node (lf 3342687) (lf 936849888703545382) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1089541) (lf 11543412747) (lf 1089541) (lf 1089541)) (node (lf 106113677893777) (lf 100067101294644) (lf 106113677893777) (lf 106113677893777)) (node (lf 14161633475) (lf 1103492968507588616) (lf 14161633475) (lf 14161633475)) (node (lf 1657385142991847472) (lf 7453223277486374420500) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 139275) (lf 105558753935367) (lf 139275) (lf 139275)) (node (lf 10994520702000933650442) (lf 102260219002932) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 936861435992506508) (lf 7231754255613330292744) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3162383) (lf 7674701301061115166742) (lf 3162383) (lf 3162383))) (node (node (lf 46731190509587) (lf 126453166309478) (lf 46731190509587) (lf 46731190509587)) (node (lf 105564995944592) (lf 981884780365381686) (lf 105564995944592) (lf 105564995944592)) (node (lf 1794139) (lf 7674611221371986198536) (lf 1794139) (lf 1794139)) (node (lf 3506491) (lf 7453340377673756033056) (lf 3506491) (lf 3506491))) (node (node (lf 8043618172539877081226) (lf 128653330120732) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 864795044787617948) (lf 15302492232) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 61029942616103) (lf 828750301761896460) (lf 61029942616103) (lf 61029942616103)) (node (lf 3506547) (lf 8560226090190170095654) (lf 3506547) (lf 3506547)))) (node (node (node (lf 13221601413) (lf 105557411659787) (lf 13221601413) (lf 13221601413)) (node (lf 12013887651) (lf 128655075672118) (lf 12013887651) (lf 12013887651)) (node (lf 56629748359235) (lf 1103492969715548186) (lf 56629748359235) (lf 56629748359235)) (node (lf 8121147447) (lf 909828289731313684) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302667) (lf 119855827861576) (lf 1302667) (lf 1302667)) (node (lf 8633913991695749628042) (lf 5637734452) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14027448519) (lf 8559955857719852957704) (lf 14027448519) (lf 14027448519)) (node (lf 3195163) (lf 828750302701420570) (lf 3195163) (lf 3195163))) (node (node (lf 10256632915856606773254) (lf 864785696924631068) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 169328347856916) (lf 864793388674187322) (lf 169328347856916) (lf 169328347856916)) (node (lf 999920078253801626) (lf 7674701293364533772296) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3227973) (lf 828753601907441700) (lf 3227973) (lf 3227973))) (node (node (lf 88521223348365) (lf 102266124582952) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953575599) (lf 15301804104) (lf 12953575599) (lf 12953575599)) (node (lf 1044962122311188646) (lf 7305703363693911605260) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 13691314187) (lf 909828291610361904) (lf 13691314187) (lf 13691314187)))) (node (node (node (lf 9740061023700435124228) (lf 8053489675) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 30239724216359) (lf 119858310889544) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259986953) (lf 1103492970789290026) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040845503) (lf 8781587009179482718228) (lf 16040845503) (lf 16040845503))) (node (node (lf 3288473609) (lf 15705145483) (lf 3288473609) (lf 3288473609)) (node (lf 3288719403) (lf 15704162356) (lf 3288719403) (lf 3288719403)) (node (lf 6510223377) (lf 828747002958528520) (lf 6510223377) (lf 6510223377)) (node (lf 3195173) (lf 999900282681540634) (lf 3195173) (lf 3195173))) (node (node (lf 12416376969) (lf 7084369465202851627036) (lf 12416376969) (lf 12416376969)) (node (lf 105015642742935) (lf 981886979791339578) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967070879) (lf 6051198665889813790732) (lf 14967070879) (lf 14967070879)) (node (lf 3244369) (lf 7453367401470543560740) (lf 3244369) (lf 3244369))) (node (node (lf 2080595991) (lf 15703900200) (lf 2080595991) (lf 2080595991)) (node (lf 106115691421873) (lf 125358956036180) (lf 106115691421873) (lf 106115691421873)) (node (lf 1908966) (lf 7674737324360576057356) (lf 1908966) (lf 1908966)) (node (lf 85771235786780) (lf 891820490707484740) (lf 85771235786780) (lf 85771235786780))))) (node (node (node (node (lf 1335429) (lf 9060679720) (lf 8191264200311683235902) (lf 1335429)) (node (lf 53330676293663) (lf 13691191336) (lf 53330676293663) (lf 53330676293663)) (node (lf 5033730115) (lf 126451891093600) (lf 5033730115) (lf 5033730115)) (node (lf 16040911055) (lf 7674539170375017906196) (lf 16040911055) (lf 16040911055))) (node (node (lf 1206980094371930122) (lf 112162668757003) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 22542605918217) (lf 15704883320) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634058124478159274122) (lf 1103509465611436106) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 3178761) (lf 7231916392896497319958) (lf 3178761) (lf 3178761))) (node (node (lf 10134659219) (lf 15704260619) (lf 10134659219) (lf 10134659219)) (node (lf 16040583343) (lf 1026922981836144694) (lf 16040583343) (lf 16040583343)) (node (lf 186922681532436) (lf 8560027915313891016712) (lf 186922681532436) (lf 186922681532436)) (node (lf 3391797) (lf 7010555469509138186272) (lf 3391797) (lf 3391797))) (node (node (lf 85232590957989897477251082) (lf 981870486714122268) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 102816351084699) (lf 128655746039872) (lf 102816351084699) (lf 102816351084699)) (node (lf 15772442819) (lf 6051225687487578062860) (lf 15772442819) (lf 15772442819)) (node (lf 3490145) (lf 7305766428382346068006) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630585349) (lf 11543830624) (lf 4630585349) (lf 4630585349)) (node (lf 2617548835) (lf 11543412788) (lf 2617548835) (lf 2617548835)) (node (lf 46734143692867) (lf 1103463281961631756) (lf 46734143692867) (lf 46734143692867)) (node (lf 811059) (lf 7453232284685629177876) (lf 811059) (lf 811059))) (node (node (lf 253963) (lf 981890281211904064) (lf 253963) (lf 253963)) (node (lf 102816082665643) (lf 1035930175722176564) (lf 102816082665643) (lf 102816082665643)) (node (lf 1695823) (lf 5534689829625983565832) (lf 1695823) (lf 1695823)) (node (lf 3293455) (lf 8781532967083465801750) (lf 3293455) (lf 3293455))) (node (node (lf 46732801187861) (lf 837755296490520604) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187619) (lf 128655074951222) (lf 3557187619) (lf 3557187619)) (node (lf 1558297154224275482) (lf 7453277314084833198088) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277119) (lf 8191237162221244547104) (lf 3277119) (lf 3277119))) (node (node (lf 15944730714125) (lf 1053962170041843740) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244511) (lf 15301509192) (lf 35738356244511) (lf 35738356244511)) (node (lf 108203214782563847118798886) (lf 7674566187574735667212) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408249) (lf 8560081977201117233194) (lf 3408249) (lf 3408249)))) (node (node (node (lf 7231862348606289805445) (lf 9328820276) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 29139809902627) (lf 102266124795962) (lf 29139809902627) (lf 29139809902627)) (node (lf 98531217785703672605851654) (lf 1103473179177041956) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 25233924214) (lf 7453340371076686266388) (lf 25233924214) (lf 25233924214))) (node (node (lf 1433735) (lf 15301959752) (lf 1433735) (lf 1433735)) (node (lf 103915460059301) (lf 15704064052) (lf 103915460059301) (lf 103915460059301)) (node (lf 14966972619) (lf 6051207670890045292552) (lf 14966972619) (lf 14966972619)) (node (lf 3326235) (lf 7674566195271317061658) (lf 3326235) (lf 3326235))) (node (node (lf 1302679) (lf 819740897712701468) (lf 1302679) (lf 1302679)) (node (lf 30239992635415) (lf 102262635036730) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832853149) (lf 7453376393276635529224) (lf 14832853149) (lf 14832853149)) (node (lf 3227975) (lf 8560036937906308562980) (lf 3227975) (lf 3227975))) (node (node (lf 121506572181645) (lf 15302230056) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819325103) (lf 15705145428) (lf 12819325103) (lf 12819325103)) (node (lf 8121032807) (lf 855785093665898508) (lf 8121032807) (lf 8121032807)) (node (lf 94568469200907) (lf 7453340386469849055280) (lf 94568469200907) (lf 94568469200907)))) (node (node (node (lf 9740205152083120300038) (lf 864791188308672523) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 56628003266595) (lf 119860459044954) (lf 56628003266595) (lf 56628003266595)) (node (lf 57729796874249) (lf 1103490772168654896) (lf 57729796874249) (lf 57729796874249)) (node (lf 140753462083774) (lf 7453178242589612261398) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 5436219409) (lf 15301509131) (lf 5436219409) (lf 5436219409)) (node (lf 3154468903) (lf 128657490919476) (lf 3154468903) (lf 3154468903)) (node (lf 114912791199888) (lf 6051252706886319079432) (lf 114912791199888) (lf 114912791199888)) (node (lf 3227943) (lf 7453367395972985421850) (lf 3227943) (lf 3227943))) (node (node (lf 12416458901) (lf 819740902141902876) (lf 12416458901) (lf 12416458901)) (node (lf 855785096552431766) (lf 102262635233338) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1826975) (lf 828743704692031500) (lf 1826975) (lf 1826975)) (node (lf 3424597) (lf 828755801064947750) (lf 3424597) (lf 3424597))) (node (node (lf 6375596055) (lf 1035927976698888232) (lf 6375596055) (lf 6375596055)) (node (lf 141300197744825) (lf 15704260692) (lf 141300197744825) (lf 141300197744825)) (node (lf 131407411765419) (lf 8781559983183671934988) (lf 131407411765419) (lf 131407411765419)) (node (lf 1035913683047514123) (lf 909835988728627270) (lf 1035913683047514123) (lf 1035913683047514123)))))))
set_option maxRecDepth 524288 in
private def p36632 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32c35b86bb0f961eec34f875f00f2001c22e449f812a127a8e0c06f061e03a28dfc47b09f146de0fc8089236d46f606a91bb81ce0cca8dcc3610e0546de08e91b586c244c28d9c2bd0022066a88ac0cb0d761eec3af9114a36300e404e51af81aa0cd28d6d1350e19467607b84c9233946a62608063084646a28d5c063235311d422f51a5a34a032a8d3c06308ea118a8d2c6bb226a01ea87fc2e721fd1b0636080ca82a3018c0a851a38776089a8d0c35d0525467e89a8776a33b0abc23b868d80c61a328cdc6b70195435686a82848f6b1f3c3da8642a333018c14f803d00ed465e1c483c48e2f44d438b50f3a1e61a7a8cac0f505460be4381519380c600fc23e8078a32307b406880e3079243761f483348e07018c88887950e060a0c008800521b9444603186a70da24442882d1050511463e03181548e7f1eac39f50e581964394115518d81a2038c19a518b881246261738336a30f04740fb808b07120d840cd916f230b442436c50e9802e032c8748688a3071e5438850ed812643b23abc7bb0ead460612582ee8ecb1d0c3b2517f87f60cd237dc6fb019545f602a82e122f7092c13351798d72032a8bbd15507e544de89b8226a2eb0fec1c050f9849243e28b9c06301da026403c9171a26a1aba8b7c11d029d0ade1c482b68f5f01bc3d7516d81160ada399c7cf0e6545ae03180f503e2089c0a79169a2121bba8b3c7ab0e1d45960688334a2c704148a95161821e0cd28afc7790e861ad28aec7110f2a1aca8adc0eb0669456608282e7065d455e1878334a24b023c08282e7224945563e08748a2a70b9c1995151861e0a4a383c7b10e0d1a6634c87808f5f0c3c3d7514f8a0a16128a6c2b921bf437c38647878f9e1e1a3a2d1090e191cc639887d10e8a452e19383eca16342c439847c18f861f0235fc6bf01951df63e7877ca2930cf41ab5121848a4484869514787da1a7634e8730a28b0cf41aa50cf8206433a8a1c38f0cbb1cc43e887bd0cb9450626d80e88d270404349512f867a44ba89fc2b9227b032c874870aa2771f2c38451398f761bfa89bc6ef226b1eec351512780ce0a8c893513380ca0542898c065220544be1aa90a9071d44b63e88730a2570d54894d0b50cb9449e01d80768d5b1f34356512580aa02ba891c08b00ce091488b912185721bf488fc7cd0e15441688286fea203019c88b46fb8d6e1f2c3554693811e012c057404d809601340f4468f8eca032c34986c08d0f1bec38186870d1e1a7c3b19100a23b1aec065468d81961adc35d86870d1a1a7c3af9101a20201ea88dc0cb08be1aec88cc7bb0ebd445e1228284a22b16ec889c42308c9444603b8003029d443e0279068a21b0254885c4d501d1441e88380caa2131eec36651078d9a44163dd86baa207032c35d81578d1a1b340ab471b8d1e1c6a880c00708bd43fe02a8266a19f023c0eb90ce8d931f2c36450e380ca438a87ec065007a03d487dc07721a3032c868869ea1f30c6c037836d052543de3d586daa1b3436437d50f583ee053a879c6870d920542878c7cb0df543be3e686d6a1db092c16b475b8f961d6a875c0cb0d761a343af845ca1d31f3435c50e78dd608a2872d0d10dd506ce04881b2a1c70474870c0cb0d76437e34686cd02a11b3e36787ab0e0143760a7807721b71b2486cc7cb0d3d1b163e686c484df024c13750d78d1e1c0a86ac70301961a3c35f426f862e0b4a134c269003e09ba0dbc091036d434e1228282836f049c0db47158652032c38a90d18f961ada867c053015d4336037831b0f5f092414946978d2e1eba865c0210066099a864c05120b5431e27484b4a18b02440db5091870605841a4837a8e5f13c42f490908d371a6c39750a9a1521cc2861c25304aa194284bc3b30ac2425a860c7810cbe1a6634c87c6a17f08e407450bd814612f285dc6550bca196a85cc197038542de2b284f10b0542868508730a16b1efc38fc7cf0e3d1a563e086950e920fb2859d07500691a7634e8744a1631a743a283eea15f0fbc1b387450e531f4439450ad8b061df43e7879aa157088c1f750a98fa21c723bfc7c30efd429e0968650a14b1e2c3d087368f0b1f443c250a38f0a42863e887bca13f1a543968366a13b0e8c1d2834d05a1426e37287218f861c8284cc25906320b4284bc2370146079a828c64520a1425618b82cea1270c5416850918cb6423e2c185058f821f0c3ce44fb89f60354282508d803a00c4224508b849a092c1d3508987460e9c049824b062e0b4216fc24b05be0b3a843c3d10745418e2189062a10b025426e8431093d420e1d683a6a1031a0c1d8866ea0ff1d8483ec7ab0d9d41ee23590798b82194283bc0db01c200d283ac24d049e1942839c4e701d11e3e3e5878ea0e3033c06e823aa0df29cc1d68b58a0db1364281506b866a038c11d408380d6042c041506980d6020a833c4090669419627c875b0f961dca831c09509ba126a82cc09508564162830c4d720bf01c4214846aa0bb135c281505b80d6043404150598942135424d50578c8e41562b083b50cdd414e32390518766413e2b0866ea09b0c64169504b84a20b3a824c64f041608341bd50478ba240e2822c125025e0792821c12f036141062f78660a07f195c32f503d8cbe18ec1aa503b86820eec1c6503984a20c5414d503784f60ac281ac4f117d5) (ReplayFast.packedGroup 6 0x1e063d087808ed31e843b446e78f421b9a3cbc7b10f4d1d9e3d887668d231f4434847438e861e5a3bcc7430ef11e563ca87ac8f271eac3c946f18f561bc2344c7cd0d111d563e687548def1f3437b46438f72190a389c7b70c851a463d9864286171c4c18540178d22005a345c68b002d1a2634480168d0b1a1400b46b781ea018c35b50f580ce473284cc11d00ca43d2351c1ef0d4542560379150a127024c84c504b8126424a823c09321290b7e04982dea0870444836449b812a126a05ac08f016902ce04780b28b5b194c2d6503980de411a149c06f0525127604a849c853701bc14d429780de0a5a14ac06f05290a66037829885af024c16b42cf81260b3a168c09305a10b4e04982d29fbf024c82542d581260b52235c07108d502c604780b0815f023c05745ab8ca616aa2d8c6530b6116be32985ae8e23024482141b1812206c20d7c091035d06d604881b48107013c0414709821a443a0f1c06f2071055e18f91408197055c0f18fa11fbe032c79b8efb1f8a1ae46aa86ff1cbe05b47f846ff81f6091404482f90dfd1ae60bb8ff0819705a472f8efb02e235547ef8fc5019607ec294901e819700ec15180f70236091404482f900ce14ac29490170196407a35bd13700ed032e26780cb21aa1adc35c87cb0f9a1a7c344807b08ae005a36dccd1037e32ea15ec08b1b9638fc08d81bf0db5078e0ab81e31dda3e247de808903f20e241828245057a1c443ca86dd1fae05cc79286a302da392a351c089023606ec0cd41e383c6055c3518ee91f0634d404481f900ce0a8c38587091e35404e2cf80348e130fac384473b895e13fa385c1731f811c2617d80f70a5614a47e48fcf099e1c52351c1e302ae404c88b86a319f61c2470e816d1de51a8e122808b05f601b40fc83890d460af438587cd0e76449c0b692091e59449e1c481f905f6486a88bc2fb1a5a3b9c78a80f703f20e241f592191c7e05b47ca470981ee091404582fb0dff449c34f87cb0e120ae2351c2fb011609141c482bd0e161f3435c870d0f761bfc351868b03f2019c08d914d0376343407b82a30076032c88b801700f612fc2d9841b08ae11ac7a1521ba41238ba90cc1bb242f1b5c113501381160bec0f18157202609140b98169242e1eec38682bd07123bca90bc6a31a96395c905c0f7224d404e0ab81731f29078e0ab81e302ee3f5a0f1c1572026482c90b41e183c619b40f0521782ee3f028f8d1f10e19482e0b8920aa42b48540de81bb1b0d48566de81bf1c5d02660458389057a1c443ca86b3229a000c04c51b385f646ca905d20b242705dc779520b848a0bec905914d023648460bb816b1cad482e0bb816b24033cb40dd8e56a36703ec1f58328a29b022c0fc83892402066a809c1771f291b5e04586f10dda1eac3e6870f0dae46ca36dc6db0335055e80981571f423f7c7e2914d1d69480e72f916f83063fc28a6cefb023a07dc044824505f2019c8a642bb83123fc20abc2bb1dda3e247de8ea3011207e41c4811d00ce0c14122836102ad0aee90682bb22de3ba474d8dcf01e2482c78d83eb037a47fe0fc90df22d2089a8b7c2fb011609148b78e7f1b3207e41c480f1057a1c443ca86b30dba3aac0c48e87037a0264001819aa2df091404582fb03fa0d848b792031dba0fac15c91ff0e15483e38686cd8f761b3486f516fa2de480e1b081fd048a022c03382fb0712480a15dc2fb1f063b9c74b8dcb011607e41c4811d05761c443ca86dd033606f40df8f1502fa38fa906c04b020241a2905c1891f8148160459204a40f060c70e516f83123bca86fc1f900ce0d848b750d380ca437a809d0d31f423f7c77d8fc51aaa3ad40fb80f7048a022415182f900ce404a879c0f700ce43cc8935013a2460ae42d9870d0e161eec3e686a30d7201dc03f80cb007e116480950d3a1a63e247c18d2d1dce3a5c1c481f9023a018c17d90df01160aea36dc6db0f561c3c15d50d3860a434c8fa83611cfe3a8c6768e9b011207e41c48245057a1c3438587bb0f9a1a8c39d92071d0e48261f583c6a40f03dc0bf91271c19448604481b903ae066c08d8e0ca1a70c1403390d319f63bb477482a301164482902c70d0571434e0fc808900ce0c148698fbd1d460e241229203823a055e15e81570e19434e182806703f202249018389048a0af438687bb0d9a1bfc86982a322de33b2901c30503f23a6c69a82a301ee1c0a809c4ed2026405c830901ca403459c15e51ff8f9a1cec1e451fd875a0e928b3d1670db547ee08884fea3ef44443a0c7950e81465e182806703f2465c8fb90d2a3f319943368410a3ef1bfc3dd873c882f3f5c1518d4a881f105c333840ea3eb3e548f9c3611d551dc63a187708dab1f2c36a51f18f761be413051ef8232053a8f6c2f123d7041419a51e987060cd28f3c091041e47728f2c20501d1478e124826c8d7b032c35e87ab0f2615aa89ed13d05794136049904ca3c31af4065518780ce461a8efc11309ae03a28eec11323b7136407451d98df602728d0c31306691aee03180cb00c61aec3dd86cd2342053a8ebc08b22611d7e06586bb0f761d7c8d351d58eb61a7a8e9c063011a1a3c8d451d1a1de1d728e7c4230911441688280caa39b0bfc86951cb8226471a8e4c75d0edb1f343b651c781260c3407451c580c6032c35b87cb0d3e01ec00290d4a387)) (q (ReplayFast.packedGroup 6 0x49e6313818d1db948f61518cfb1aca105c0f780ff247949de67d8f0724a638740b68e7f03e249d2929c24505ee494a93ac2f701160ae4386911f226a45e4276807ea4e701ec003845c9ce31bfc7385169a2d244ca938c0091dcd49be3b590e6a4db13bc114526ba116099a934c1b90295499e0658009082e061c933523da27e12fc26284c3098e359c6af8d69042a01c491e526781f6091403382f70116063c66881bb023648ee86982b8a30b44cc8c2819ca1a707bc386870f223e442487b86f122f2067411485671ace19dc6b484d12266357c2998cec9b870bdc04582b9223e48fc8bc44178012091417b86270546434c20b8dbd1a1a3cb407882b923061acc0c1923a882f0a8c14e82451b8605f40bf84169b870bdc6e18de51cae03c40df92478082487a6e1c2f70572460c359924701fe03c49338cbb0e12370a923c189248d499e0c48d64a1a70a8c869920d1a19434e8698103082e49960259068a1a705fc1518245031205cc6768cd102360bdc15c81f721a5498e0bf8de49bff460c35987aa9bfb13142638dff1bf9498603b80391bc9497e12290f122760a0c8b6835d24bb0e1c1f3525580724892919d1e10f2615ba6ffc6771bfd178607b824505ee1e9c15c870d0bc248ca313d2550c4e061c79651678336459c8b64627a4aa189c004824505ee494c717525b9e96131c2628f4f0cee3d3292ac62724aa002292cd13500f5495e272905ea4ab06040c6824505ee395c929d20b24a31a7c927d13b0571490e0a192430289493607b82f7244d490e8a2850b0d221c7291cc3e7063e19e237cc41d08bd189e31380b900121be4686824505ee0ae43868f2d2212060c0bb8e2f24723a1a37cc0092486091492686f919a1493617b82b90e1a442405c811b1a9605cc8998ceca48705f49218008a01319cc8045243848a0bdc15c870d221202e40b881891cae3aac91cc11b2265189e004824505ee189c91c8d0d0572460c3599243247736f490a923b1c5d48e612282f724720ae4386918322121acc923816919da492e0fb9249823a44ca923ccbb0db648ec668523982fa48e2922c4e501d148ee020809a8c4f189c91d8d0d2487060c796523b82fa1be60bf8d4a8c4f00243138d0d020238bc37c910f1e191be612282f70df20ae2313c0092476189c6a552418ee613e2313c62719a148fe26284c71ace19dc6b45237a0fa44ca313c11b048a0bdc15c870d221205cc3138cec8df3091438686f9246d48f618f80e8a477002491cc24505ee0ae438691090312395c08d81710c4e3aaa91bc04704c1189e0fb91328013032c8df8f150012189a8efc11d246d00260048d2d055203ec17b91dea45f0ffc1c251df9f2a48bc91c8f950116046c0bd8e97245a3e5401d811b03de1b0c37581450286089c11483e9070a0d748ef86cb226243bc351819d228a14242b3871d0f0a14f291ccf95037648ba91bd10902a1486e092865080133e5490d81830011487608e81ef0d5e1aac35891090daa1bc40a7819b044e0d7415ec38707d20f9a004c2f701f6372c0de922103de022c71f82bd0236010404d86af0d561ac436386d522761bc40a28143033a0ae41148509228a002438e876b0f0a159c29e521b8202486a313d1bf1e2a032c90e8d2d0c4e3e5291ac4ef045548ce89a807ea46307bc0dd803b0d6d189e313922f830e38fa916c6c902a148ae2d4922988521132913c241007a489615c91ad00ed189e03180fb03de0bdc04581bb023600ec03b869f0d4a1b543b586f1033a08a42b38fb10cee189c7da521da37e3c5407d81ef05ee022c90e8dcb037a3e540bb81831d2e38fc0f080650082026c90d86ab0d6204343b586f11f5e2504911c4eb045148860218241243f026c8ae82b8a43b3c540808f95243707bc0bb8e97023a486c8878f5aa4370bdc1209219a1a60ae2904c1f7023a06fc04d91f18d5e47be8849132a3bf0d741b790991d2d47660bf8f94a3a709048f882b8885f10bc2168650a39f07ec3b551cd80ee436c84c51bf831a3e528dbc03b023607dc03b91b18d3e46ae3649132a33b06fc89b519b847e09828cac6a122e71ab404d51518e0241f40a7514da23e0ae289bc11b20d5449e380907d21311aee03786ba81330c0404c5123810e476286ac06721a944160339104a0f701c483d5117811a4672889c4c923a51a1e0348686a1fb07c487e506b8602453215bc08b056d1f4607c91be8f9f02348e747cd89a615c23e5c305236d1f0e26591128f77021c8b947b9821e41aa3dbc1f123dd1ece03891de82a307c40a847b183e246523d6c4c323551eae04391b08f4f0bfc89147a580b2099a03dc06300f501de031807680fb018c03e407980c601e203fc06300fd066e044819a8507019c141409d810e027215cc08b05710676044819c834302240d0446180d2118222fc06908bd1216046848488bb01a422e446580d21192231c06908c5067e044819e850f019c143428b80ce0a2a142c06705090a26033828882a701940a9415580ca05520a7c065029d121e04684868137021c04d409f810e027a244c08d09111e863e187a48e5b1f0c39646e38f9e1b8a345c7bb0d151be63dd86f88d8f1eec363476b8f96466a342c7cb0d091d463e5876a86171d44185474f8ea21d3a39cc7510e711c9e3a887268dd31d44374479f8f421e7a3c5c7a10f15) (q (ReplayFast.packedGroup 6 0xe240b5916d241e3662349c00901c608ec19584091bca1a4c6a54d3f80123b9c7c18eed1a5a34fc6e580391f420c4471f92351d2e0c0c7da833501aa044c7d787bb08fe11ec23a8fb31f4a3ea421485c508d53a5e0048ee71dda34b469f8dcb1f42489478a81ef1c7e3a5c0898fb11f5d46568ca80789f6303b401c80631f62434a74bc0091d2e3e8291ac3fb1f29489600491d91f413ec6044876b098e13147da86771f61476620091bf86224582804c30322393e867768d2d1a7e372c07680391f063b9c7d090091ff2434e355809aa0133b9c69f8dcb1c7f06f40df8f1523b238fa7adc6830cf534fe00481051a7e3a5e188917f1f2934fe74b8f831dce3e848048ee71f0646fc78a8fa106023a5c7768d2d01ea0e2469f83e903de1b5c1148ff90d3e0024082808900f2434c8c48f5aa1a7018c120916d223e45e425f84eb21a5485e18891df88020cd274bc009020a3e54792800903723b9c8df8f15037638fc7768d2d224a3d6c7ca8f8304823e8418082b70e1a44248ef811d1d2d477e0a88e9782da3a5a869c5031f5d41ce7fc869f00ee4026001800520d53fe61c483010daa44ec7de801122d93f5e200831122b13ef61c481f903353e2619a80e70c4d3c961fd831106693bb60c78f94879f0f3c0744ea38c12093c2c9826c9ce30c4410a91dc9c97085420b4dd98b32182269fc1ef242d077620e845c801307740048fd682af08440368156991716cc23547a784521bb604d86ad0dd900260ee80091f811bfe01c81bd0d6d105e18f90728197164c304400983ba3bcc004824505f2032c15c91830d6603c420b81bd013d032e0ee8ef303ba379420b800903ba032c9068d4b03de1bfc69f82a301f63aac10887a701a6041c8028dd900fe11d42958ffe8f4f0a8c9268f6d00a603ec122808b05f2019c725900524a61e9c05984af1ff200fc03b869f0ed612fc28147a79916091404582f900ce499c15c87a7223e45e430790089c9703ec93a4dd981f6022c17c8067246934fe151814d03de39c4151814d23bd1bfe37f8e5683bb032c0ee90d31f123bb47de8dd9031a3c949128d3f1d46061c7254ea385fe09140de803901de48840f783b90236459c1c591b10d9205447515225830637647c482ff1dda3c940de80ef2442392c0208f8905fe07bc122811b22ce0e2c1dc924f2361487e01c80ed243d486601c80ed240f091417f9224a1a70774065800905f2434c07d92191dd236ac12282b90e1a44d49038cfb054648ae01c8076a40f0be47748dab048a481c07d81c1248d486691592191b9e00e40de82a301f6465403b5271867a0e3290cc2f9048a49c401c9218a4e31bfc0c38d86a4db48b403b522ba456063c69a523d82da361a91dc35d07cd48be15c91830d66027a915c24501f6086417c8067247649b491e922b245d48f665d8ced008205b4668522f830648bc020923ca4db48ec12282f9243232ec91ec1771b3148ee12282f900ce063c91d522b8306043417c9215245648f4020910f1c6d48f66c38049219237ba91dc11d011203ec65d81bd247548be10c921503de022407d8e6f05721c3c88f86f124da45e2915d221008e361a90cc0fb037a487a869c00905f207748698ee91b563b7412280f10572460c35981890f5633ea869c00903ba105c6e78f1b031234d415180f121a605cc74d50d3807201dc34f86c92495002677380091f0507760ee8f891dda3ef40c690d31e4946ae8d591b18d861bac0a1822721e70d5438f874707d9434e0f790d31d4705ec75150d385fe09147e9c11d24313f3e89986cf051530de26b84fc8c4f040c28145e18b5217e20eec18f019617847c18c771dd234d403382f9054603dc3138e4300a605b474d81f7023a05fc78d87b106ba30dc7e6810724a634747b0922f24ce02bc0ee866e9a3b46c48cc4c3782da3a6c77481f700a6022461b84c7098a3f4c33b8fce986f1dac87e869f1ec201dc03f803f08fe11d47e38fd124563f22313c0f71dd2022417c80670772046c01d86271e3607bc0dd920b0d3e1a8435286d50ed61b1437886a3033a050c0a28229067a0e3428485670e6e1e2c29e46279dd2046c0b98e9b03ee43ca2f0c18f0196022c17b927100ce091431381070bc20a741518d1d19f6015420b80fb247a494c15c8cfb02da33b408e8055186e1c34884909906ba48bc93380af0372434a933c2e90cdd494e08381df096202c291ec2f719f633440dd811b01f6022c91d4ebba2d2089a2f0c62724e2063c93c85e119f6494c70e816d1cfe07c473845e18c4e49e493892670bc205b40f78e7181f6041c122806705ee022c15c870d223e44d4884917900ee12fc001803f09fe12bc0a88eba8bc317843d38dc38b6617da2f0c5e11ce1189e938824500ce063c065923d01d6040c31382a319f635946e18d0ca4ef0ffc3374dc383de370a313d23d020603ac938824500ce063c3139277247a040c313927124f6499a91ac69f0d4a1dac92f86f107d248d2916d22d0d3d49f62d38650a4f749ec0b691dea4f749f493d52738ed61b0434f876524e549f60f780eb048a019c93a46278c4e3b7291ed271048a019c17b808b031e023c065923d24e2063c93e8cfb24a6061c70e527da4f249c4933818724f9477e0f780fb048a019c17b82b924ea1c348ef8ec8a4fb07bc07d824500ce49d493dc6ff1cdd) (ReplayFast.packedGroup 6 0x38fc17f82450116019c1c4916d0e1a1c3c88f9135221243dc378917921be077c7de8003023601e422d850b02da3cb491190048a173a1c9118ec888b738bc9118e6e83bf485436b8d99037a3a1a0cac19503f238fc6e581731fe1065604c8d3f032a0a7c17f82450012077c22d8ff11bd6142c37f8f368a17142c0bf8e5e8a1706fc90f445b801234fc04c8195053e077c17f8245071245b4386870f2306442487b86b321be116c28586430dae3ef4001816d0136379236bc16d1e2a3792321cd991d0e00e46f7450ba42a3ef4001811b0136361a22dcd3f05fe09141c4916d0e1a442486f80090132065414f81df078e05a422cc17f1d550f1e1e381731abe37921e3cd99233a38320efc1df19223dd47f8838ba24a0b9c02a80b30ac20e2c7d2866e8717102c19b41df85fe09140458067071245b4386870f223e44d488490f70de21cfc8bc90df03be0e2c22c8fbd000601e41e383e9231212fc786822909d6140c7be4459837244947b68f0d037605b471b438b80da12fc047820501d20c4c1c581b91f7a046c0eb84bf1ce6131c3138e6e871744940b98f6c83bf0e24747912505ce06e48908e87044e0fa419b4195813234fc17f82450012077c0a6845903f2065492a8dea832b07e471f82ff048a022c03386d7219e397c08d803b00ee1a7c35090f122761a1436290f5220245b42c68659071606540a2850b0c861a6c1b34459801234fc04c81df05fe091422d845922da0e246f5803900ee1a843568eb51cbe05a479b8def837a026a22cc2ff0116019c386911f226a44e48bc807700fe440425f803f007211642d98def20be37d222dc0091a7e02640ef8f771fe23ddc17f86d708b63cdc7bc816d1cbd3de617f82450116019c08d803b037601dc8b3869f0d420e2c87886850d8a43d4880858d0cb2489c921445b811e01b417f82450116019c10290cf1cbe046c01d80770d3e43c43b58685220212fc22d80e9202e0c4c810853309a6407a7bbc2ff048a022c033838920e645b40dc870d223e449489a913922f2466403b807f220212fc01f84590b663ddc82f8f789d6b06fc04d4d5fa33a395a0efc2ff048a077c75a838920e645b40dc870d226a466403b8e8f0072357a37fc1bd243d077e17f8dcb0e060d8408e8d1d1eea077c8c492191bd5077e1f482ff048a077c75a838920e6465c8b681b923e61c3420491351d0e466437f8e8f1abf44946cc41df87d20bfc38183611fe2102420584051e6e48c472f86ff1bd6077c36bc2e7244e3dd20efcc9100a602bc0ef866e813334fc00480990dae33ec08583111abe0cd27dac60910093ece90b8edc9abf0fec77946d785fe091436b80d1021604140878113197634346b281bd03de357c6768d4b02da0dbc66883870236459a6afc1ef06220bfc122808b00ce04748b383871abe0f9c1ae909920fa48fc8f04d5f87f6352a36bc6d71abd3ec66768d4b1f5f05b41b78cd1070e45b438790f70d4605cc6864d5f9e4a352a36bc6d7242e0bfc1228d5f1e2a48840418f6c9f431b248734f838b2616aa78ac1bd1e59357e04b8183242a48ba0bec1bf02fa395a36bc2ff048a357c78a86d71b7a07bc0b592151b0e046c8b383871bca0dbe108831107f60dbc1f346d784220c4417f824500ce05dc79681ef0dad3c567928d6905fe3b9e12282b90e1a44249248eaa9ad307bc0fb8e869abf05c46af419f840e100418882ff048a07dc08e9167070e0f9c1ae819f2131357e103831103123aac17f824500ce07dc6f286d780d6022c04780e9097e44fa04ccd3f05fe09140048099021604140878cfb1aaa343465d8e3f071206f48b38ff90006434a04ccd3f01323bec15d8cfa8d730ae4386910902a90aee15d8edd05fe091415c870d22121ae49098e7e8d73019c1b087b71c3a060c77942bb857605c473f42bb86c207f415d817d1c390aee17f82450232053c0cfd14d0d95026669f82450012067c15d86d70d7202646aa46b98642357c35c82ff244238fc1228eb5023a459c1c5916f1d6a047479b8e3f1cbe01048d54d5f848a46748c38f828daf025c17f8245037a48546868f37071245b4386910921be05ac74342bb848a357c15d8d55233a461c78a42bb8dae0aea6b3c31306651b5e122919d230e1b5a6afc09705fe09140df8d5f1aaa1b6c1c4916d0e1a442486f816919d9357e15d82ff048a0e248b6870d2212437c36bc17102fa3832349d1f521e9067e69f82ff048a022c03380090d263b9c71f8fa11aaa32ec6868389230e023c36b916d19da08a4387911f00da43dc8bc819f097e159c6b382130a6603a46af831309a235a27d0cd3f1f421ae47d08eb505fe091471f8fd29f4b101419b4fa1848a41ac8c3811b1f07484470681831d553b9e3498d3f048a3b9c6aa906b230e046c78acced02d2334274bcff1048a41ac08d8e568d27002469f82ff048a1a4c78a8e97066a091417f82b90e1e1cfc71f83e91f063cdc0dd92029f070bfc1e3c389078d3c563498d3f05fe091404580671dce355465d838903f2023c8b6870d223e44248bc90df097e33b4776c06d23c93b9e69f82ff048a0ae4386910902e206247f890df1d55372e0fc81f71d691a4e0dc8d3f05fe09143498dcb1d2f35546868389037645b4668870d2212437c676816d1a95372e17f824524ca372c6f54e3f83f207bc79b4dcba42a)))) (q (q (ReplayFast.packedGroup 6 0x5ac00482bb016d1ace62d8f0d07163cb215dc0f901ea0aec351cf4b1e5a0dbe18883fb08b10aee075921682fb10bc22440b7813205ac07c80f51a7e091405b80b90176019c004817d1e6e38bc7a58389023600ec8b691670e1a06e489a91390d16449420d8f0d053e01f488084570b66067c7a1417d82d634fc1228099017202ec004817d053e0aec7f88e571eda0e2408d91250372459a15dc2bb02360dbc648838b1ee90dbe122838922da1c3488490df20d606e489281731d1d0aee623838b1c6d05f604c816b01f202dc05d8d3f001205f415d8e57023600ec1b78ff083bf076c0ef83c3881a101c337436f848a019c1c4916d0e1a44d489c868b00fa440420d84570b66067c7ff42bb817603e40be840901d63e220efc335066e039c0568500833f135c235417d848a40741c4916d0e1a442486f8ec902e640120b5c09901d634fc004816b19f60aec77d83c31b5603bc7d9416b813234fc00481df02fa05ac6a5816d19da047412280b90d4505ae0b580bb0172060c773417d848a02ec359817d0db632ec0778d0d033e3ec20bec36f02fa37940778f2c82fb0dbc0b88de502fa067c75546b3878633446a580bb0172046c1228faf19da1a8e8f780bb24090f0e075926486df0fec188915a83bf34fc04c81df06de352c05d816b0d450dbe05d818302da1aca0efcd3f048a026405d81df06de063c74b436f9aaa44dc66841df848a1b340ef838922da1c3488490df06de0f0c0bb92008d9b1b3435181711a951a8e12286a28d9b05cc0c486b3848a3554676838921be1d148b646a385721c347f886cd1d550f0e66881bb1a190dbe74381bb1c19077e72f81bb1e6d026669f80090132077c1e1836f1f81142e284853c86df0c4477483fb0d460a7c1538f611fa2456422c8dcf1f9a0dbc72180591916142c7e385a904da00cc226436f87f60c44351829f1ec245646e780391dd206fc3598e9b06de43dc358809a8d671a8c14f8f61054e3f441fd831122b2373c22c8fcd1dd206fc2858fc70b520174359808900ce07dc84c835d04ee1b5c37f8f1a8daf0c440878207065e0f9c172908b04d91a8e77486a31c861b5c6e7803900ee1a843568c8b01351b5e721816d1d3604740fb83fb0622456468e8f608d4700ec03b869f0daa3ba48db8e9b06df05cc1b78f1b070e1a8a1e1c0991f8202647748fc51a7e077c63b800907860a7c7b0838b1b9e1b5c64586b321be05b474d4c8b837a05fc78d46d798ee3d841c58dcf1dd207e4182808900ce390c0df86b321be3a6c36b810f02263c6c7e686ff80721eec04d8dcb0df51b5e7748c771ec20e2c6e78e43037e02240b98f1b00721eec04d86ab0ed612fc6e585031f991ace01c8417a2e61b2a1c5c10507150f0e7748fc503f20c148dc8e9b082e373c01c80770d421ab404d81bf0785105e7e283051dd207e48dc8e9b082e0f0a22dc23f233243641414417860a07e48dc8e9b082e046c01d80770d3e1b54878819b08b60eec141823d047e43fc7b0445b82e648c478d441782e63c6c0dd83c382da390a0efc0991a6a06560c78fc0813334fc004824505fe02640ca831103be0f0c6d58039082e0a7c1538ee11e123bcc1fd845b08b3044c19a44178072481a1e1c1df06220f0c14f8ee11de60fec8ac43c383be3bcc18883fb22b23b8417f922683bf0c4435981ef03be3cb408791de83bf1acc0f781f707860a7c20b82ff048a11646de81df243d116635981ef03ee0f0c14f841702e6091417f8d9908b2487c0df8e0c882f1bfc7b68fd71e590f0e35981fb03de0bfc1e184171ad236f47a6803900ee1a7c87891010cee3d3c2dd85331e85105e1e18c8b0d6607b418882ff08021b5a1e1cc8b0d66357c1e18105011e07ec0f780c703da0c4417f8d691e9a01b435c84171ce2138c7a78f4b1e8616ec23a86872201357e0f781ed06220bfc8cc869f24be10047964c8b8d6607dc0f781ed06220bfc1fd925f0d3e466403b803900761bfc91e8d988dff0fec18891591d1e05cc78646b385fe091403386b3191637946af810f0dfd357e188833508021bfe37f8f2c9917322c045913e99173c940898c8b0dfe357a6e5c4eb0f4d357e089810f24b5322e6fe8dfa8e1f13143b546d7a4be1a7c93046b385fe1acc34f8245249d1ae6036821101d11ace0828311233247ac1fd91531ed9190e18891ea87873f5c7b64195832a3bec1e181f303fa3b7422ace7f02e63bca1e1c099032a002469f83c31df61154321445b88b63c1c23d85e11dfd190e779864305fe09140b68e7f06c21ae2321cedd1b560bfc1228e1d0382487a22acefb1de636ac01c82ff048a05fc22a845ba4a201e222acef31b5600e470e845b05fe0914045806706c204640a786cb0da241f434490d723c2106c22a828b097e322c78143c39df6041432181f31dba0f0c14f8ee123163bca1e1c1f31dba0f0c34f919900ee3b8401d912503ae38721e1c2ff048a43c489d90f5078645b2321c10518ae3bec3218edd0d660a7c770838b1de51ace77982ff237239fc12286b30dae1a7c35290f122761bc487a91a322d91b5e03b803b02da3872359c2ff037244949138ee0880b101433746439de60414321829f23163b82321cefb05fe46e422dc1731cfd065604c8d3f00120654082810f0226116c6f58f37037a091417f921e8a1700e423d919488b7) (ReplayFast.packedGroup 6 0x162c7da4da79b4e3b628c5c4231ed946260cb808f01223b5c6d281c11c2d45be1b3865f0d371a6c3e4509f832e0e3c84f8734a2cf140c25c515d8052006c0a5515b812a02442878558a15f195c1a083bb215d229e45388b10fd9456634c851a9163023c048816f02ea0782453c87d012a024445886570a4a14a42ad88a3114e142432f87bf0efa146c8a9c13f10a936b60e081bb1b59454606c80cd0665386633684189b4f38640e08da6a29b06ec0de8d809ca3143c2ba855a9bbf3bbc6ef81bf1ca13ca66ef81bd1e5144fe18a8251052944f68c99137a1b6053a890c30f21e9441e02b80b2a1ff095c12c8650a1eb092414a50e78992108c23291c909114386033823f0d09437e26684230b76119286cc49d093e157474350d3811a132c3b550cf855e3e6a845c30504024472839c20d073a06ba835c10f2043081c074501f821e407610480e8a0270c341994ff9861a0b647f8c24b059d3f5e103831108020f9a7e9c5090a7d3f467c480e901220e9a359c6b308b93f3627286789f8f04440818d889f8b130c23a8cbb9976118a7e0c527086a19e42e5846a9f7b00e404d4fb3848a026c8ae916c9f6307dc08e819a9f5f0c441f34fa581f213047a74f8981260c5c0744f7da0b2361a7bcc12d073615d48624f77823204746b94f75825a43127b6c6890d413d863a383ee9e9f01948704f4da35a45b279bc24522d93cb602e8f1b8b5209b278ac05d00693c362cd86509e130cb41d880a505dd3c1e17b824105713bfe26885b508bd3bee07380d51de70a54774c01f20d1114626e84509dcf07c488381549dbb08341ce831707cd0cde1ce904686630cdc06983309d571c843a44e9787960d1c1d04e578ac202b40f54e2f86320b7a228c43108d5111e223802108a136ae02b84a9126b10ac224493182c214d2492c7350e42452248ec16106f5243e163908291e7164c30148c58aba124c2a9488f8f36160a435c5970069210e28487890efe146a3ffc7bf0cbd1e763cd879d0efa1f0428d86390cbd1f6e479892510d61a0c462891d111e1cdc3738deb0ffe19943ed8085011202340438843126202b449a890f0926032c25d8dab058a110c22281a9006924d644787370f1602240468e569203165c2ca8034911f223c4808575121d2406435888f0ce2198c044808b1d56210c49289310b2619443028339058e38ba447c089011a3a5c48789011bca1e243e0888e9157124401a488f9d2e243c755886b126a199c331903f111e3b743288ee711560f7434083a10bfa24c2773c08901160e4c770c63b0cbd3b76044808b06720d1c7174eab90d6247434188c50cce1994044808d0a0e150c3c4878d0f0e1dfc374879b1bd61ffc4798843015a240474dc51b0a3204cc21e81eb097a086427485889d2f24c4287886b0cca154c24988f29d1f06ac743c50f0aa939ce329866e9cbf45541f7486b90d6247271bc13f038d21ae044808d1c6e21ac39b878b1cbd21ae71b886b0ffe1584479486b9c6e0224046886b118a37ac37087851cbf23cc2ae890f1caf37944804dfd87720fba435ce37011202346fe867d0aca21ac37087850a82243c2ae88f290d7022404381c710d604fc4804e37924a395c4558e370ffe022404586531086420443588c5067a37ac1c9912d0dc1395e49286530cde0eb44214e43858e181271bce37124938fe3c585409c6f194c33783b5108538be1c988aa9c3b061c0f24e0d8aea19f26fec08901160ee41c883d1115537ee16383a09beb0cf41c94def84960b426f5c089010e071611181c49bcb14242a14dd380ce1d8c88c90d7223a00341424dcf811a13343b54dcb811e040c0744dbd86a2366600e82669ad3158484b83b301d2023c0f34d5f8aba1562376c6ed044d355602b80b09a7f01641364d358d5a1d7268ec42308ee33ee22f8cbba3aa01ea648c2fd0612374a645c2090222476a63bc0650f8641fc0a74c5b808201940778c570f6e1b243554c578382026a623c2fb07d60f123a2c65304d91c3601f80f7055e11f403d470b8b32180a37fc2fb07d61afc3a083c48db703c436bc04522451b3601f847108be1ace8ea80788097012c05845738ae61a8e28785528d27082c09381ae8a9b153438843c782160e2e0289068857707f41b0814e83bf03cc022809c83af06bc0d9812f0aa506560ec866e82ff1684809416b8b96194205bc4350866194204cc08b06020e2489e4009801234fc04c80eb017602dc0b58d3501ea03e40768f1b1f9a373c7748c7702fe3d840ef912482ff0f1c14f823f1f8a05fc3858e9a82ff0d8486f86cf050505ae0ca80b7813202e405d80eb1a7e0024122816b01ea03e407680b718ae3b747838dab07160aec70e805303ae494c1e182b904761c34103820502fe44e43498efa85770e2c047803b05760c4420082070f66497c781869f00fa11c477f8455895e13ea1c5cc57053e3b841c58ef285773bec22a83610232454487a40b7813205ac07680f901ea02ec69f8009016e36f46fd9263057637ac1e3c4010622116215dc245071245b4386910921be0f1a05bc09902d603e407a8d3f001202dc35982bb03021a8a359c29f0d66433c0eb82e71eda10243dc42bb816e02640b580f51a7e091405d82bb1e6e0e248b6870d2212437c743816d1e590aee12282b90e1a44e487a816902fe47d47f840b78132)) (q (ReplayFast.packedGroup 6 0x4647a7522f8ac21122913c0df019e0cd2912c3d124470eac20a52218abe19ba90cc8cb2291485e037806d07ba0d1c1c04f6385460a7c7b1521580e201bc2c885d6a42701c40358d49053e3daa908c019004a09b2907c0e1019e140a903c06f00da0f541bf47f78cd61fda902c6a50ec211d422e9203800e01e2900c5ff0c02174a623c1f3188d47d686d8154a3e70be486a46878d0e0a128f7c64b0c9e096a8f2c2d705a20d1c8efc3ad074547262af81eaa36f08fc1838284a35b13e492c8776a3571d5c3b751a3a0ee11aa8cec4e508d5465e2cc860aa313172487a5185895245be215849aa2cf046c0df819ca2bb1a2c902515ba1860a4a8a6c3af209d42be29c81a0a13f01940ff86bea06f144421c86509f6b033c066842b00b600d2794c2ff05153bbe0fe814e9dab157424585729d4707dc08e81bb23093a5e72f86609cf313842fd8439093938be1d58e969c4f01bc14a802b01d1385e1d5866e9bb3195432d493b82c224ca47bc6390c7623da49ac3d51b4d24ce287855308a214d2493c2071f1122562c980cb1c5e180a448c5ad0b56017449a488d8b260b04302486d876a02b4177484f80ae02d240cc09501263762406cd251f2211c47c940d99b2620b441183b1012a023c04980d90be6032c17782f10642097449d88910cb61efc3e2871f0e0e4514427886d206e203206cc0950126206406c8933012a024c065892681b3364c06c802b052605a406d80950126368c44a86230196223244ac0d900560a4c6d1900f012a024c30686071129368e13d8f9a9b27025404988990bd6206640c80cb1039226604a8093113224ba416cd93012a006c049802b105a09b26c9cea3104520b606588ac904720b4411884a91630254048855f0aad229e0158292908f036c0668095011e459a41ec3510ca11c4e38987810a3120e62b084b8904f1efc81f4823904e20e41a08657104520d67138e17037a35fa411c0950126197c3df883510461ed42c58609108d208e04a80910a0e14246af883c90231efc38f91488fc345a411541698012229c4088169104e22c41a0865710721f84411813f11e30d5c39387c90cbd22c64138657076620e432f87bf0efa08d4047809103ce07842af81331bbe20f20b4c095012605a444680cb1129221e306867a82d305a4431c3b110bf023c00d8093005609b4178416991620364015829308120fec20583b1012a023c04980910ca6032c178866f04ba217c0f081691009217e099915d0cae157c32f87bf0e3e1df48a2885f1bbe218a0b4c8f1110e0e240b448b1876221f6047809305dd20464168e790012229c43e88b10fda0ec432b80d9011e024c0158091052620442f58e070f8a1c1c751825d05de0c841fd84090562221c0b483611b4606ec0df8d929d470ec43fc4e79914e21f4099903f0f7e1c7c42a8e2586760d5a458c8b104ba3894099885506760d6439387c9207d38961d8808f012602440f0840905dd385671081bd1aed05a6047809102d2221a448c6570caa22426d9c7bf0e3e4512478c09311e236cc0de81bf1c4936ce478808f012635ec0dd8db29c0f17ac32d4e059196377e284851a9b4738146b881bd1c0d23de28d835711971c9c3c148b187661fe2453c0950036024c015884b07621fe41368899819624ea3fcc08f01260bc20b4cda306c2381473c81c11b21002647b88a711620024465868302d2202c44c89150682065c1c787370f161fe431c86590a7e24dc2b286790c2a24ea3fcc8a7119622c4004880b11320d040b487f91229369e341867c91ef232c00488b1114e035c06c83e702f6202c0488169122a065c77748cb8012229c47b88ca9b47023c0488ed31c2607046d048cb91320eec46548f787721a0c47b4d1d8762023c00d8093005642043fbc74505e100263fb80090772199447bc5290cf923c604780930122368c76a81c11c2922fe17780d9019a0cd2440c4c91a391fbe2c886508fbb006c015826c801322c4453814d00121f9c32b83410fba17ac29dc3670d36196a11dc095012623dc06588f082d302540488e5080131fdc11d88a702d22204336814d012a023c0498091117e0bbc42386090c0e192c2c586770ab603640158293012a024404980090cae0d043f7872b0e661ed41c7853b107922fe45387f711020d04336814d01b2033404a808f0036024c19982f104ba3a8c3f7872b0e3e0d5443a48818cda0254047801b0126209c1788ea3112905a6440866d0cca05b40b484129103221c0b9808f0122377a3f7c65706cd08ee3fb88a704762204336808f0126209c17782f1064209741f687470e3e4514427423b8fee19b445888a7029a023c04983410cae08ec3f783670e5a1d241f6832105de1f8211dc0d701b20f9c45880cd011e08ec443816d1e5202447774887811e024445f8da68ff3053484f47f78ff205ec0ba816f1162229c3fb91890fcd1fde45388870ff205ec0ba816f116205348c487f6910f14a445888a7029a1a0c44390af1f6a1f9a857c8a702de05ec3fc81752311221e1a0833d109d1fe60b7852922b6229c0a688870ff21a0c1a08fb59b7238a61dc867c9b73195c8b748bfa29a38a40df8db88ff3229c45887f9110e195c1a0814d01b2035c04783e7117e0eec8578367229a0e3c76cc7330e551fde32b8341012a024c3fb87ef0a120eec1b3872b0f6a) (q (ReplayFast.packedGroup 6 0x333c23f8e6b1cba01b470581ff098a03e40378e3d00c21af467b911d226a17e42d4929c8d7b01c40358ccf08fe39ac72e84c500da382c0378e3d004e006435e8e2d1cce112c2d487d91c6a0a7c87e4e6780e201b4705806b199e39740ff80f900de38f403092511b0a12a473390d30d3e484494ed1991c694946038806d1c1601ac6678e5d03fe131407c80611fff00e489146bd8a6e01c40358ccf1cba01b470581ff098a03e403086bd019e01c400c8087011a02246c28e671c36073425480b09cbb01bc0388e3d05f20c147248e5d1a0b0fec9134cf781c201c4043808d1b0a46147334cc9830e0742485c07100da192c29a481f81ba008c8628769875e06c213bc0f504ed0d7e3b4848083a3483c035842500de01b4030881f099e074472c8d4d1d5a3e5c23b81ff201a48440c08f6f1e5e00f414f80f500ee1a7c3ad86c902aa0544005801324a211920e8c425103e242c035847508e633240c08d0501fa160403581811a0a01b467381ff24be133c663835f0cde074467b811d22661b4c3a1856e86bf01ac0368ce700de3494030892106be49e46a986731a89207e21280711caa40040c08f2b0b0201ac0388d49103e3caa485ccc7084a01c401380190cca1124256855d094e498c94f929d1caa40047ff8ef10a72060448585811e554a7e0358027003211243328cc70aba498c25384ad1a9a33246a58cf70a72060448585811a094a76013801908921584256802308ea052c72c52958c9e14d234cc6990a3109de08e8276a523196c85a8356a51f03dc15182f925071dac7a7869f000601da909cc9b08f632527b5c24521a93cf617f910088b70a7c22d4e7586420a8c7c54e39875a06ba690c29d23e53366037806b05f20bdc6904cd7a252389266ac6150cf5331e01380190ca6113247dc0df019e0cca432c1ab068e0e8a40fc01901ea01c4037806d004611d423f8ea920063e4c0f892111ed6466435286f124d208a240bcf2f08ea3caa2f2cf3b08ea3cf2212c81f1242331c40b891b0bca195432d87bf0e3e1df4212847111f61474320835710c9109640f842519aa17dc40bccc7103e1f6421280e1019e01c4037806d00d601840138019102e335c66c81872522353c6738181089a34142d185030bb6353427a84c324f219dc6a24cd9903e1094663881701c2033c0358cd91a8e11b494a4cd9830e109266bc81719ab248403581870bd2354240bc0e1019e11d423b8817030e140c806481788ea0384067806f19aa061c9088503102e3e5c14f8f6e99ab11d407080cf00e2140c0c39286998f1094663807100d6061c6a49255250520fe1da883e998f207c2128cc700e201bc03581871a923e4c23f90032422484c40b4cc7884a0384067850300e2061c8004cc586c24062212c81f084a01c49078e6900e201ac667847f1cd633340378e3d2422331471a442581c2033c212847508ee39d4212881f241e331a665c2a3102d331e23884751cc6331c9088e38998f01bc7208cc5853e205a13bc1bd04ed109e9169198884b01ac07080cf084a335c2818cd2884b207c0358cd512421f640378cc500da32fc66480610bba483c66984c3031a330c0f880fd24f20d7c665867719b10d8e035806f198a037c067830505f2332c8bf8cc686bf16ec183911d223211940098427084a44c41b1835f0cb61a443de49178b46245a40fc06b09e2207c947929ba41e334a94cc761223241f488e800b22654a5e2378d5aa52b140c6a6528f903e03840678503251d4a4e2c885aca52301bc03581871a4948f691e8d308ed31da43e3528f80d613c40c38d4ca51b17e42fb900b8b2216ba40fd00b030e207a847c3052371207e27880e1019e207c84784771ceb140c73a528b8e3e0d6a847c4f101c2033c038908e903f13c407080cf00e2207c847c5031cd1207e2788471241e398c2fc806f1c8217742d48e39053e207c8478660a01713c407080cf2016140c72c500b8302402a944d28908fa11c480152899fee11dc7fe5287a0024a162388ffaa01713c4037806d004e008c00c8025250611c423b920f191a402c7cb8ead1e5e3fec806852101ea07c422692110b463dbc32891990d3e1b240a88155023a0d741b08ef506a20e6c7f9528381c2033c03892818a0640020e8c023003207440a552118b52484276dc5a905ce09aa13bc0870072026c35786ab226a44243b5807704ee053a6d4cda91db606fc6dd4da9838206ec6d4527f8d92053a93dc4930c0549e61b083051dcd49d605684bc8d1f1a3c23252659b861192871c1f721c5498e06e80230362453486252618f7e1c7c1aa481190221982660ccad198632a40de8cc0995b32b465781bf19e532b60e081bb1959497e0358087011a1f5c65a84a91a95496e92a8d48a4b301c40358d4908e6354266bc07100d6335c2398cce99f700540028cfa99e301c4036806b19e211cc6754d1380e201ac68984731a151d5601f807908821d543505243a486234a666c071199a11d423d8e60999b01c40358ccf08da333292ac47508f63fda929c69f0eb6117290ad21511b549468cc869f05021daa879c33b21e5493638f874724930c9c1f946cd883a1b327c5c07100de01ac6958f5905523e1a7aec06f00d634bc7ae82a91f15491e1dc8380a4871fc409f8858a47f0fa4913523d853a350a72bc3b51cad48d638f8356a463) (ReplayFast.packedGroup 6 0x3c6403780711e26091417f80ed1bfe45b235bc1d100e201b410d8e85023201bc78984eb01ba008c90582f90d3e44ec36482bb1e6a1adc0dc86c51b5241cc0d78f19070e3cda362c1d109d6086c03886b7037201bc789920b0d3e1a8437b90f105f20a8c01d80cf003202bc05886c51e8e11fc23e8f45095e3cea362c06f00e23c4c8cd8f0b05c23c646e191008d6f01c40368e85023201bc789920b0d3e1a8437b86c50d5a03dc01d8061028a1adc7a286c71e7610fc04d8d3b1b763c648be8f0b21c202343eb84a51e851b1e038802700321124257809b1b751ade03780711e260a8c274847b08fe17947a3921123363c2a10dc1d109d600ec038806f00da483c10d86b70d8e07c474a8ec31d4211ec23f920b05463ae476286a10dee01b4038806f1d2a48448cd8e8c8d8f13ac0e8807100de01b43638fab1d863f9c621c1191c691b1e27581d101ea00ec038806f08f611fc27882290dde44d403b8ceb0d8e482c7d192111f591b1e0388fe124223fa235bcd33188613c4275847b0d8e086c0e880f500c231440f886b707f608a437791090f6e0d741c246b783a213ac10d8c4308f611fc3638c5518a2046491f86b698ab01c40378027003231bc62a8fa298a301c403680270032314475c8c55a45e102a35bc03b00e207c48b586b706c20a7c808901b24223dca621c21b241e13ac0e8807100de01b48008fab1d86046491383e907f633148b546c78642086c90784eb03a203d4099807100de01b403580610322310c69e8fab1d863c143638fb1070e31541f483fb23fe406262ac06d00e23b0c01d827500da01c4761806f1f5603d406f80dd019e46647bd832f05ce3fe46fb8fcb0136461c90e90188d8f07c408c80f500761b6436a91350d8e44248cc814305761edc19d91b0988713ac0e88d3d004603740d7838700e201bc7d58c43060a0bfc80c90731f95310e03680711d8601bc7d580f500760064012827523323dec13382e705b237dc7d98fca84eb0464916421ba41e13ac0e880f501ba033c038806f00da008c00c81b9038206ec10d8fab1d8637dc78281f1015e06bc1c38275224a0b747bd8fcb233208fc17f8f4c84eb008c06e81af070e01b40388ec300de3eac7f38e0f24160a8c8dc869f203244ec8398f371f95086e0e881c1037213ac07a8071019e01bc0368061003211ec62a827518a23aa474a8d971d7202c425984a908163b047508e0f011a130490582a30d3e1a9c3b5871b04360ca213ac023037203740e884eb08f631540d781b1038201c4067806f003204640f8827518de3e4c6e48fa309da02c420584a91f0e3ea404684c11886382c1ce8ceb1eb23e7c17d90fc988701c40378fa9011a13b4637840b1f0e3e0417b8fa484eb074408c80dd0372008c275847b18aa06c40e0807104ea378c6f68c4309da102c6eb8e35a45a482a276c02700321574224427581ba008c0d8920f09d601ac0e88133019e01b400c80b104ea06442ae84ed198e102a276c0712426102a13ac4ed1c1e033c00c80b101ba008c0d881af070e11ec03884a90a9e40942c084c50fb209d2276ce0f01ba008c0f881af070e03d40388e3509da09d271ac08b011a3f247f2839d054646e480b4e0f80e2008c17c830505fe3f748398fba84eb07c408c80f5007601c4030876b22f2440c34f911f00ee482c67582751c1645b47dd4c55837606e407a8071019e01bc0368061003231546d48ee51de239f477e80b103e212cc2548f03081602342608eeb24160be48684d3d89e21fea699c1d1026634ae036806b0321074e06e80cf004600640e98e39015d342e8b8920a99f304640a84ceb9cea01c47c5829f1ec932e606f80cf080a0cba275c06b00e201b467581d11a92063468581f1023244cc88486ef241e358407e84f1045206e40e08cb901fa01ac038806d19d607c408c913320fa01bc69580cf00c2006405784eb1a660b7427884ed1a7a1f6417c91e089d703f4035807100da33ac0f881192266442437786cb223e01bc69580dd0046022c17f82451e9e45b42758387045206bc0dd8cf889eb070427a4e0b819e006417080ae9a77022c12286889993010427ac0ef0135074607080cf0a0613d40e8807100d633246a48d4708da3532664c1d109ea061c6644d0980e201ac6848d0f08da342a67bc07100d633dc6ac8d6108f2358a67bcccd1aba11b46b64cd388da34ba65bccbd08da32da668cd3b08da3502667c06d00d633a42368cee999b11cc94b4cc980d6333466946bd86ba055227ad20f0d7a11ec27a80712002061c7344cc386c21ec235ec4f503a201c47fb81871cc113d623a81d101c2033c03884f50a064a1a27ac1d108e211d40c3920f1cc510962b587430da5074600c802703a2112213bc06d0a6907460e8818704ed0d8e037806b1a5e03f4680427786c6109435e84cf03a2331c037806d09ea483c7078e4103fe09dc6c484b3095239bc2058e4d011a01849474277998e483c6618e4d04ee102e91384058816101213bc06f1c8201b470780dd00c2008c2b0855d031a06c471882771c3d330e076803900de390465fc06105f2448a27ac06b25350d8e21286bd099e0744035847506c616040c68cc286c701ac65f84f506c532fe043808d195212a4668436380d60d8c0368cbf03fe018491946bd83a21094038920f199239a4278807100d6))))) (q (q (q (ReplayFast.packedGroup 6 0x9fa3f0c1c123e233223eac6470a691bb608c842685bf0e5416f46c78eda1212213c1f111110ffe0f8881684fb483c10d827500d61b1c66883f1031a342407d81f103a2046413e8cb70fea0ffc27887e087ff109c17c818d1a1203ec0f8811901ba01ac01183ff05760d8436891090e821bbc6238227070e06e40dd81af19f90ffe0358d5b0092107467b818d1a1207c421381191aae1bb41ff85f90bee164475d806b187203740678023003206e40dd80af016216bc67e92670aba06c2376c1f1023201ac03087d522d2089c47d86ed1a6e34ec8bc47f580d609d4363821b19a20fc40c68d0907d61fd426186ed1aad1fd603582750d8e086c66883f10fea074248bc35d1db91fd60c68d09084e0be407d81f10fea48c247dc06b004606e40dd907319f91fd619387d284fb086c13a842700d61b1c66883f1031a342407d81f103a2046403081c122d208a411384f107d6356c6ab841d04fa1bb603584d1099e35bc33b8d6a8d8f09d41f8818d04360744035920f1a1233dc0f888fb244e4a341f482e7196e01040e080ef0dd9179683f8464884f01bc0358cd31a5109fe07080cf09f909d6907821b08ee11d423881d100760fc40c6806f122e09fc2f280f5084e1b1c7db8fa704ea01dc20592111eb91b1e07a847108ea245c62187f504ea466436347f5988611c423a891708ee1fd47f582e719711fd62388475122e0464908840b1c6a3f8a213c47108ea11dc21387f51be2484470047f5838203d401d841719f1109e08c87f501ea11d40378dcd084e37123fac0f508e211d448b803b02321fd4936840b1eb91fd62388475122e00ec08c87f504ea482c363c40b1ecd17962388475122e11dc01d811900e201bc2f28f171ea21b1c6df92110fea3c3a363c6c724223c3a363c06f1e2e00ec030823f0d8e12a42058f4b1e4e02342118f6d24151fd611f829f010e03b48cc869f0d9243c4870913308ae0314142427f83a2086c1f8847708ea11c401d818d023201c40378061004e006413f85e51e2e3d442069211089236fc78784a7010e03b48cc823f23163d2a13fc21b08ee11d40e8811904fe10340a880f5007601bc365907d0d5a1a9427a80771b9a380414f92111b8909fe10d847708ea11c40e880dd004609fc2b0855d03623c0475181bb100e1fd433086898a121a6213fc21b08e211d40378fa703e203d40e8803b0232038403080271236157c24d9029011a132421181511e9e1b2c36986890eca09fc232491b87e2086c238847508ee01bc7d381f101ea07440678061003202c46f8808703821fec40386610f8e1e7c2c184cf24f24a3c80a8d051fc5245e6638c9691130be440bc0fb1e9d1cee1f985890f3e1d321f8c21b03a201b40358019004a0fc46738119241e353423684c324b2351c39d81ff111234e440b8041008e32d476d8d1a902f246c48b806b07e207440368ce70232483c6a6821b08da351c40b86cb0d5a49640378d2500c2484468d823f0d12108c6a584a9196a03cc04e491b80d60fc49078d4d043611b43638d46922f0fc4035821b241e3534236925f1a8d2226035806d19ce01bc69282f901fe497c7a7473b87e201ac10d920f1a9a11b46a3925900de3494038806d1a9e13c439d888906fe19dc6a9837d0b7619342ed891a8e7701ac6a7806d19ce01bc692807106c21cec6a2481787e201ac10d920f1a9a11b46a3925903a201b4673811900de349403882bb1a8a1b146a784f10e7719dc6a985bb1236245c2ed427d8082021c08c81f109ea03bc35786ab22121a2c3b5827d029d189e0f891f109e9101e07080cf0e750fc61f880f501ee03b410d8475080e3f646e886271e39101e07080cf0a0601c410d8475250e0fc40768de701ea205c6468406881b009c00c84b30891101e06f80cf00320cd411a840d080e02c4259866e87e3086c23b847500e201bc1f8920f250e3e5c806919918a913ae25084fc87e3086c23b847501c2033c038869f0ea20fc4944900d09fa128480384c9084612121f8c69f0d921a8410d847503a201bc03684eb18a2483c7568f9702320aec7f98c5903a2086c23a8cc70d5a00ec01380190892037401184a70952379c04d81b9037e41c477a840307e131660e8821b08ea01b4756811900de3e5c34f803b200a023421190e118ab48447b74c51a41e0744036869f0d92086c23a8f2f1d5a23060f887d7823244ca362c1ff226513ae10d847108ea483c7fd421b89d601c436280e1019e086c801847f25010fc670b81ae84371b14038821b00da3aa490790010bba01bc7c984f112421f5c1f883b906c20dfc44443f180e23f5410c8fef080223041f88815a2aa19823ebc4eb00e21b14907900109e201bc6658f928d8f009c00c84488c4f038431346c5831a086a35bc6b708f611f481646b7a04611fc81343c588fa325210dc4eb03a201c4037821b1e563c4c35b8f23078a23ec36282e71e160a7c40a46c580e2316420584b109661b121e2c071007636ec07683c50d8e1abc04d46c780e236ec076806d1d0a04640378f13007644d4884807723320aec1538f0b1e6a3d1c908836f0d8b3cec23d8f44878b01c46dd80ed00da3a1408c806f1e26037c06e80cf004606e46d481af070e1b1c79a81fd060a0d8415d91b90da20a7c3a08f0b078a0fa419782d90d891b1e01180dd035e0e1c03890730d8b) (ReplayFast.packedGroup 6 0x17a432d4d4b887a16aa6a2c20b024e06c26a0c65f19c71efc38f877d19c534f612e8d3b887a16ba69bc1110a0534ce93086609a5f0f446d34d2d8f821982694d28b0f7d343e09f8d0e9a4f00d41a78d218a2619420b2c64b02ca04c268ac1651a27144c0984d1180ba09b2687c2231c4a343675583f299bb0fcc8aa865a962327dc5888aaf19ba2c523ccc7850f31342e39087889a1300841364d07804a037c16b4d05865a0bca681c5890a0b14143304d019bea42a48a24cff8c660fca67ec05d097933ee72f903e99f3111413285ae99ef080c0744cf5888a12f2679c0651dcd216600b885899e30c3419a4cef863243b41794ced9b66197a3f8c0170fe1234e00b88d299d7088c0e14ce984a20c5416b4ce781a6034416b802f035d3396090814a99c7146c670c64106ad1e9e07c91ac83f303bc3d3409983f202621f8c4e107e1315e07d8c5699bf03e49024cdd8bce368a66dc0672115336607c8fc498ef07fc63b4cd381f2444a41fc4e9107d3346021809c999b11dc6664ccf83f642ba665c0f301353326188906a998f0c0415b47cf89921f3a3e6c2010f991f0e03487c2998b00e43dd4cb18abe32c2258c05d0961109e26084268feb083c3fa44f5808213d265fc56124e932f62af8e8e8f6f01943db47ab81da1eaa65cc3ab210d32363418c8c83a7170c0e942df862e0b7a2a6c20f0a9932de2fe9092996b0c547ef4cb38b761a1a658c1ab0aad32be2aa864f074d32b6044808b1be932ae2738c97863203a264ac24905250de61a38378991b0f5433d4c6f861e0a6262cc02f003a09b262ad1c30002003c3594c5184920a5a627c00f08b9310e24d80ca9857164c2d64a1581ee1a1a509d0db00f1248627083190bfe188a343ccfb0d0d246e1228f2891f715d4743488980b2052a41fc4750d6d207e2c885d2902f177c2f58a148ff7042c19a47e1874e0b6484447d995ba2efc09f89a28ea31bdc5eb85eb14251bde2f685e9146113b636781548097040402544b185b216a4135c24b04d51226328842f08af167401a4427883e1222206c5c523390fc62ff90d8872f094482543638b3e1244301421b858e0baa0ecc23507661a0c20941d38c8a192c86181d1861e0a52030d11908b9005e036806b002e0fc410d806103a2063466e41d181c2033c281847500da0634744406183a601b400b83f10436074403781d9007611c423a8477072e109c0308363241e3a646cd840b09ea342c7524363872e19942ae9263241e01bc03683631d323b346cd8e81094e484404384f502363b243ec8e9080c3109c030840d09620d8a030c0e1019e140c238839701ea11d4036806f00c20d8c74c84a9081619bc7648ea5011a132417c920b0d3e1dac0f981f51d6e19d4765442781ea11dc23a803b00da0384067806f004e006427e83631d323b3422585a9084d076600b821b01c2033c013801903b213f4224836283b3074400b806d00d6076465581c10432074c09980e1019e101c69e850319dd101e2b081ea83b301ac00b806d18560fc410d920f06c633bc206840b0c6633920e9c0170436038406781d3087a11c42818cce83a70fc40c6806d00d6005c10d81d101c2033c22b8cdd19d2074c67784fd080e12846558ced0082132421184f50d561d4424241d380d6005c036806f19c20fc410d81d1098633c427880fd2422337c023823f09da339417c86f71956074c0ec8cdb076a06ec3fd46f789e207440e0883f1a7913b6336866b0815115e0c6866d0cd601b4037803b08ea11dc90783631d9a3a649088e91053e3a2407a91990d3e1a84356845708163a9222bd0f100da01bc74c823f05f20a1422b8c571b36074c7408089023643821cbc06d198e313a0ecc397019e01b403580610032074c05980af19b612a40ec811b19da337421181ef21d10e5e06f806d00d6009404580870112338c6558cdb05c60e5c16744279d220a7c11f91990d421bdc130436380da333c23884751d7909fe284851884fb141c28c4275847e348200bc1d107e2086c03580270032063413a827d198e09fc2138017012e0d8c33284ed0892498c2b08cad1a791f66355842321c10d8e0e8821b07e209d413f827d084e005c04b84e9004e006425c8448802f086c0e883f104ea09f413f8427098613a4663818d00de01ac00b83631a5a32c4278808d081a1f642058d228fb301ac037818d1a0207c408c802322663d3c88482fb19b21bbc6938229037206ec8398cf4802f086c0e883f104ea09f413f842708e6130c0c6811900c2005c0f880fd09e244cc3ec8921221249e47a786ef05f208ac376c6950cc1005e2618cc7023201ac0308d0d195e344c0468423081a48442058cff1a06011c11f80ff05f2005c7a7876503fe07f486f8d111a0e19dc68a4427831a01ac213920f1a1e189e02081190c4d109e9078cc7031a01ac6878cbd081a109c2058d40884f01ac6b284c9011a01bc3768d2e84ff09f40138019089209f466383f1094e102c13e84a904fe09d40358427010e32f427887d8884f09f425484a704fe09d41f8818d0436074409980dd00d6008c2138d0f1a0632bc26180ff0fc207fc0fb8d1119e6153c40f81eb03611f86020806b00de32fc680442784fa12a413f827503a2046410d806f00d61f8465e8cb11966130c21347f58a9e06c23f0c1f103a204643f0427f8942)) (q (ReplayFast.packedGroup 6 0x453e8458332a24b023c04a84baa22711440cf84b4a20740546905101a0d615622b9c55f0ae543862d885ad0b2a112286cd0ef0d4115ce5a485590ae6083c07450d18b2e098c2d650c784064312860c1a9028e07a285ec34b218942be10381e0a15b00d40d38f16a153491c34a50a38122024c1d3509d8cce07aa835c09520d5424e10a83a29f9706a47e5508b861a0c4c3025089861a0b3a843c0d3059d406e2c985ad2036332e02e85aa808b01146654f738c9a09347b95071841a43126ccc02f1b3141ae2158034a097002c3b5503d862e0b5a21bc437093540a618d8294a04f138c2355025834a15527b1c0171a36204a69cd0150ca1346e69c8d1b1ec63d5a6a4c47308fe3522811c52120e9406e2c9860922f616b2547c27f151d40561a49014a0331494328501782b606427fdc50f169134e67fd8d38a02b0d2c01a5011863a0a52803c067251d401631c85189ff70aa414e8d249fef069411681e49fe735447ed82a31f353fbe289834b0ca13f9e19e8d329fcb02b441c4fe382c20dfa69ccf851ec634e27f0c351085d31560348c549fbf048c90d4db3846636ca55fcabf1f0a0a9c69c4fdd8ac212ea5a4c55f0aa510ee288843a963b0cf419d8b1c93fb2d242f189fc9fab33fc2c3416782ce085a7e8c3270c6d3f2e28b85549f93059c29a4fbb877643ca55fc2a5055e34924f3cabf13ce09ec5504caf876a164c16386051f7606ac2af8caf0cee0e927ddc593058e181430484e11f76126c21585ab0c2a17da7ddcfbb0b260b1c30480950c0a0ed4056856119f221b424882f10626098c19a80cf021e00d40d381e69f8b3ae42a04fbb8ca63f141e782c70b26182430284e11f660ed404a849b004e3eea1e7c6530ac242021e6c3cd079d3f162af90809f7718741e880e903460e927d9c3b501420cb41774fb1835615627d6c3af07c2068c1d14efd87be3bf41d0459b8ca2115e2cd84569f53190429f4fa7a2be13e27d2c64d0ba53e8e2be86788fff195c3ff48cb919614727b2cf650e393bae77580e89f3f02a42034f8b83260792421c8431fa516fe13d85be9f0f139c33e4f8180e2491213bc27715313dee2b28dfd9bfa19f27b9c5ab00ba099a7b7c3191eb53db624190c6911f223c29e4f678a2219427b2c7850a7d3d76856827e9eb302cc7a8c05703d13d3621e827e9c3b063470e4f0187a23c027a5c50f0ca13d0e18e82928ea71a143a98440923b0e0c48e4f2987723b9629f8eb98aca19f26d1c657218209fa059c1e503d2040c0594d6b82c20e0265ec3cb06f12c4600f8033089109de13b8a828fdf194c3f746998aea32f213bca9f1516158413b88fb1e8e0ebc75c8b1124d61a642d64b119d7249ac2d74489888616ba13bc561108e3b940d58f471ad6110c24483af0c9619342cb859104ee3ca433a83a089132a7c0d583af1dca1a0c7a38d6b1b462a2c1c2843d0ca612242d6825d04ce3d0c12490750ce6141c2ea8b111d7714643c187810e4e1f1c81e44898ac217dc2ee884703563d1c6b58443034e194c24446998bba10f433087bf0efa09fc5484489887a238c24486610a0e1a626d1c1611d7535ae0d585611b4635aa59ec6570caa2cf26b5c1ab1e8e35ac2d585b10b2e099a6b5c1ab1e8e068c1d785611dca17dc94682671e8600cc1a6824907be19cc71a8d6b014611a47e84cf58ac202a467a4f478ac2008405484451c693d0e8bd8267069a0e8279dc33b0cae0d9275cc64d0b2e3ae2787cc130a12300213bc1a701223b148d182771e1d3cde78683a09e533ca47874e9582223a526d1c0cf01c2368c28184b48f33160c3cc85409e53037c1684f1d8bd217ac4f54f198bd22b7a56dc5e915b53c5e1d183a501263c32789c09101260e92787c3af1e1a00d40d38eb89e1b0d341a780349e17024404781e89e0b02347d24f01874a024c7804f0387a2104a71ace3509753c0634183d1213a0e9477ec3190cf53aee1a383dd1d760e0265bc3a1196e194277ac42b09393b163298ec49de317a43304ce199c214fa775c23708293b9e19c83549dcb194c8a64edb8326150a766c34707ba0e8a765c34707ba0e82764c5091b91122601a834d09113b161a685970ca138a63328e289d870ee434a4ec18446161275ec59d0ca13aee1cb83a09d6f192c75b4eb9874e0e8c18b82d09d6f0a3c2ed4cdd84463372755c64d07413a6e8a7865e8d2b1a5432d4e99868e0ea2742c3211d093a562b090bc9d23017422647ff86761ed43ff4e8f805e0b42746cbbd0bde288a435c5b10b5a11144354e898aa21942720ce41207d3a1610c83f29d030cec1aa4e7d8c8e19ba73ac3ab068e0f2c1d14e6f827e3502735c0550161399e19082ea9a8323dc6a04e63868e3c3272ed0a31bc9390619d92609c7b13542814e39a2920d5c19d8b1e9c6b127c26a84bc9c1f00c424f4e0b8446380627885889bff0eec67d48e5802e2392459c0171165238e00b88e29be34a342d84ded861a0b5a6ecc02f00620b5c073849e9ba308d472b4d5781c603946ab488f8f0e223a6e6c1931be937266cb86609b47009c6d14dc58a2200d26e1c32107e536ee8bb865e9b6708b40744da381c2127a6cdc3dd0d01365e2b087bf0f8e1df43cf8e9a9adf1a0c33c4d6b8b22176a6b2d0a924e1356e27083191aad10e621c842b0b55355e16b8033093d354e2ef8dd89a9f) (q (ReplayFast.packedGroup 6 0x3bd66c184a11de9476e26484c31b0e362404a91daa6af35c49aac5331b154d4e1548d76a6a34464231534f82f635fa9a6c6771f8e4d2e3168d8ea69319dc6c7417782ee35fa9a3c5bb083a13442325345924a491a6d2c3b5014207aa41acda510694d0e2918650a18714b4861534181ea089a68fc3ad1a3d4cfe5d0899b027e2b52812c55f20494cf62b084b4920b2014482813f10e94cee35791091181478e32991e2a67300842355337823244c299ac05302954bfe02b865325fd4cce02d814aa5ff10ac97f533183ee48da997d13f22420bc297ac4d321f9420e1c28c8e9fe7015c97a4f559e9e482c691c01308b9347e841820d07412afe55f8ff29a333dcc1344d17825a06ba150cd1f05423d5468b8d1f05423d5468c42a19a3e0aac15682a11a45345e1528d169abb11d42368d5ca32f129c2a292c0a14b088c85c4f0187563c02850d03f214240ea768c8191255388685285429c2b025404991968d6f177423b86b69c2338547084daf9b5e3b440df8e209eab0a9c15782ad1ea94cb688c92889c27024c0488347210536c60df8db09b5336a47094e99812602441ee8e98a65716cc2325329812602448e851fd812602448fe51d187560e923e1c7c323a2333a972c59925c94c9e287855aa64b11440cf84b8a64700cc0188350a5d316449744d0785e20bcc68391c6a64300c428a8d5f256e154a775c3b51dd54c7e1d6931f05863cda98fc035035a3c5a98ec59300620b1c1a78e430196420c27081ad09354c6e049809501954c6616383ad043602c6178810501614c5e1cf8650a62b15d433c50a39876428c6505313a2e21eaa983c47508f64c1a988c48d0c054c1e9838c9ca14711d464e47f78c9219ac01580930036023c85187f710454c3e07c80f71905054e08c8152850f08fc14f8286a61b17e464751298cae44a4740530b8ca617e2984c653009e09b412582690cd6483404182ee9dd747c477551d5a3aa4a2227fc4a5020e135427f53079932017497a5305847e4c0e17c8284977b2ef409f89a0a6031a7c03b52ff8952113a97ec4af1aa94bee0fe87d6a5f3043c17952f781f2481272fc6571cbd4bd63299228a5e719a43358db301d204140f552f18b3218122dfc6590b7d4bbe1cf854d196d4bb62cc92eb8c2a1812733c3bb20760fb41598e66a593176c29092c906e61942974d2af0bb54b9e1619082a5cb18542e952e38c2a3232881d103006945de27391769963124c65852e18afe19f296fc4e709be1c2a849c20f2125491630a85d4a47b143c21b50b784f649127afd0b70cf9347e7af923d1a3d3d7e7af82a3053e3da27afcf5f05523e32698c2ab053a34c296ec06301ee0bdc8f052db8a4a456a96cd2bd05521c5a96ac66d05dd46ae20f848523561102744ce89074d3b5e32b8e068feb0b1c1d283a10c9a04b43fa86089b4b4b5476b8da4a5af04840928554a5ab07046d24da1838206ec6d04289860a0a22659c4d119654b4e20491a0a5a303b403d4f879f0e188a8a9c31905ad451e32c827b2459388e81d83bb228d386e34191690cf9384e7098d849b6f36dc6bc48a3a2a6228a709ce2d037a386a6dbce13037a388a6d2cdb70376369276bc1bf1dad4b3e51792cf146128be2f585df145d4b3e2f18c22914f229c07452bd807a4af2966c2af00fd4b2e01e8078a5930c6c8ad47198de21c62963c2a30e014b161d981e6a58743fc16741d7841a0e740eb52c189be45ba95fd0ff208d1c5e38b8328a1cb0bec87252bd855201da95dc03900f13bd626a8ef4a5730d041c752b7841e06ba7f0c03300623f8295ac1bd0086026a959c04f0b5609b2958c10d0a06483427d84d509754abe128831505254ab6007801521a94aae26984c70b050da6032806706d14aa62498d5ea54f0c7414c52a58cf215d4951c4df09354a86118929f87a6103a1afc35f0cb54a7624c8552a537017483552998aea3fea94bd0a50a7d4a3e2dd85b72005285617c8a1485970b2c15f8276a217080c0488111221506560ed8194a34b018c8d2528d8b92417a0cec03b023606ec07a819d21b201e2945c1ff0fad476e086806b042a476a944c4c908461172169c11b03de067212cc2d3059e0964301528788060fe4337528183fe053a93cc5930c09481e1c19206a4b349643a352759d721612936c3b91d71499e07b807aa4c71664721526181fe0fca92fc5ff093949663999246a4a304fc7125247867a0e3a922c34106c940ae238902aa47f01c403692338a1e15d429a522f80de01b4326837c8d230cf43485159a2b2196a916c34107760d9290ec5d70c9a0e026fdc3ad1bf5486e1e88f5aa427151430152119c860b1c75551e5863243fc8f24fdd8ba2404262bc04118ad337e2618cde9e071a0c7814fb1815a3f726adc55f1f6133462ff8d5a84370eb410d40f181e233427e5c55f1f9546461849190a41f019c93c46ff83e61bfa905c0652531481623d803f00f11c0638086a500ee001414246b399be11d483e81510026000c35951ff8112438a686cd0d229147c6196832b01d1470e1dc914a8c43188433d51b984ba0acc17651b1827e45228d6c05b0891466e85c909ba13645228c5c67b06323bf41d2812d0361397e72f865aa30f122c2a951778626407a8b4c3d907ae03a2781c3ab1e05457e17982f106560b5a682c0a11a0945563028cb50bb5) (ReplayFast.packedGroup 6 0x32a406880e3052609246bb82a91afa0cd4833cca91afe0aa46be840907f6430c6ba40759b0a363c2d981ed06ba0554369876508c6119403a800f002644c4184830326d236027eecca901a2038c15682af1aee35fc6be8c9506e20db46b8821720ce35d20aec0e3052a171c7ee8d8501c60a4c0ae8d711b1a0d7414a85b303da0554369907d0eca1a949ae8ca908ee01f40038460a78f35dc15682a91efb36347be8d7ca5b70dc496d53c389a2134c6c293c18a4e362a97ac52b1b0946468c88d7ca1fb0d7406880e305264abc1248d7b1aee022c18190fd25ea3ba465450fd86ba4abc6bd83030116038c14982491aee007c14c80d120d232a410b90fd1b1a13442e48d84a187085c6c68ca901ea36040f680e501a2038c03190c306ba325495782991aee35ec2e485c71b0a363c2689393226a4b2c23a913d8a063622861c2171b1a32a407a8d8101c630fc15b8d77055235f47be8d8f06123cb46c285c9052a44fc6bd90c30116362c2698cf29efb034407185c71ace0cd489f93809e5b07b418484d1241633cc045800f1af611942d9913e856f085c6c68ca901ea038c124918921ea36142d985c71b1e13443668f2d1b05085e65480f51b0207b407180dd01ae30fc10b8d8f278e0adc1568d771afe092464a912127860dac1ae85b30b9a361432884772782362c1078d731eee426489e86d320fa360c3b286a51e2a01e428b80070f5a117c6c484c91ef90ade9e382171b1e32a407a8d8103da038c03193cd06ba1ebc6bb803d254e0a4c95780770ba208f46bd869f226a361418093932276133c6c5820f056e35ca9e6cca901ea07b49e68d77007a463c03b53cd842e363c65480f51b024f0c6c28477278201fc6c5869f041e4f2e36493c9a13235ca9e3cca91b0207b40718d7d05f64efc1ae91f6a77f32a46c083eb05f603d4888cc9525b235da10bc217275d412e95e8d76842f32a407a82171ae6083c6c584d3277e36040f680e301ba035c0318c3f22220ab46bb8d7f049232549e0912106ba0dac6c285cf0ca204bc78a8d83232644f4825869ea223362c269911106ba1ebc6bb90fd278b4abc0458d7aa223360407a81ed22221d048c851f781ea0fac15791f707914f0e07185d121e94f0607a81ed01a2038c23b84cf18aa0bec1808d7d1af64c0616c8332842f4efc0f68ca90112085c6c285b509a211dc34686bb055a09246bb4217843205340c98217187e430c08e93bf01c632a435d84c7099a36246c39301086207b407180dd1b2632a461f8c9506ba44f46c1805d20c241ac80a85cf1a411aee08e808903da038c35d53bf81c632a405d830306120bf46bd8d811afa0944108820d1ae235cc1ed93019aee00f415691cd21ab0d7414943db8f5e0f6c7fc4005a1aa1dac0029300a5eb081c10a8d7525ea362a15ec3031b1e0bdc6be8cd905794e0e9c185b3254d4e0e05d93bf1afa1ebc9c18d76a77f0bdc9dc53bd9b264eec6c093bd26d34da46bd53bb85f60c249dd53bd85ee0c0c9ddcd7d1b1e044c26d91c0a34f16cc8d353b9a55e35ea9dbc4df1b1547a6085830f23d235fa78dc2491e354ed6187912105324e3c6bb441f8982107c24245e5863604340c58d7503e243248348d83003e107414a85b30bca05529d9c00b029d4ec63148d88a75f18ac6be53ad8c6a362223ec47d275711ac2148d82a75307f403283611f9e4474898913900220a2a7e7c00b001a3f3a8f9c08b048a09d48f98d770546443c654512785ea0c3c1888d791b0209141b0912705154e9e6c780d3098e134c6c49355a0da362a783cd7106ee360266cc5c71b1a035406880d3019a3364654810d27324ddc6c44cd98ba236142e38d8d01d600f423b82ad00f61a7c89d8cd91e0e35f266cc1131b12336426184c71b0a17446c74cd98226362401e85b326aa33646c25355821e35d40758063011617446c7830321fa1dac6b881f526a90af60858ca9021e35d40898d8901d6034c15e8d79274e4d2414a518fa1b6463a9d3c0eb021632a40898d89021e35d415e8d7901a64ea46c293a705294ea60878d75021632a40898d8901d61aca9d3c0eb021632a40898d89021e35d415e82551af14d2661f84c3098a36148618d8a857b022c0f882ff053e43f484784c5098e36049a48d8a82e30bdc96c82bd22d903fe0ff81f51ae235d40b880ff19514e9661f812d0ca200bc18d85cd26ce0a6a9d1c5cf0ca14e866bf90f91aed0056009801522661b3c142539f8ec21d8c83e90d722664e760088284a737172477d846aa73301ac08580e8a72f0e1c0dc81aea72b07cc17d876aa727022c180911ca72305cc6bf51cb85f20bfc6be91cb1af54e3e14f8d7f06e235e278ac42f1e294e3631a8d8ca717362c9c4c62d2691437686e822a81ff4dcc6be80ff055200f403d869f0eb64e1c6c784e12512361a9c3c62d1af94e160848fc719524dcc154803d26e94e0e156803d11014e061d882f0a6ff0fec6bf4255987e09541299342a3b7133c8ed8d8aa6fb18b46c4537ba2c24de62048d7ea6ef18d46be537581f201ea0c4c1891afd4dce23a9371831632a29b7c4d108c54db603e82a7055a35e49b5cc951aed4da6957936786da35fa7b5c08b1ed54d961ae93639af63b746b953618a5235c29afc29d054635dc65487098c5a1c246c4535d831e35fa9adc0ff060e0a8c9acc4751965)))) (q (q (ReplayFast.packedGroup 6 0x11d43d3415f9af20bfc6bd80c3006200a4011801d060e363c0178c3f0bfa349a061cd7905f235f403a802905ea03041828d81004603a417f8d7b060e363c0178c3f05ae411c2fe832d1fde0f9a060cd79060e363c2708d8709ca361421184e71b16008c8e28d8905fe35ec17c8d7d060a360406480c50186030417a8117005e186c16882d705b20e1c1ce8d771ae608fc29c8ccf0db21b7c3458743007a15b4654858102bd47161838d8f00ea136c8e54eb786923adc75e51bf898e13442668d891b0a361c04a87b2a34f0c4c074833509ce24d2825cd7503e20d7407580cd1afa0c7403a8073022a35fc1b68d8127760fac8fb83c91b1a1cf42e3913521ea412a8c8c3011af51eb60fe913500ca09549c98d7b0d3e1d6c00580130ed60c1417d8d791afa4644654913f0b6617443d68d84a32347a4957518f83fa43f48c7914184aa30fc03c847508fe36146c681d3268543f60fe806504aa00040038003007a053c6bb86d3221244843b285b30f5a36142e88d8f2187131c184911ca0cf019c6bd808b0d3e1dac6bf8fdd9b0207f40bd8d709efb0a8c9334a13a6f635d2501c31322811d7e3af820103ea36046ba937f237d1d7e23a825509a201a4181808b23c21dac360907d0d3e1d94501875f0b7635e48908c6f1aee0d7401e807b276a35c469192808ebf022c18184d100d209543af4a0380d209543608765234d02661878333066a130c26f80991b0e46a43b18795140635ec181861294070c3c26f8d8723521d7488f89d70eca1aa423a83b104aa0b6495782511aee4b7c8af803d079601ec6c0938f061235c40fe8cd293af44fc14a8d7b047a1aee18182b8813316cc04c8d79061e0cd419983b1265d0266261825500d201d42dd8d8f09ce0c4c33b8d810ab6471c0748d7b0122091404c8d728ab70c140368d7103fa0d8491383e907921cf439f910927664782276cd7d0867363415dc62b1b1d0a26905845c84f319dc6c0418986c213b414440d7a1ae246a03acf2d01ae1aec6c482550312361403a8d7901ca11ec23f8d831b1a417c29385b30b8a14ac6c58d8f1ae23ba418393a923fe36041068d7281af1aec6c480d7098a362c0c481c98a4e361206bcf2d0d76362412a80751af2035c0448001001635cc105820d1ae2360450982ba81af1aec6c4825501ae01d46bc81ed04f2363415381c9238909e60c48d8504f2363c140c5c50bed09e635d8d8904aa06246c280751af2019c0f68307223a44d403c80031e9e275a12ac0f901fa09520afc18b1ae9035e2d980d71952062c6ba81891b0a1aec03a8d7901ca11ac22884290866361c25b808d02be35c49078d81041a08546b9855b1b1614e45da40d78b6606246c280751af2019c0f680e501ae11ac228841b0852361c6c1808d007e084e88e82118eae110206bc0751af20c1414082791b02280c06b418980ea35e40c48d710422360418281ed041635cc04486bb1b1208146ba80fd0426362c03384c323c21e4c7bbc5810add080e23681dc83131aec6c481891aea130c07e86b31e59062635d8d89098601d46bc81890406081c6548d731b0203e43e54f2da6ba32a2774c4cf1dd23612779d07d02a13ba626984cb1b1e361c218840c9b870fa41e441c9860a36040e48a03a1b601fa4ebc52b1ae11aee07280d10a05179687f82d687b716642ff85d486eb13ac6c142b781f603dc12ad3711ae907260f68211041a0f6c6b8417781ee4af206bc211041a4f246b8407580ea038c61f92db1afd01d606b81c91b1a05dc03a83751b1d085e9b38d80839305dc03a8d8f1ae2034407181c91b0a17942d98ef28393038c0aec25501bb172414a40d79ae232a410b80d680eb01d40ae935d01ba085c6b840dd849209446bd825300ea03446ba8203040e35cc1d48d811afe0e2496982ed13ad035e6ba82071b0208246c582031ae601d407180d7052605741ae8d8f2132134c18486d10d761d0407b919081af35d41038d81040635cc03a80e501c6037406b8253049209446bd83a9071236cc118893f14060724373874d13ae370c1764217995201d407a82b71b1e05741248d77007a01dc34f86a70d921c6c7748d81042e46cc7be4ee983da3cb21edcf7722650ade65480f500ea07b49e190fd1dd20004001803d226235dc17e8303056e35f41ed8d7a9dd301d487e80f503da3ba403b800b226d3ba6031807503da03d487e91cd21f635cc184820d1b010dd68f493ae82ef038c14980d11dd101d61ba8d7102ee01d21bacfdd06ea01d27eec0e30526007c068906900e93cb6899820d1eed0dd61ba85b31fba171c2e48d8f1b0a179626880d10716360c1ae818b1aea038c8338d890bca360479680fb1afe35f41c18458a0cf134420e80fd08da3cb422f8d810ec2083410a907d1eee4a046c54fdd851e36348f48d7d055635dc027826d0b224acc86493ac86eb03440718ef282c713446c7407583da038c654807521ea0a5489f82991aee4f1c6bd835d05524e3c6c7808b060635f46b88d7f20ce0db422c90c31b1235d49a480f904063ddc89840759fba3634654806303da038c2d985c70b92363c6c284d100ea35c4108820b040a36046b98d750612022407a86cd22f2360c88f816305264abc11e8cc71af5058e06e80d7187e0a3c9c7837502c63c546bb40759fba36342e38d8f0b9236142688ca900ea) (ReplayFast.packedGroup 6 0x9140ad8d7103a2363c0fb80c1006201d461f86730ae215bc29b85391b0e126c8b6838707ce0ff41fa8d750cde16042518d888e03056c6b881d11b1e35f413a815f1af20d846c086771b160adc0fb80c10112019436e86c10e8600c42b885370a72361c2ff849e8dbb056c6b8815f1af209d41b08d8103a2363c1b78d85099e1b3e33b8d8a84eb35f40d0815f1af20dbc6c2815b1ae2008c014807504ea360436784bf0986476c0748fc719521ec46ba46cf9afa0adc367427583420adc0af8d7902b635c43e5836f1b0a056c6b88023005201d425f84c301d236240868fc71952330c6ba41a1856e07446c7815f1af2056c6b881f706de361408b803101ce0c7c18c8d811af60d841c486dd0d9e068426485371b0e187424f41d182be35e40ad8d7103ee02241b78d85018216ec26881d10e1235f415b82750e0232a41b0905b1b011c260e8836f1b0a057c6bc85bb02b635c418691271af507461b78d8502be35e42dd815b1ae2045c011802900ea1c243ca80eb04aa0adc0e880e91b1235f41b084d909aa36046bf8d8b1b0e0fec92e87c28f2b056c6b8815f1af20dbc6c284d103ee030404480650d7e1e542dd861298ef46a46c3470186de1c046c2470986de3614268815f1af216ec0ad8d7103ee0224060811706ba44c40e8c36f1b0a056c6b88117004600a403a80eb04aa03a46c484d909aa362c63b8d8682bf00bc0af8709056e07446be47098326057c384802f198e1b3a384c36f1b0a056c01784d11b1e0c74384829a82bf00bc0af831b0ba74d9c149415f82b600bc0af8255056e36246be9095061e4d7422c834b06f632a420480f51ae9057e2d98d8102be36342e185c70ba60dbc6c28d8f0e031344367c15b1ae202240fb8117018244c22e9c36f1b0a363c268815b1ae207dc04480650182045c018802f06ba46446be82b705264abc8bc86c101ce35ec87787650712068429b8605093e361c211846482bf064c1b78d8502b635c4011802900ea17742e9831d0dbe1b3c25f84c301d236247e3815f022604346ba869f1afa1b2484c835d277d1b3e0ad836f032617742e9831d0dbe35c40fb808900ca03048f0907d21aa42622e9cfa50ba6192c09844ed89ae36221b7c15b1ae2472c0ad8d710d9e13b46bc8d7f06c236049ae8ca906de3f3c2d9835d00ca0304018801d004600a403a8c3f20b61c046be87b307f636241f382551e1a344c1538d8d0b8217143288d8f025e35cc0448f2c9a2700c40148023003a056c6b886cf06c236040608fcf0b660dbc9ae8ca920b60d7403a8d7f0e0235f41fd83e71e1a1ecc6c482551ed635ec76e8d128e03056c6b8935d19523f3c2d980c1022e0adc15192370e01416e18883171afa35ec15b82a31ed513b67e786cf06ba00bc2e885c9212a13b21b7d05b06de360282dcfcf0d9e0d740ad8d71005e0d846bc85d1274e0a4a1b7c36f195212fc011802900ea416c074831f274d416e08685271b1213146c5436fa0b612fc7e786cf06ba056c6b88029005e01d48fb80d306de363415782a71afa47046bc436f8b9217146bc8d8f06c20a8c2638d811afa0dbc6c451f780ea0a4c6bc82a7054636346be85c5237e363a82dc0bd018e3f3c2d9815b1ae2030408b913320fa1c046bc85d12786363a738c15b1ae2008c01480751ce13f3e0188fcf08d539c673881131b0247041b08d789f9f056c6b880c1022e12fc27184dd09ae362c6c38d8903fe023412a8f4e8d9f056c6b880c1022e1b3c25f84e309ba135c6c58d871b1207fc046825522611b3e00e8fcf1b121b3c82d8ca88d9f1b3c6be80310a2611ac0ad8d71022e149c6c581ff029e41f415b85b302b635c40608c3f258e35e49d185d1025a363c6b984d323fd1b3e7e78d89004600a403a86cf02261ecc50193a69f9f4f0412a803108d616cc289815b1ae2030408b8c3f03fe131489880891f9e35cc6bc812d274547969468d8ca39707fc9e046cf82b635c408b803123960c3c188830d1af236046bd846b0b663bbc367891aa397056c6b880c1022e00c4011802900ea30fc07487b3273203ac0878d89195235d40f8814f226241f404480010d4a35cc03c812d025e11fc83d8d8ca3230c3c86ac02f21a9331e1ae82968e130d2c68946dd8dba460c6634275856e16ec13a87091aed3cb635f87950c25336607a81751ae90dbe1b78d7e999f01d415282a71afa4e646544cc7848a331a3d3c5fb0ca11b7e011802900ea03ac12a80e909b636220b5c2d723be0b420afcd89022604346be8ca908ee4b32095c02f05290306060815f042e0d2c0958c3f06120c046c78d7b0bfa34820afc0c105ea00bc149412b81820bd40178293018204ac6c78309042d04ae06082f5022e00bc0af84db09ca139c2708d891b0a362c6c3816b05360d741ca812b1ae24a0483f9288825700bc06082f502d60a6c61f812702560ddc6c091e523210e5623a8f2c82d7187c0afc0c105ea008c014802f00ea03a40af82d71af60c046c0829519b24e820afc02905ea008c0608031003a00bc61f8f0d0a260a54061c5cd0ca1030605d82f5022e00c400e8023005201d46bc8307060a0be417f8d8f1b0235f46bd91c51b12030466493991aea32a406183871e1a0e741ca8d7302be1f846bb86770c4600f414f8d8b0b0205ac28b849f1b0e466486c8cce82d7032461f816b1b0a)) (q (ReplayFast.packedGroup 6 0xb7c6c78d9326ba32a403a83070fc2471c0748d7b03123cf4878869f08fa3614268868688fb4d74654847d26ba32a403d803f27551f861838d9326ba32a403a80e7097e1d8c3438d850f664ec2343c4770d0d1d8e9ae8ca919b2005216fcd9326ba32a403a80c1062636240748255097e139427084e71b0a361c6c591a9011a1d8c88c90d70c3e280c440803d1aee44846bc8cdb1e7a36046bd861b1ff20b7c1ce83990fc1280e9ae8ca9054e0ab46bc91211aed275e2008d748f97160483247c38eee13e23d3d0691df64ce23cacd7d1aee1c2618693008e034edc6c3449f893e06ba37cc4c308da1be21cacd851af20be40348255097e18b46c784e109ce361c6c5808d08460e5487581f51aea062c65492890eca1aa403f46dd83ea35d207fc3211b1e13846c384e71b160e54211808d00d2095425f824904a235dc6bd82f701fe43aa2f8c1ff04023c1a21ac43509ca363c0ae86291b1910d621a80751c4d174e03a84352381127e1c38c46886b31bc0898d8906df35fc1ae837106da0dac6b8918f1b010c562c985ae850b171482f840d0be210d42d7423f862a043465482791afa36346bf836f093e35e415182f9056e15c42d985c51b0a17e42e9868708e2360c2d48d77047e0a14878869f2579174e7748d8b00524d822b8c5f71b19127e06985c705320dc48258d7088170c742e38e2686df044418ac4db0a050a6e214840c84f3136c0aac1130a0502f66e18d80802b35c46c982b71afa09546c4807500e606243d98d8508ee02f405c80bb02aa362c8ee84d900de35e466785b9002a4e7c22f41559ae2364c15b8d7d04aa362403a807303121ecc6c28477017a02e40aa827908c601bc2dc8d7882ab11dc3b0876520fa1aa40aa86c506ba000c9b64189995203d46ba93911ae20adc6be830f1af20c446c082a70626363c2db80b9031109e603a80eb04aa36246c982b71afa280c6c787b301d2361426a80d70846361a10bc30f0ba5074618d81d102ba36120e8c4cd08461d6c995831b2276275a0afc75b251104ae8628d7281af11dc77f40c383ea434a060c113140500a66ba8ca9005203046be80711b0a13246c38d7f019e12fc61f840b09461402014c0c300ea00a418991dc8187008c015801b005a02546c98d871b1a13246c285c52345030603780c11af100a66ba8ca91afa00a425f807501d203046bc8677209636041f58ca9005202f406491108183330c13c4029863a0c7c6bc8cc31b01008e61f803106de36140af8d73025a04bc01184bf09a2133c2648d8f1b16361c2a787a7093d008e0af8d7302b635c40608117004600a403a86dd1b16035c0958d8f03a2139c07480c31b123f1c8f38d7507fe35f2061c0c3042e35d2061c36f1b0a4dcc0958d8f0dba362c061818b1952056c6b880c100ca035c38081d124e607f413c40c38256363c0618d790dba362c0118029042e35d40c5917719520a8c6be421781ae04ac6c781d10dba362c380815b1ae2030408b81f11e9d04ae36e8d8b01ae1c040af8d7306de36140ad8d710182045c011802900ea04ac6be91e71b12085c6ba81f10d6632a49cc84df1b0e02347a7421781ae1b746c5812b1afa056c6b880c31af21c04060836f1b0a16ec2b8412b86de36140618d790b761b746c580d70e02056c6b880c1004600a49af81a103e235d40c58c8b19524d6c6c440d7818635e41b78d8502b635c4060812b01ae085c6c785bb2752360418883171afa35ec9af862d1e7a3624382876521be4d1c6c390591b05035e07380c31af21b746c5836f1b0a056c6b881170172095415b8d891afa39c4189830d029e363c6bd86d10b76035a10bc0c31af2056c6b880c1022e0c7c18c8d811af607f41b091d68257030c6bc86dd1b16057c6b9815b1ae2030408b854f1b0e023409582171b1e0c7c6c081fd2369085e0af8d730dba362c2a78d870a6e030c6bc836f1b0a16ec873412b81ce1b746c5815b1ae2045c05c8255056e36246be8e71029e1b2c3b6812a8187030c18a8d7b011603041878d7d056e056c6b8831b1b0207f408b8f4e8257057c6b9836f1b0a14dc2a787cf1b0d030e36e8d8b02be35cc097812d02b635c40608117005e30fc380812b1b1e030c0e8829b06ba44c40fe93a51b0104ae384836f1b0a056c6b88117005e1e546548475025616cc231876120fa0a4c1ae8eef042d1e56017829323d24e1a384c6dd1b161c040ad8d71004600a403a8d89191613646ba80e903e2043465486dd1b16057c6b9836f1b0a056c6b880c1022e3d3c62a808d08e2361c6c1854f20b11c06011802900ea03ac12a80e909b2362236fcd6f1db91b760ad836f0aca057c6b9812f0a6915c69d48d811afe0fec8b041d182be35cc018802f011602346bd81d11b0d11962ff915284eb16ec9af81a083a313842ff82d7035a127a0d0cdd3255a11920afc15f03a2363c0ad8d7101120dbc6c280c1004600a403a83130dbe068407481131b12130c87141a183a2363c0ad8d7103ee02241b78d8500ca030425f84e109b61b046c38d890eca06820afc1d11b1e056c6b881f701120dbc6c28065018235f415b86dd0d821d940af84e109b6361c6c481a188460e5422e415f9afa0adc0ad8d7103ee030404480650dba1b043a19179223e057c6bc82751afe0d846c0835d034207446c786771b161c046bd815f1af2) (q (ReplayFast.packedGroup 6 0x3df207fc0e11b1200540128d7905f24d7465482a3056e35c46bf80ff0b6605746c7823f0d0e133c6c5818d0051057600a80251af20be415b815c81ff00540128d7905f20adc07f8d8f02bb134413a40ff81c2362400a80251af20be49ae8ca9054608fc26d85b9222e361c4908d7b1e7a43c434f870d06e903862298015004a35e417c935d19520a8c15b807526b60e5423a84c31b1e03846bd8093063203a40368d7102ba1f4c07f415d83fa057c6c040e1804a35e49ae8ca9002a0a8c9ad8d8f08a60e540708d81063e05740af8d710d7202446b981fb0d9d057e0ff86ce82bb00946bc808b09864d746548475002a0be415182b701ff018c93940e1804a35e404584c326ba32a423a801505f20a8c15b806324e607f41bb4025802a009418e8d8f26fa0094073850281af35d405ec18d1afd00960378015056e4d74654806300ea00946c4910d1b0e023406b8d85017a132421182af055208fc6bb8d7f1b1e43d487c8c9506e20bf42d98d811ae207f434740d7804a3624037807509ae03a40168d931b1a17240cf40bd804a36249aa80251b1200549ae8ca901ae11dc11f8d8f017a108c26482fd056e02349ae8ca900c61b043b8848481af132404680251b1201bc00a82b726ba32a406b8d8d047e363c17e80e10d1a46942d9803d21ea35da070d35d195208046c081d10d3e01fa06bc01526ba32a403a8d9301d2136c6c785b505fa445c05ec15f1afd009600a8321004a4ddc6c64025802a009404cc5c7269500960ae8d85002a0c8403a9387052a03fc7134015a6ba32a46be80151b1a009404c8d89017a35e418785c9086902f604c8d891afa0094038807501c202f426384c11b1e361c189809501d102f60c480e101ae35ec17f808b26ba32a46bf80991b1209546be802500e202f40318075223a44e448d835d03a6363c18991a101d205a41fd932883a735f405e80d71af60bfc04c8d8904aa4d7465480630312022c79641899afe35f47928fdc81c3035c6bd824505fe4d746548d7f0132362412a8d7d004a018c25f84e309ca362c6c780e102bf05ec0ff8d7081c3022c35f91830d75035e9ae8ca901ae0a7c3ca40d78132362412a8d7d004a01c405e80751afe03848e380d7097e138c26e84e51aee362c6c38d8f011a46dc18390d7031103866bf80991b1209546be802500e202f400a8d8d00ea35ec04582ff1e7a44e486b815f01c203a425f84e31b1606260bd909f1ae1038604a80e11035057e6bd808b04aa4d74654806306260c446c78d811fba430a070c5c10b8a182c40e40d78e1235f204ccd7d20ba009601280990a05009604c8d85017a01d46c480251b0e057c6bd8093238e47046bc80e100da35c49ae8ca901ae334c182847c81af07c40fe80d682bf361405e8d890312074c6bc815f06ef4d3c6b841d383120acc6c280bd26ba32a46c480251b0e46a43ae876d013200546c6807500de074c18788a7081647043058e2f1b1e024418187cf1ae6334c0cc88ac831300946c38d851b1206248ab8d78831302f49ae8ca923521d7488f824523421aec6c740259b0a3624261935d195211d412a8099017a018c01280e11af60cd46bf83111b023f749a8939281c301d491391c6804b026403a8095238235e46c284c304aa02f49ae8ca900c603846c7831301d200940368d7102be35ec2ff82d707a2156c6c0415f89864d74654825500c635fc1fd8d811fba0d849c9913912350386261935d195211d412a80bd00c60c1c1bb829f1aee35fc20483fb1aea36040f987091af6419c9c991192406117a04ccd8501ce057c19a91bb097e02f400a935d195202646bc93791aea03d40708d89080a363c27384e10312362c6c39119011a336c23ed37f1b0110169ae8ca9060e0ddc14f8d771afe0b641fd8d7b1fba1d7c669870081c34d7465493791aea03d425f80e701c2036c0318075047e477426a91c51b1e362c6c381f5011a44521bbd35d195209549ac4189a6ba32a411f84e118ee362204cd1bb0cda005405e84bf01ce363499785c71b1e02646c4818914250b7e95787af05e106269ae8ca901ea1b346c184ad09f502669ae8ca90132362c3af8d7b06de4aba0afc0e7187e0cd42028d7e81bf11d49ba40d793ae360205ec0150b6615c200ad35d1952364c00a85b3140602f46bc85d322421d8c6bb803d01ae36142da84771b1e01ec270869f02be361a06bc30f26ba32a421a84ec817b00546c980750b6e16e46c78d8500fb0c4c7c040159afe01f400a80df22fd00569ae8ca900de35e4153806d002a35c46c081fd211d01f66c9935d1952008c03a8c3f05be01f415382ad1af235dc6bf91c10f5e09241b890f9097e0dac00a8f151b0602f43668d84817b138c340407d85be363c6c985dd26ba01d423e807d1af217643f091c701d235ec0c4831101163cf46c091390a4e4f0c66d8d8a80fb11f416f8d8f1b2617749ae8ca900ea470425f84691b0a3e9423b87b31b12135426c93bd1b0e362c21180d70eca1aa405e87af1aee00f403e40bda6ba32a421180d70ec21cfc0468477061e0d742f8868d01ea00546ba8377017a45823d9d35d195211dc6c98023187e09544408d7704923c546c186f9007e1d94354937488fb364c9ae8ca900ea11f46bc85d3061e44846bb8763110236143d984351b1122069ae8ca908ee00f425f8cba88fb) (ReplayFast.packedGroup 6 0x1ec095807b269e35c40ff8d8b001a00546bc800b004a35f49a68004817f09040b8407b801a00546bc800b269e35c400280eb26ba32a403190fb000600f48988d7706ba0622005d34f1ae2001407580d326ba32a40118075187e022c0468089017e00040058d7b1b0e35cc03b8251073a41cc34f8337218a1b242a4814f1b4a4a1c91d4015802a0014075807b1afa033c1f48717002a0014075935d195201dc06e800101ad033e03d8d7d002a003406780d7000a4d3c6b881f11aea3f1c0ff8d8b2712003206ec005269e35c40f88d751f8e07fc6c580eb26ba32a403f93730391035e03d8d7d269e35c49ae90071951033e9a78d71000a03ac9ae8ca90116022405f8d7b1ae6245c381407b802a00349a78d71000a03ac9ae8ca9021e35d40f887031afe0d741fd8025011602249b14025a69e35c4002810f1aea07c4075935d1952018c9414015801a4d3c6b8800501d6035406980cd26ba32a403182a3199e0a7c6be8d8d1aee35fc089810f07f636246ba81f1002a1dac34f802500063d3a00ad34f1ae200140878d7503e2022c04493650029009600280eb26ba32a490280791b0611d42d4805d24523612006d34f1ae2001407580d526ba32a40318d8103fa00346be81131b1201ec6bc8361211e0a9c22d8d8d004a35da03dc00d1afa01ec6c08011a6ba32a43d78d77007a00149a78d71022636240fe80eb00c6425495782531af64e4c89a9140801b01ec9ae8ca9001a0aa415180d71aee09246bc400d800a03ac9ae8ca900c64d3c6b88d8103fa003488e91392212033c6bc836101ba004477740cf80f64d7465480cf007a35dc0c4c249000a03fe0698292819f4d3c6b88d8103fa4d746548063000a03ac00690fa81334d74654803f019d003603d8d81269e35c400280d3011600040068d7b013235dc12580d7019e1a7c87880dd192a35e206ec3610505035e00280d326ba32a415182931af1033e00280eb26ba01dc654409980f64d3c6b88d8126ba32a415480991af20d844074099a78a01ee9a78d711b0207f400280eb019e4d74654802306ba035c6bc819f011602340058d7b1b0e094404c8d83253635dc03d8d89022603746be407b8046022c6bd8251011a361c00280cf253635dc005800106ba4d3c6b8935d09d203fc6be811500f61a7c3648eee80f74d7465482a9000a03ac06a807b270a062206ec14f21b64af204cc19f001600041ae934f1ae207f400280eb26ba32a404c8d7d0226362423d913700f102660cf80891ae6022c6bd800b06ba4d3c6b881fd000a4d74654802300ea02647e38d7507d6053c8b586d103721d0424f409981321d6c9c68251000a034c89f80dd03a102669ae8ca90d3e1c346c68099227d067e1ae934f1ae207f400280eb01a64d7465480630ed6447434f86eb223244240d080ff033e35f46c1815d0e1a0aa46c68d77231243d40e8cd850b661be20d0d34f1ae207f400280eb26ba32a4031802300ea36247e381131aea35f484c83eb0dfe35cc9cb9340833f4d3c6b881fd26ba32a4031800501d61dac34f80d5019e03340118c3f09d203fc6be81151afe0dac0af8d77007a0aa49c291a50313361423f91e482bf092478a40ffa6ba0dbc65440d786ba4d3c6b88d8103fa001407580d526ba32a4031908f08b60a9c1518d771b1a35f40898d89004b00543b5911d22621a7c89c80030022481403c828b1b0611d42d9905f1b09005600281131b124d3c6b880eb26ba32a4045800b1af6053c258907d1b061a94902400785b20cc2002c0071b0200940028d89002a035c6b881ff2715001e012800702be3612012c0251af6024c0028d89000e3614038801500ea03fc0748319269503fe00a80071b0a00146c484e5269500960028d8901fe001c6c28015004a35e417c935d19520a8c15b806301163dac88e85b3226a05746c18429233a4d2a0aec03f08f64dd2002c0ff000e36140388015004a35e417c935d19520a8c15b806300ea135c002823f1b2603a418c8d7b0116057488e8f6b226a16cc38690611b05057600280071b0a01c426b8075047e364c074831f031100160038d8526ba32a400a80251af20a8c15b80050b6641846c1803f02ba1dbc89a807682bb001c6c284d7000a16cc235841b02ba361c07f8484825707c46ba400582ba361c0038d8509ae01d4038800503123e246bd80251af2091407f801505f24d7465482a300463cf437e911f0eda45b41c384870a6e0664095400582ba361c0468005002a00946bc82f9056e05746c3808d26ba32a403180ff0d821dc40038d8509ae16cc235841b0909001607f8015004a35e417c935d19520a8c15b8063000906266c0815f83fa08049ab415d800e361422885b3004a001c6c2801502ba360407f8d7905f20adc9d48d710a661a020aec0071b0a135c07f8071002a00946bc82b700ea3e246bd84510b6647cc29585271ae207fc6c540ff897e03fc6c584c5227903fe00381c881af4bd4003c00701ae35c429481750dba362a06bc00703e2035a070c4d509d5001e07f806d01c213242678d87000e362a070c0e11b1200540128d7905f24d7465482a3056e068413a85b9047e363a003c0e11b1213649ae8ca900ea4434003847106e9001e0708d89002a00946bc82f926ba32a415182b71966363c11f83190b7235ec79e870521e21d9434f8461000e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c1c22f8ad309ee089436685888d9f117c5698687162a2c1c57b86cd0d72088c4b88a490cc21efc39986cf0c82142457f855f0d3223ec5608193077a0e3a367cb15160e2bdc343845f0cc21efc3be8ad30d9a1ae411189710a3604cc72b8aec8d9b1a1c2828b148d7f1a1c58a886f10e647843c986bf0a0a1ae658386b90b111afe583845f15a6088c4b886bf15da1a1c5838af708be2b4c36087bf0f8a1f1c3e4877d0d2e1e7c3a785831492395c4fb8133064e377c31b87cd07d91b06343866116291afe35c8b068d7b088c39d46a78b1e1d4a22fcb151e322c54576845f12e21a9c57f8a49160e0ecc0568ec915ed1a9e3418b1508be25c457685610d32143c2ba8555158219f449a819307722abc35387bf0e664ae235dc23708310dbe341836e8cb3196485b445f95da117c3df86bb0aca24d455786a716291aee22f879b160e160c35cc4f115bd117e57b8683037221c443a87330f0e2c343298a49076242042ae8aff0a12117c2b2857f0afa14fc8f8819715820f448c590bf0829117e34189351a5e19f45578ac10772117a353c6570d4d1ace12591528d4f353c56f468f8eca1be212dc28f04b51a362848ddf0a7e04cc7c546879e322c52312c3e30cf5182e09f851e8be3193c1a38349035e44022ecc13f0385174e2ae848f088612ea2bbc5790c3635ba2b9c573092e03a42b8c5772049156e30a870a8a9316642ce82d689db04a41a844eb80b61132258d323016d127e166825a86b30cf41ac447d8a5224d2230c3271fb5117e0cb92b886df0dbc33e445b87a20dbc69744358aea34ba219cf5b0c0a085e1dc821688370d043da440b8aea143c462440580f6192c954439589861aca1bbc5c7254d0dd630f867886df1a0c209841122ee19ea16cc7330f0e3ea41c742bd805e00cc588886b08990aee802865e856f48e433e405383ce014c0f242ad80b201540f4428b80c60a8c17c90fa824b04946e24283824206c213ac60905e213848c2425580660b3c16a831906c5094616383ad05e108fe19e912a8313062432b8b43191a2e8c32a8c0f047e28ac19385eb0d0215fc33d86670cca18ec33087bf0f921c7c3a7825115f60d5c1f98c0d026608643f780d703ca26ec09f8bf484a3062411f85210d0108fe51581890cae2d0c6468ba307ba2ddc1dc8655181e18ec19383ed18221d1c9788733042f0acc1c641d3876a07920e8cff51f860e2477c41c985da0bcc33683ad19a212e20c4c189182106861cb8380833f1da41d041898caa185460741718afe3f220b1c09509be40720afc6250c6618bc7f6412b8756104a06ec20f2189035e1a390bc819f404430240c98b3e3d9a05fc06f02bd02f609f92190a3d0266163860880f7124c3044075898a08043b54029863e4082012c3b30829008e332909c802b0834857400d81fa1c3a005c10505ba404a003c48d0e1500162549106800700341ae80071af24d3c6b88003000a002c3d78d77057a4ee2005c00d06ba001c6bc935d195202f400180c9000a03ac6be811505fa0bdc0058d8f1af6361411f81e3270617742d98d870d9a480477a400d800e35e49a78d7126ba32a405e8003000a03ac0118075001a35f408a82fd05ee0bec0058d8f1af636046c2823f04a211dc966801127961a7a006c0071af2000c9a78d71000a00546c0800d1af60af46bb8249042d003600a8d81000e35e4006934f1ae24d7465480bd000a03ac011807504a200446b991cd006e00f46bb82d904cd005600281131b12001c6bc800d269e35c49ae8ca90006032406280eb061243f46c780770d3e1eb493f4011873a41cc19b90c50abe3692003cd7f00060be46be83051b020fec1c2934f1ae24d74654800501d6001c6bb91990d3e1b2400180c50d79001e00183051b020be46be83fb05fe001c6bd400d80064d74654800d1af20be418282ff053e35f46c08d7b1aee35fc1fd8006801b000c0648005019a4d746548075001a360417d93bb1afa36241b78010801b000c06480248017000c17d8d8105ee35ec17e8d8f05f235e49b3903880070014005807b1b0a003400180cf1f8d003606b8d7d26ba32a415180151af1000e005935d01ae001408a80291b0e35d403d8d85269e35c4654800d1af2000c34f86c921e211442d9939d02a100a69a78d7126ba13342658028800735d40068d79269e35c49ae8ca901ae001408a8d7d001601ec6c280eb00ee02640018d8320c216cc77992c6801b003400280d326d64d7465480d71afa003400280eb01a601d495e869f0d4e44ec38d80dd1af646cc05f8d8081bb035c6be800d001601ec6c281e320721724219401581ae35f4005935d195200549a940d78016001408980d71b110036005835d001a35e406b934f1ae200149ae8ca91b123f1c0898d750f6235f2006c35d018e4d3c6b8800501d64d74654800d1aee035c6c481131afa47d495e40d780f63614067c4c52781003600280d300f636148c48d8d04920a540068d7d0ba20aea03dd34f1ae200149ae84c309a2133c6c48fc70053363c0148d8a802b092400280d326ba32a414a800d1afa0abc6c691890b8e058c6c2400d800a034c03a8113237e36246c784c30ba23612005c00d002a35e40058025a6ce4d3c6b8800501d6034c9ae8ca9053243346bb82a9055a35f46c68113021e17246c48d750d663612005d34f1ae2) (ReplayFast.packedGroup 6 0x206a286c8552491098685583b91d720982155c6550bce196a130c2231fa9090e111924882e30b1406541658bd634ca09ac3b5026a04fc2fd813d067a05944cf85e90cc234cc3df825d0e6605c44de85fb076a26fc10bc5f7185505c61da8217137d05961da8135027e1fc40a08139055604cc09e833d026e14240a286611a661efc12e87330efa32b413f843d0a1a10fc0b8816520160ed43e982178cce185433d821725e105c633087c90e9e1f1c3cf825d0f7e0ed433386550f6a162c12185af0ffa1a1437a8f5f238609820b2c5fb076a0eb4336897b1002272c4d583150b5e192c2ca8597222638d40b880ab0366059401a450d876a1f6418a89a4828b17a41da85eb128104d61da8135133a17a415586610f921d3c3e3879f0f7e1ccc09e833d1a66011c1da8135133a14341dc9247071a0fb408d824105ee051492786c28a1b199c7af43c18cc21f1c3cf86671d2e49b42c24135855617ec3338223026a2eec2f486611d2e1f1c1dc879f24e904d609e82ab044604d409d8667032e21441dc83bd077e0f042f488d511a219f42b288550a1a0fcc4c081c48783088c19e86611a661efc3e4825d0dc61ccc3a781c507260fcc04b891a855704f42fd83b505560f045fa819713650f061da8bbd0bf604f419e813f13760f0433087bf0efa09fc699843d04ba270c18a89c6878317bc4a342ab876a2ef42fd813d0cce0aac1dc8791027e26ec284867d0aca14fc3c487210f82451433090bb04ba17741e088148f2304f42fd83b5177a0aac1dc833d0cce2fd433e8565144617bc33087bf0e661e1c5fd83930a820acc241856f81962ffa155d12f248e214439a87370e661f04373878b0e8e198432f83ed055618e40c480fb0a7e150c0fa84cb0ade1e443a186ad0de613d41148e371445143619e86e50dc21c843c2912d228a14fc1c9850d048245724c0c3210aca0ed44ce85fb1776065c19e80970c66161c3cd871f0e6645148dc839290ab088c3a3874d0dc61e1c3cf81c50a82161c0798a1290a349641f748158bd2268a3f4c7c70f3e18cc2c447cd9e9a0c521e0d2931389088627885e91a0504f61d883ad076a04f42fd866704422aec4b08ab9156e088c28483c1087a146420dc7830efa1d3c3cd8f7b1d810f061d68221157a0eb411083b5026e1c641d6885510a20ed43358881156a164c1e04221875a0ed409b87190bf619ac110813f130e1fa43f68509127e17ac3e686610f7e1df44c689830a32164c21e83c19fde16bc67c8263115622521b4c43d062908861d683b5076204f41d683b5130a2dbc1118a050bd62054924413786d20ec41d683b5026e04f433383c1027e088455d43c18bf60eb41da898712c2368c2848e41087a1ffc12e87cd0b1616ba1b4c3ad076a04dc4c283b1075a0ed409b813d0cce08845b742478aca18cc2c3422184460d7481f8cfb0f8e0ee43cf92e11d82159415b413d93022acc09f8b56826f0ec45868b150bf60d0432b865f0f7e1ef43e387330efa1ca43cf8369168604dc09f813d159a2b2c42b8ac5032e142413f872f09e24ae41c9841b0842159c2b485890782091c11090e896870ed41d8899312c626544cc827f1c82164c69e4b158bf60ec41da8b0d0cce195c32f87c70f3e1efc3998b99172e26440cb92b917160ee47af4b0d8682195c1dd903f19f636e43df87bd11821ccc39486cb20760d9488f82ff048a0ae2583c3bb068240fc67d8db90f7e1f240fa811911821ccc3a7910920764ae41f686ef01160bdc0dd8ea301f60ffc2b38228955f2b0c557898e95ff0c9c4a74af7832e2fe409f8b0092370acc48d41658c9a0592576c197114f04fc4534adf832e3d948a44ad3832e142494b92b895832e8456a8ba9267e25c2557c13f16e91c665508975027e2c62194c0fb06521c641154a49a11a4cca515c0ed2455284e26091228387070c37286e10e421e146704a038b82417a4fbc20725c1275e6ef81970ef61e0489687c71dc20e3a4b8d2191bbd24ce30a821e92370c84176487187764ae22fdc3b5075a17ec4384917a56212f2456cea51c9a376c62d8f2690e72c0c4b78223159d17ee287866d0cd6199c2ba931511f619f440e83e30aa6138434985fb10e614d2438c3ad076219b4333857510e223ea453d09b0bb1220610f898d027e2dca43acb7124a2262a439c5cb0c4521c633e820d056d0c1618283011efd21be7378980903b143c2ba88fb0cfa19441068d168feb1fd4499481b932a04fc5cd47f58a521a4c74347e193462b747378bd68fa7273410f8c251cde30123e6cabd16e2262c7378b828f67192432785e48f6315f47e6435f8bd20d7a0cec1ef03391ebe2398d5c8f5b123c9904795875a1fd23c9c2a91a611dc604592dc8ed303bc95a476381ee4b323afc3b31a091d0615190ce8407130c101471b8b32491238bc0ed25751c3e01c92d085a706ec169470d87064a820dbc20b036d1c1608392fc8e070f7c8c54701875e42b237fc3b122bd1b761eb8f6e8d9f157c7fb46cd86923af2212c4250fad1b06301860909ca325a35fc26904da092c96a46b982063552343c059216515b618c85ff1bdd13de2b6878f0dd5117e92d900085330c6c14c421f89ee1a1c10f86b904321b3c35f421f960e117c569821f0d731b3435c46878d0e2c1c22f8ad309de1b3495586c10f8a27dc34b8fd089ef)) (q (ReplayFast.packedGroup 6 0x9ce34183d1004905c61639278828b02b471a413b8326214209ac3b5026a04ec4dc85fb076a04d409d89c10a1205c43c081450386098621e8518828b04ec09a83b5135e273c4e9859319f205144e8880710160eb44c782610cd6098c44a894f092200d41398fef12fd05c63928171075a0ed409a813b131e0cf40a289cf13a60d5412e82168387273c18a89d283330ee44438636827704d42fd826102e20eb409d8b7f1802304c0cb8667027e46c438e87250f0a44b43738198827704d42fd826102e20eb4111813b056a070c9268a2c856b05c4130813b027e088c333841b1bbd070e8d88b7a8277098411181350bf605c41d6866717f2241c5ba8a29032e21441dc83bf077a19f42b281c302761432139c3bb228e1cb43a4914a84c304d42fd83b507622b0483742479596258c0cb8ab2836b21c476c914682e317ec1da8135075a0ec40b8897315aa2c2411181b50f36161c2788ae0836b2b0c4b98b01032e1e1c7e98af882e30ec42b28667026a17ec5808b090cfa0ee41da897315aa088c7b083ad15860ed44b981970e661e1c1c783910c820acc2a18483043e032c58741458cce05140b88565126619e20b8c135075a051456181710bf62c040cb83b115aa2c2411181b505b23d8210ec20f036506d633383b9126619ea0c4c7350efe377a0a2c3b1026a051483781710bf62ea40cb866703120ee492387371766185433c870b0aca120c71f41898cf618545d94145831204d42fd8171075a05145bf8b7b16ea088c0da874707e60c9c50441b58efa377a0a2c66722921c743928785225a1b9c0cc8197028a304a0ccd24719d60ee46098f0f1dc9062609a83b50bf605c41d68667027e30041118aaf15ee21441dc867b0c2a302a0b8c5fb076a05c409a89c082e304d41da89c907620eb41da81350cd619b42fd899b031225cc3f8898f1016269c2788161137225c409989cf0b22253c57f8fef033208644e989af19f206d410e81710b5e12ec13188aa82e3110c82c8171006908762c88cf906ba19b433588ad097a12e416d82e5088641ac69c828f23dd06d617182e90b5e36ac3044199864e13c439d4189876a04d44e483b5026a25cc1d883ad076a04d44cd897f0312263c4bf83bb15fe43cc12e9293139d06261da81350bba0ec41d6899b131e0eec57f8e2307da0acc3a589d325e21a5c4d3860d09e218da0a1c657252104f621487b108d504d609e81350332452439387c91de2050a0a2d1490e3e1d1c392879f0cce09820a1c13d026a06640a291490e4a1b9c0c485fb076a06d48528142836b04d409e83b51a8226720a1c6671a82452438f87470e4a1e7c4d882232156050c686414587622e342fd83b1076a04f40cc81350cce35048a4871d225a1e1419e8b971322065c0a24189827a066419e81350bf606d410e8197031223c210ec3b5134106d60da85fb178906d609e81350332452438e912d067a0e3c1dc8df50f0a2f3c33382b30cfa15942a0848301962f420ccc13d075a066409a8d4116dd066609e8135033206d20e3c32719b906661da83ad1a8206644c241b5875a04f409a83b11a822d5a0ccc22303320fcc6dd87470c7648d20ccc63104461fa4330413d826a17ec1d683b10cce04f40cc8abb15662ae455b82231bbe1e7476087830aca1d3c6fe41998bf604d40cc8afb15e606d43bd8dde836b19b42fd8135027a066410e8afb15e6065c3c28de5090606d43df86e3038e025c25d8ae6843b2bec5798509087a14743c087c7036b2b6c3304199827a17ec1d881991596088c09a8af10f3a162431783c0833304f41d881350cce065c0cc8223036a210c56441b58446159433e83b913ae2b220ccd0b90dca1ba4373877f0f461d346ef8ac907de0fcc0a1c3b9048e19f209ec3b5127a04f43df904112c904f61da81350bf625ac3be8ddf12d104de084910e826b04d42fd83b5076204f409b8af3159225a41118f1d078104f65658afb12d62b644f782230bde0f0209bc135076a0ec409e866d0cce14240da89630fca25944b687e3127a41042f787bf0f8e1f2409b83c10efa1e1c3cf811b0332089413f843d009210fc0a189670d861a1410e853d1eda160a10ec5650ace19f433c876b0772183419182b504e60c2a0dac13d032e04de09a8137027a199c78e86610f7e1ccc3c38de51fa6120c2b2867d0cf20ee41c882b3043e186c304864b1f8224c209bc135026e0ed44af83b115462aac11183c10bd627920a2d24707260ee41e48fc4826b0ec409a8137028a2c8c09e85fb172e0ed44c88197117a22e437a83ad0cd606d42838639173e164c10e87910ca210ac80a8cf92546418c498421d8196225461582b30bba19746fa41b5876204d41da8145026e2c8c0b0813d0bf62e5c4c8819717321bd41d6866b0cce1f4c7f78791036a20043cd87bf043a1cdc3c5853f0aca19e45cf86151aa62e721e4c4830566032c5cf421d832e22dc45d833d248e0e4c1dc83011d72160c2c280fd043a07041e4873d0e7e44248f087b7098236445c784a91cfd200639987871e52491a3e9c593173d1e462d785ab04ba17747f347138b1634ea0a2c3b10bf60ed409a813f1326142437a813d067a051412e87130bba19843df877d04fe10f418a89988e2716c494985ad087a265c2c586550e25051609f813d228a1c9c3e481450cc11bd609a83b50762) (q (ReplayFast.packedGroup 6 0x7661ea81d88c77431c0f5406b86da4aba013c39d036500660878cf0802f239403580170032481c441401991a6005c0358027003240fc3df871f0c76216473787f1106208d439e890b030e395c22488ed0b5e09748a28d2f11391cf603588591cde1fc411a83b3207e1efc3c3877d002e159491f88d70d1a1584466463ba07e1efc3be88d3002e18ec6ef87a68c77005c03581331a5608d492145d7853a30ba038c3af10c901be261845c80db14dc24d406b80d61cf4471406b80e2239400b88130bae17dc00b88db04ba22cc037806d00d61e4c2d692930c9a23841c085e70caa3b0a2ebc07110b2239400b88130bae18ec47082ab0f7e1c7c8a29217113918ee00b92148baf1774459807110b2239400b8813064e34cc037806d067218ec85441438676050a1bfc3b5015a0bca05cc0b900f101c61c280711a5604cc47288591a82234a038c8e51166086400b80710f46220a038c06f00da0dfc91783b9002e01c403783ef1d2e1d242ee87c10bae197c32a88e08f47216481f87c90e9e39041f9825d06421e8a3d3d23f11ad1e8e037806b1ec51cf6038806f0b321cee30a85da8df3193c39f82cd074d1bd602d8f508daf0b1c48783a50c92193433786731c851a6e328839f2585116e1d583d11e26116a347d16906dd170e2e18d6d205640b22e7c6030c120c6496145cd862e1eca2e1c83f0f5e358a29fc341067a2aaa286d13f06f111ce2cb82490b5911861dd90b70d360aaa1b9ce4b02c6180a144c2891c210dae1b581bf037a38c21b5c003037636fa15dc09119ed0a266d781c10376367a0b2c4c709a61334818414f826a0bca07fcd6f07cd0316035804f0492478c83480ff019a034c87a80c50a7e173c39e842922050316027824923c603fc83480d321ea031404185c70e7a10f409b825d029e0a240be836b06e6103c5c4833902ca0aec570846113d50aee5dc833906aa1c9439387810f920aea0b2cad717860594508428980d6013c12491e301fe41a406680d321ea03142e6826d0b8e1cf42219102829f063c124920d009e41a408680d321ea03142e380ff02c204dc0a7828906ba3cbc7568c5b1bcd0a2609b82891e6211cc795428986ba483414484731d62316c6f442899d52316c6f1414f809e41a406990f5018a171c1448185029e396a144c04f20d204340c28e58829f11cc72a40c5830a0a2490680c5031e378a062c50d0512053c062804f20d2034c87a806b019a092407f86f50b860d74075813723c6021c3478e2d1e920464263913103fa1f4c79a468f8a1a0a240a78065009e092407f906901a643d437a8f1b018a0d7407581f118b639b473084c70dad1436144814f009e41a412480ff06ba043409b920d1bee3d140c28c5b1cd10a260c7804f20d2034c87a86f5241a043478d82891bce013c83480d321ea01ac066824901fe1bd48f1813701d604341ae85c3018a3c6c0a78289030a021c2868e311ea6046426891310fa61e8a286c087026e092402780ff06ba41a408680eb241a143426887e48a1b07c489881191cb10a260a780c5009e41a406990f5049203fc2d980eb010604dc90682890a1a1a3c37c876120fa06141ae80030f6e18b46e0468f8a1a48340c78de08a1b092402780ff026e41a407580d321ea16cc062814f09861bd42e1835d23c6021c2868185031e1a3c7158119226207f40ff8f3325923cfa347c4c303e244c408c8e52851306141ae8289000636d46ea868f0f6d0a2626180870a1a3c8472381f1266d053e027906901a643d412486f50b6604340418137241a053c144873b1d063654752818504da38242d481c11d3e011469a86f88e77013c83480d321ea092437a814f051216cc086920d04da16a439d8ecf1b3a143475f473b809e41a40c78289021a18b4756414f8512063c75440c5809e092407f835d010604dc90680c50e7605e40a7473b8e760bf46fc8f4918b60614736473b9e46375c0c2873a829f3b1c17e8ea0818b0314027906901a643d412480ff0dea16cc1ae810d026e48343d387e30fca1fa40c2826d1c6616a408c8f410d1e053a3f4d20d026e013c834810d049203fc1ae87e501a643d42d9818506ba09b42d487e918b61edc6f9868f8d1e1b4a3f4c0031cca143628686f88fcb3d4c701818518b639da3f1c7a700d6013c83480d321ea033412480ff0dea170c1ae8083026e48348f187d305fa0c246488f1f18b6061472247a78f4e0c2417e8179009e41a406990f500d6033412480ff0dea170c04191e31d3a1f4e1b987908f4f05e40c78eb28513013c124816101fd003e7aa800f05111e8e0f881fd1e7110de2a584df086d1e760cf90c488c317ac230477b883a1dea3c8cf6722051dee03484d122351d2e328873f8a2e145401a473d809e09b42c892b28e77316c72446f58492207c13646e588b2039c0aa46c391124ccc2d746858966355232ec09909c2390a317c05504d90c0618082b88bf70b4c86c80768bdf1684162860487530eb416382ee833f067c1d4458789c2497a0d6c1ad0a2e04c229fd39b0b9200cc3d380d30529143669a81de8837024c65543c98112473a1e0c20d0736345a1dfc47514290c2e0fa81ff1d1503fe07f906885d3051c0f042e58cf645dc33e42d985b20782171c1e103d6157c8384077807603d403b42db86623f6216cd1c9036d0ad604582f72239) (ReplayFast.packedGroup 6 0xed40568d97175a14243438ba680bf143c2ae81ad0d463b1424780350156111448b805e871f377c13f8133071d265e9068d248d0f158442380ad0ca604d44cb8ed50a1e174c34c857511f62f547e580d30bca283434382b897ab02b409a8ed50d3206a42818d0719ea098c5e24bd3a2a6173433d4bd18776452a5c4d20d078e0bca4f0c3bb10e206ec72f47ff887a37c2389c3b5015a372234ac5091b461c4c3ff429d957227845c486571d021a5414e8f3a979f0dfc00c82b8978f0bc46f682f295a309ec5684bc5997e20547f243679d460d9a46dc57f11b52efe3d88fc091af0f4446b44618caa118215ec02b05792ede2628bb6872b03d41ca4027841a009a3e9c3ad0fa51eb62ae87ac955f165455745cd8732173213ac2750c092ef603190fa8be30d2c2f8428b81ee0a2a008c20d00210a162728284823b0474998470381c61c0a2b9c50f0ae50af600f82bc81f703ec9ca400d83ea00325dbc1f51eed2e8e23f9306971b03dc96c4887a3fa221a427cf13109d2e261dd8a6696f73ff4801846d20192dde21791ac96bb3d6c2be883e96870f44471438f887a0e3a4a5c5df0bd6252a597c54d0ca12cb626c84db01fd2c562898534961b195c32a8b4c95ff45147408b1e95ef36dc6d08db11da52bc602c803495bb02fc59d4adb876a2b6a4d5c9ab05d52b6e1bf82f3014e438256bc0bf0bbe2cba35bc10305dd0dce107837288f31adc6668d5908f23582560cd491a9a11dc8004ab98bd217ac50b4ab78302061c20940d781ae0e02557c4430b5529e693c80cb142b186c24d49bba27e26ea509c05500b207aa506c81b03d5282601a886b1ecd27962f589e493af238c4eb867a8a5f41d4297838093af0c741c049a38bd6275a05fc817141217a42f587510ca616447f78a0f0ca6364c2ee84450886268c40980bf0e36285a504c7510b2217742d546a38aea1a8a4fac73f0aa527962ef89f493af177c50645a78b4e1e424e2c0d31aa926ee14a830f05d5205e2f4881687eb0fd493b49b18ca6164c7f740cfa27e033a4d5ce6b05dd2676326899c934319344d049a39b261774400c5b1088620024d0cf730b5926761be837b08e640a24cbc50f0ae1096612c860693273fec349932693070ecc8e441a1868e0f2c13b8e751c5e35140d0498185d618bc1774947926a139c64641d987060762095c3cb025501c61ee80709113139c44448e587aa2392499c8130f21249e1d69210923714442cd48cb8a12232c8a4490b8932180a483c0ad0ac2079a1c7c561071d240630b861901d123c687f82d4816f02dc83d48ed87a20eac49a8c8d25de38ba472c38306dd238e7c3867a8feb15d43fa48e18cce19ea46fc6150d0123760d1884291b715f407448d9822a20fa46bc3d5104620fa1bac57d06e918ee31d81e891ab097445c48b79c82195c12e88b71b75234e7408e2511a30974466c133117122ee249855a9173395c742837e916f0c841bf42b9876a0ae200ac2b7002a19f2459d1ed05d50dce2a681b1069e32da00bc01706e51be600b86f88837005c20d42bb802e0aea347c0170d1d1d2e00b874a8e7f005c39f445b802e116a3c8c0170f211a1e00b868685cb005c17246c1802e1b022f8c0170be115ce00b857286df005c1b74163802e058a15ec0170579049600b812488af005c22b459b802e166a456c017221922ae00b8f14913b005c94d40c1802e030244ac017234d00a600b80289113005c7754887802e4c7a441c0171a7121ae00b890090cb005c6934859802e4bca42ac0171c35213e00b8f369087005c8f8483f802e45a2418c0172215207e00b91768e03005c380481b802e36ca40ac01720d50f3600b83cc9027005c80a480b802e3c32403c0171e2d200600b886a8fe3005c49347e9802e471a3f0c017203d1f6600b8f888eb3005c6644753802e372a353c0171ad118fe00b8e4a8b7b005c8ee40e9802e03a201ac0170069046e5df87e102362edc34c83af17ae2f3c5e385090b79183e0bf8e428b7b29e40568bd51b2e0b1c81f8ecb1659163e1f682b3064221b22c6c5751269046e5db811b08162f52296c52d258510ce16b9153062e19ea1c7c3b5015a3ec40f484831db50d162cc915486871854219411b8ea2005c08d8bb716ba237c5eb8a7907622b7419e8343165a0f541c1836e86872b7432b9291026637443ec411b977e046c5ea42b9815a0bc208dcbb7178e2d745eb8b8d02362f4c53c87510ab6120c28482b90aca14f469687888573185434083b915ba0cf43f4866082372f1c5ae8bd70a12237446c85df0caa0ae48ac865b02661efc53c877d0f0e046c13f860f009246ac29e85430aca064c0cb86791346199433380ad03d10ae65eb8b5d178e237446c860d0237195428491590cb61efc3e287330efa1e5c13f8049068618fc2c7858d08821a9c3ac811b23060e3c1c983bd05710d0e3da85bd068a0d0c20e87528fd31efc3e487330e9e0e3c1c683ed032e0acc190886d13451f9687682ee8d77005c1b783d90d1e47c435d47e3a5ca418c2ad46d7875a1b5a3e9c2c71d56026205ac0b5109e015418a41ad869e056c0d647b38f660e7495447b3892619dc30341d7918a32c4325855d092601ec0eb85568f5f005c39f929d006905fe00b817e8f4f185493147a38aba19ba3c9c6150cf11cf62ae8493118a155c8298517035d)))) (q (q (ReplayFast.packedGroup 6 0x1ed61a383cb1cea0de432885c70aa2180a095c217062a1be45888593053a199409585630f6a22ce84492ea8f6b164c3328c2b02560c5458891f9208e182493c91970a8e0a6c49846f987060a7235cc3b105e61ae420c412b879604ac35191f88c33164c2fb8b1119e2185c30c916f059e1822305c8ed1ce90a7614e8b331166182c4ee855f0b260c5498d8653075e06ac5a586f510161be214ec29d143a22cc3da8a7d0c1520f632990808f6b0a744ed458b86820e4a14ec94317be33dc32b865b0f7e20f419d8d030b5e162c3da829d128614245f24d0392862f7c4a1843d053a33dc32b865b0f7e1df413f8be499c70dd465b4943853a22ce4a18c2a853b22cc30586530abe338c840829c99c7182c4598a7d995e2772459ca8318560c5446a88b314fa0e141988d1b211a2c44028838b210e22fa53ec60b062a10f467b8a7d14ff0ecc3298683244122ce3058315087a33dc4598a7d8cae196c3df877d14fe29f2459c3af0abe2d2c0d591ad1eb120f610f865719ee2b8c32d87bf0efa0c5421e85930c16194c28c8507147a32bc41e473b827e23dc671865a8c17182c599860b17be33dc32b865b0f7e1c7c39d860b24a226b239dc21f0c1730ac2fb860b0e76194c63b86530ac6420239dcc2b11aa17dc305873b0ac6194c3418e17116508c6118823919b127be66c88f28c17017c30589ef070a0c5461581351712110c2c98cf92636194c39f827519ba0b0401a8fdf0bee156c25482f3066a043c80b4ccd875a0b1c13a473f892601ec16280350e7e429c6af4caba62628aa194c2fb07d60ca241ecb11211a20f24f7c05f062a182c4f78bd7a632015c12849ef93de017c4eec3150b26194c588908d06a23d2a4a2c2ff23a5250e2fb85931955182e02f8bd718562354305873b8ca6336c2878575199a237c1cc8cc28c17017c18a89ef088a110c5eb8c2b066223541c2843d0b264c6c67b865319b61cec3058d1b0716034c2e085231289182e33087bf0efa250c30589dc93df2f5c02f8c2b11aa27162c989c50e75251640592c28c1709fc30589ee9287251413f894297af085c02f48b3862a164c588908d19e218745eb82cf117d0a3689f828d116527162e2906311e51bfe37f89c505ad33de2ee8c2b157110960ff842499e349e447982cf01ce45ba675c4790235338622c85511fc933761628274999f333c4f1416ba07a0c340b54cdb8c2a49e266cd31b19752cbe2cc8b2f11bd33462ad85f68a4314840c6802303c20e7433e467f88a2467430344d989b6136433f4ccf864e29ca666c5990c2a1c6c83c85da999312340744cc7888637c236fd2ed11be185436f4cc3a5da4afc46f4cbb8c3a186c0744cb791b62152655c6151956156c83185da99671a0c1eb862099630fec471453b8cae0d0429d4cab8c2a32a695792f0992f0e4c6f28c958566120c0654c558caa315263bc6150ab631dc8404c918926157495485570c9619c493d4c8b852e23542394c1d983a273c1118bae98ef15146b748d98d06236420a4c5b8bba3e0c55c46dd8dba3fc262ac3271b7505162b0814497272e4c38d43e5a06e12ea0b3c0e911b60f940b34c47888a16ba00fc01f015d30fe270867898231824301861d1fe1285650a8608981f4a8c33c4bd78042007c30e861b059e126c3044bd58c0a181c2cf849a975706cc106820f0cf9125624a85cf8c36180a06fc03d01bd049602d859326362c4484681250b9d242e34a809302fe242c01a4ba789e246aa5c9ccb525d92d362ef8b4c8df306ac37c865094ff09fc53f4b739c7a12ea5a5c1ab0abe145424c855884ab167c12a8a70816302c417546998c121a643014b3fa06a2ee22e7c315102a173a12cc46b233a114407382589653186c7d14ac183fe3bda538c4910c11295e26f8d6e937f15f429a498d8922032a4bec81912f9115e22b85da85130a2466045c18b824d0a4bec5991237348448d8034922f11448ce88f285c7008c1718414920b13946b7428985120a7c57b48d5a55e0ddc93c4807900e3492225c05d089522fe18a88150195201e7c984751f2d1a8e087914e8d330c6416746958c0a181c04a817e800700ec01c80028b8703d4115447988f2170a343cac10d29117e22f8687250a353234acd51201a11d48014687a4aa11b46a3448f8abe39ca1b3c1a90069017e02f829d12fa087c7378b3e853b017c52b805f16662d2c59f8b291572087c33087131a821f2432081330e9e235469941ad92b604fc545405f835a017c10f86571572196c3df871f0f7a1ca414e8a70835b017c10f827712b639bc54540ab8126023c45f405f8cae2ae4247865b0f921d3c3df86e3043e44a412e833b25221a1c34c805f027e2ffc8558cdd07720eec1908b73075a0bcc04b80ab038a064c8ef88070c9a122202fc6571572123c32d87bd0e521efc399821f2252097419d81ad25221a644db805f131a0eec4388dff0d2a0d9a02fc1ad0d0e087c34c89b706762ae432b9291120a04cc894825d0d2a017c4df4699843e0cec0d6865715724a444e6813f18091a1e0d686571572196c3df871f043e26b49288bde891f06b44cc821f1cde2e7a0d6c657157206b432d87bf0f921c7c3a7848f11a6087a247c1ad0cae2ae432d87bf0f921d3c39983b517da2f7c10f912904ba399c34a8be50d322da20d6cab9173e2eac32b865b1726) (ReplayFast.packedGroup 6 0x434401a8265100128362cb82630b5d1ade35b89aa93eb194c2c98cf90e7d27761a58d1493af017401a49ad8b2649ea360c4dd0d81033e12480ce9353110c2228812933b0cc43a885f91ed1260e604813f13a125ee546813f12b9256e30a83449287029408a493b96e613ea498c1971601246e0cb9246920312447d848f1868e37ea476c34707ba37ea471c57901d12376162821a919f192482a47a983521ea2462c01b005a113489248bf85c212ea459c561015233f23dac2c505711c3624880348d1f15841d7868f1cfa1ed2353cd51195637a2347c1ab1921086e2af8fcb043508be353822f046e0ecc34190510e1a1a3a353cf0310461a9a42cc579230d101e2b083b3080e4b140a390708fb3123426d933c8d4f15841d986831e0619bc209841920a2414c18883d90d4e1f6401781470d32123442c46a78d06414484b870d0d4d225670790c49113058c61f454f8ac234741d98683210219240fd905120ae02b472b92c502421f642a784148fb341c493d8677118907ee34183b307a23eb477e8d2f111219ea0fbc1f7158239ea0fbc1f703f63aba3e9c0a3030e101a2a7c67d0cf6083c18985bd218a153c25c42d785ae0ea20a4c1491f3d1ed62498d5a8f67181430182cb19911ebe0198d088f5317bc48546f98df21c023cac26900851c3665d93108dff4bb4957871a8df30b3442746bb92b61cec54541d7892602643e9864b03ad1ae601881b0893f0d3424f46a38446492451243b7826a0eda30cc5650772237a309c8db1a5d17c605f8b4c8b3f195432b897a893f168424f459d84ae2f4a0c4c2a30311096e2ce825a892b167c24a45318b3e29c21dfc3b10d7509467858a0c8437008c3d741d78f66075a0c4c4c3077d036609f818880870f0c0ec83c304a2086c02185f1065a036430a861f0c250366008825104360f442f88043065a0f6406c85308be300441e183b304a221f410d804307b21d7c298ccbb17d9010e1e18251043614c434180430ebe0f6433c85f10a42184e1e883d9076620fc0478d068be3206496f884280871a0c00887510786094410d83d10a623f5c1fd83d707b206e42f9829901b23dc47cd8f3110862fb425f900f060e19e426f85bd09c6181c806928f05ba03f43098de90f52010c8b9453184360f0c12883b310fa1d7c41f85218afa35ba286c6831651123e0f5812120e1086e0088bed04a20f0c341829d065a086c7ad861501b24b8465d44798762384c47243c380220f0c574445f90860baa1e6c8430799116e4bc8e6f167510de3ca867c87a7063420a43cd84721052128c0111501086e10d82510ebe023c05382d7079a1974326817f034e243a1e1c9a91cde2f7216bc2c70fa6474449384e111b90afe2f589de853b08d4012429198ce31cc14f8c3a82570c7c20a40b1a64640da028c479031e2dea011c091012a155a00cc3b9216249c2008c0230b220b5c2d78051053a194c09580b10b2216bc588908d0c2a4bac2ad888d085636ac8d6813500220bcc8d7916e8023185498a81350a1e15d433282f311be155419a8019002102c609a8b11178e015c1e9844901620bac21480a1066a468414885da82fb0ed4247412b8046164416b85af053a01443298347075a05f45bb8b8900ae0bc417982bf00320cd40688ecd1e960d1c3f787110a4204aa1cbc45f119d0c661d78eca85af2a0c18a802305ae1644588861525d6156c2158dab235a4a94332866703d20cdc340857525810b5e5418315004630ac14e8b110b22194c30a92eb0ab610ac952866705ae186482385750d010b5e1a383dd165e3b32146c55f05ad049640a89f4804737c41e18397042e014414e86531622008c1da85f7024a2b6c6f682f080470ed41a383dd1d9610bc0be82cb235a029c47182f30032008a0cfc28d137505661a383dd0cf6275c47181590632067a216c3ad07ba143476543c399ee085c5ef821f0e7626b21cbc21715050b5e2ba893a81af180c21b8680816b06dc06b4051853a07641cb8051053a02d42c883c307620cb419585af1aaa0bc40498b1105ae323449a8895068e424a207cfdf0d850e5e028829d0ca602d42c8839707660f0c17582f30b5e029c1e9cb11089210b42148e6319d2454c2ed4397853a02d42c880510ca60f0c1d882eb05e616bc02b8b1108921bfc2168e6284b70d2412d42d5923600d432784670a6909be137839705aa413447882571d6e14c41c043c380a22a0a1bcc5f70b5904962fb8df100ae438205ac29d0df217dc0b0899d0b59014614e81d9053a30ac028831507622e2437c85932636194c52480b5065a355417881250ac60f0c095c161032104961968a490bee04940b0850f1fc606442e485c70786484c498412587a61f6448084970c0502d618a86830d71014637c8315211a2c442c98c2b053a194c02885f7016a422c35191bd0666049430c916f07960de42e388f2824b04143da898321123ed430440b598561be418a80b508b6186205ac29d185601442fb86f9062a423458885930ca6157c3da8125046a0ecc18a81eb081e015c82388be80a31be418a8b110b2630ac14e8653016a085c27d812b0be21ed445980508be342342c986530c320d1c73a8651209206c2028c593062a4c6c61586530f6a3d2c287870d1a2e17c42aa80510a4e23b41a28239120123b698d929f081e0454823890124f1)) (q (ReplayFast.packedGroup 6 0x3e8446040ff81a2034c066880b102603fa3d1cf9d0df700c43168f968bc300c47cb84c701d6042c08081091f0a371c78882fd010e1bec08944eb80623e5c23d8d250216115e3168f848503149c086c0311f2e03ac4038f9302160404084806909863e146e38f11010e044c35586ad021a3e7417e9179001a115a089c4f5030a38ea086c1011b8e021c0848f1102163e140188f97098601a40c281791c763a4c08c8c570d5e1aac88480fb0d8a1e8a018c0eb0226041c0868f851b8e349401c84eb02ee01e45158f570e8200c42f0880c806300c47ce81131f0a043469281071b8e13ac51582810e811e8e7cc86e58cee3e3a018c10d1a4a041c6e3803901d600c4372880d09d601e2372c6e50e63149c7cc46e582223c440fa81071b8e043469284d302263e1417e80311f22018c36d44eb8d421ab40868d25020e371c04ec03901d60272268c39d1efd00c60888f11006207d422bc1f11f32045e2948e928063045c7c984d102263e1417e860d021a349403181071b8e00e404380eb22f21ab45de810d1a4a041c6e381111e22044c7c280cd0e82346c2d4805d09d600c422b85f489d713ac36bc4f51c75045e0898f8505fa043469281071b8e00e404381111e2203ac0668c6d0852149c29585231f323a4c26981f5177a0ffc68d811720ea275a359cd251f2e201c23d905f1f2111ce2398f428bcb312433745d383d20acc6e6458f867a19844088d330b1e1f221bfd1490e3a44b419e83b505720dfc1598321072634340c98219120d04ee1dd813a89731a3c13b43cf876a0bcc17580a711b90d9e05382f2861b0dfc359886c858702a422284ba828b097467b412f87b24b82010c0211cae0ed44838121079e04bc15c886d04ca098c3728bc4825f008472b83b5120e04840978091015a194c0a28bd30886174c7d89037073e355c7ba41458042395c1da8907024204bc04883cf06fe0c347a3886b0b5e110c01a82c302890c361bf830d076a00844838e57024204bc1e78653035633842f24145a31a4312010c145004204bc32985931fbd04be097859319f24c6c5e987b5006904be2218900804300841da8561015a07a40a2931b0ca6164c36b812f214d05161e780ad0ac20ed4116814519ea32fc41c84b908861cc40f48bcf04c62f4c0d381a906ce3764073916110d91cc60a28cbf0886158425c81470dad051639887a30ac2211c05683b50ca64344400814703d206a40d3812d025e051493e8bc68f470f3c2b088470e622f3c0568561076a16a45e990c102891cc611980ad0ac2110c49d4021815a158401980310042110c5e28e9512751b5e1e78bd3179d0d9e44a85d306cd10168d8871d0f0a44b46f28c951be90e2654e840507122e1449b8bf1184e1c4461145fd8abe06ac36b440587122e1454e8c27195e308a1c4ca9d080a1e8c5d8838916a60eec589813b17e110163d18bb107122d4c1dd8b1313a2307c11183ef0e8e1c7c20243898712309a2c7c25d0e9e23321f1c665076a028497c8da4827704ec09991490e3a1c7c89687470b1e49c209dc561015a0ed472b81e9043204ea1c4c5fd07120f8c1dc8b130f462ec468282b30e6228ca2fec38907722744589898310a2246c60c4389871219ec3318a9d0bde24dc6118bf10b2633e41b1893287132a7449b861b0c3a0e244fa83b51a0a308c5f889210bfa0b143298cf90ac23f947d88443135200d469b90450ca127d658989d110a237d40cb8c1913072a741c3893718462fc43d689f490a32c4c39a8721080b260c8a443898c3a1e8c5d88b1305660e2468289d1183e088c4288bf10326065c2028c1887130acc30e83891812341654e83b50f4624dc6118bf10b26263415c886d0ca633e42b0881317a619448b0904498131e8c5d88b1313a2307c11188a718111e8e5f88d050f462e1454e89371846309c2c98cf91bf60b1c298880a9a0f1a0c21b4d058f460f445c247a39a0a274454e8c230ca60ec43418b13184e2fc42c987a3183230240cb8b7301b237d412e82b304eb09d418a4d05984632445f84d0381ea49ba4cfcbbb15b204fc4cf41318c9619340984cfd81164022678ca1d04ed32f60de8de8943b4b8c1d58e2f059a0d1c50e8383197933363298a9a9993284c1334cc1998e0042648c3b30ca61a0c8274ad387722b4a637c3af07ba3b347658071034e30fc24482cd058609da504c653141130fe22283151e8d122643584890e012f5e6b2914880f7164c65782c7062a333403d8bd697cb32bc21b47318e6249c2470cecb07ba2382560cac114dd2f7e084838a97a7099413180348007000c03c44ed849a13b25bdc0f500fd1d5e034808d09924472220c46d0d5e1d5c20e844096ef256454a822314dd12e6047809509710b5e34183d105ae10da5b9c33d032e2dcc06c848307260acc0654b73827e065c1ac8d0b1bc91c4632981d70b260b1c67c85311016243c68f87110ca11f4606980d107cd130626087d087370e6c7ba44cf8d921d6c2678d230d89128e251866e969b3ebc188916496970b041784643978e190c1754b3381ce46ba176d2af18de0bb2597d03709350dae660836b08ea36a2588c6651c312b6e7c984cf1f312b0619389de94fb088c2c44a718586096a524ca0d14910dae1b58edf06d636b470f4a49862a2f1a50ed13f20520e822d1c653088611142d189329003) (q (ReplayFast.packedGroup 6 0x1f2c1014001801a371c0808d2500c604147c280271f32027478881f500623e5c2c080cd098a000407f80eb01a2037c7bf809f05c2346c5bd83290d3e1a947c786f1073608ac77183250791037e03181f50b0213143b882b50de244d4115832716f5027e0068dc70202349403181051f0a009c7cc809d1e2207d40188f970b021314000864d0c9e03ac0698c6d04ae0b3c34d83991dc63e3c04483eb21c900360138f99013a3c440188f970b02131407f80eb09f21dd4356809f01be38ec04e8f11019a03440dc81bd0019037e0188f97004e3e6404e8f110b02131407f80eb008207047d3809a813b037c35780d101a603543a98dc70212027469240df81a2034c06a87531b8e04241088d24819b009c000864f0a6e033406f8ee30aaa19b42ae80fb1b8e06f40df8f111c760424087810300b2346c17989da8207000429b80cd01be3b8c07d8dc7037e38ec091926881f7000429b80df1dc603340dc81031e2206ec71d81232669037e06681b900623e5c0138f99098a0004068812d078206bc7c7839f04023dfc06f8dc7020204140818d251f0a3c443b8858107d61bc42e140df800203340dc83c11f1e04b406881af073e3dfc0138f99040200c47cb84c501d6037c7c2810b1a4a018c108939281bf000406681b9025a03440d7839f07823e3c18280271f3208040188f9701d603ec69281091e22160406f83eb045503ee0188f97004e3e6426280eb00c63ffa066c0cd1b8e03ec78881091a4a03fc66240fb804e3e640fa80311f2e1604075822901bf009c7cc81f500623e5c2c084c509ed03360188f97004e3e6426280eb02063c442c081f50ad61d0c3798228816f1eac6e3402780623e5c01384c300c3149c7c94027800200c47cb80d100c2149c2948f931d26009c6928cdf20fa02da013cf9301fe03ac08581091f0a3c440f8800f05fa009a05bd24b1ef23b8a030cf8f019a035406980611e221f847c282fb01fe03ac29385291f263a4c0fe800e80c33e3c07f80eb03e60184692810b1f0a0bec29385291f26003c749406180623e5c29380611f25009e33b8f9c801b0a0c7714001800200347c980b71b8e009c0188f9702163e14140806900623e5c26186e502123c440858f85010e03ec3558112804f02dc6e380311f2e00347c9800101fe035406980cd1a4a09ac78887e11f0a009c06f841f05ee3e4220fc0311f2e1eac35791190405037e7c28f5701be45c407842f78b52046a135cd25006201847cb40b780623e5c000800d1f26040469281031e22018629483951d250036293800180623e5c06a8c6d1f3200042c08f11021e3e140068f93004e011629180b6804f00c47cb86351f3500367cc80d101a603540188f970b023c443a98dc7021234940878f85098a03fc3d586af223244d42e080df0406118c7c885b30b5217d2000cf9900023e4c0138dc7001a3c44084826b1a490036043806900623e5c26280ff01d6003403080311f2e131407f826b1a4a042c7c282fb05ee3e3c7bf85e10eee1dd488c86ad008a4a247ca404581d603c47ab824b08ca0e74022809e84d700c47cb84c501fe03ac3e1821181fe44d438b40619f3a1bec7c2810f00d201840188f97098a03fc07586110f8603fc88c936e80c33c4404380311f2e131407f80eb001b0034920402780023e4c7cc80271f2a108c0808d2500623e5c7cc80ff042201847c84211807e1304108877680c33e5421181031e2207d40828f8500d200c47cb84c501fe03ac1358f7f00c20ad2135c0571f2a041408080311f2e034c20f80df05c237bc13585a92035037e6928d1b01be3d5a20fc42300623e5c26280ff24a5009e0188f97098a03fc075841f00623e5c26280ff01d613e40818f1100d200c47cb84c501fe1ddc3b99119004e313c0064027820a3e1406a8c6d05fa0bdc7ce8f7f0bfe009c81b849c804f04147c282f71efe0bf47ce81011a4a00c42b68f96800300c47cb8f99098a00040138f950862109c6e38101020a34947c282fd05ee17847ce8f7f0eee161c89a856d814a12a42b68f911a360572213cf9900623e5c26284270d6a1de42f044279f3200040138f95086203343d58d25021604247c28f1105fa0bdc7ce8f7f0b0e17fc84280f109ea15747ab8e3b25ae092c578441f8d521de427c4045837a3b8a013c0311f2e131407f85e10eee1dd489a876d0d5a009c7c281050216371c38b8d24804f03fc0188f9718da0bec17e82f71f1e3e747bf841f1b8e03c47ab824b004e3e4414d805d0b82349408485cb0dae3c42013c427008a14dc29c81b9004e3b8a2e5c0d5019a10a401a846b0b963f7a2e0c7410e1d107e07f81011a4a107c3b18f9a883f3e740188f970536107c7c8400180623e5c7cc84c50b82371c08081030bc2349478880311f2e03fc07580008bc303fc0188f9701d613e2000c0630eee1dcc89a800d000201e22e0c0311f2e3e6426280ff01d6021c2958e9300ca07fc3b5924089d73e14140c62d1f3903fe0188f9701fe3e6c23f8d250216043631a8f8481ff04340188f9701aa03fc2e285270d663e6408081091b8e3c4408986ab0f1e2eda07fc10d00623e5c07580d518da3e7426382811f3213ac7c8905f0852280c2e0852b1d2601940ff85e11a4a1e8c7c28105021e371c78880870b021ed471d805b1fbe03fc9998f8f03720c2468147b58382) (ReplayFast.packedGroup 6 0x184771809100ea082c04e81791a4902760018f95001a00fc71d800100c600ec07a80790d3e1d6c06182f501d2135c06f4075823e11546e34061801a000c7ca803f1c7614e40ce82d31a4a1b64884804b82f2042a020c03f1c7606e40e087051b8d00367cc8527001a0104009801f100d01067cc8039800241b200fd20d1b8d00360068f98802700fc71d81c10081003e07780f5132e371a006c5271f26000c7ca803f1c7614a4944804b1d25000e001800f0e61000e0068dc700063c4401f8e3b038201040098f9100920414084809d1a49003e0018f11001a371c01f8e3b0382010426a800100521b2c356810309f9003601c84a51f2e000c788800f1f3200347c980290da61d0c5db400f80c200360018f11007212947cb803f1c76004c7c8800f1dc602240f7809f018e003403a809500020bd407482151f1e0c2418282fb1f3a3e142ff82dd003e0b42063c03f1c76000c788800f1dc607bc044800d00ea00e42528f970956004c7c88095000232fc0f283af013e0bd407482151f1e0c241828f9d0bfe413204fc46d0986107403480fd0092084a007c00d00ea00e42528f9700263e4423684c300063c4407e80950002083c07482f50a523a4c0f8800e801b00e42528f9700263e4423684c300063c4407e800d1f3101d601c84a51f2e004c7c8846d0986000c78880fd007e38ec26f848b1f3201d40fa8581045213e40dc81bb0ee63b8c2678d451d2500e60828f9700063c440098f91007e38ec01c85270a523e4c74984c308da0774025d07f118100e60018f11020a3e5c07e80131f223e640fa858100ea08a40dc804b1a4a4bdc01c869e80eb00e437540038002000c6e3807509aa1294280407580ea3e5a013c0e31f2e349407c80630002027c7c781fd018e009c3f493931efd031e7cd810d1f2d027e7cd8f97063e027a03ac0131f2200e434f92f70316349201cc0131f221d6c364820300ea3e4a001c18b012e021c0098f91007e38ec0008d2501da00e40df8ee30006137421885270a560aec7cc8e9305ea00a408c81ff20fa3d3c35284d323263e742068f9a800734940098f91007e38ec7c9880d00061a7c3ad86c903ba031c56d87d7022d00e669280ed007e38ec0098f91009200e404ec80d0f7500e601f8e3b00263e440248038802736ac0098dc680b7475403c40419f2e03cc01f8e3b0082016c6928fbd0f761abc403910900eb149c0148f9880b73e5c01f8e3b03163c440bc8e9301e6010420b88c08073149c7cc8417005300fc71d852b0201004e01f8e3b00260274293852b1f323a4c0ff87d70d9641f435686a50e2e34940c581468027004c7cb84a10209004e009805b1a49004e07980e1007e38ec02080790d421ab40148f1100263ad47714029807e38ec0e0803880273e4c07080f3007e38ec020807909861a7c3ad845d00260484749820b0a523e640348087012a00040b284e101d200a417a80751f1d05967c9803f1c76010407980790d3e01a40438f9d02ca3e3c184807482cb476422b412199be41f404a803f1c7600041ca92fb0d8a3c447c78f9902c618fc18884ea80b736ac6e380e11f26130c01f8e3b031605e47888e9309ea07c402d86aa81c313a401f8e3b100e36ac0c58dc71e2205e427a933b1d25027629380011f3202741c58120813b1374000809d20c614dc0b280e11f2d059601f8e3b000213142958e93084a13cc2c081511e22371c0e68d54813b137400084a109523e5c6e380f3098a0544749838b01390546043803f1c76000408c81ff1e9e1f5c17a86cb05761ab40a3c4f51e210486692803f1c7600ec7718121094212a47cb809d1b8e03cc9048e92824310ac0008c370892111c7cb805d00222cfa08fce93023b00fc3138e3a821300fc71d84a50206371c35786ad010e03bc884811d1dc60424295810a823b492c089c1791d25042601f8e3b021214a4085c8c11d2504267c98069007e38ec0008f9915b607d48bc87d705ea3a4c10588ac820b135400084fc820700fc71d84a509ea371a080d28b1d2503fe29c916680fb364c00086350c523e1403e8f9c81f74bdc8cf84c0819b139c074405b8eb61b2422e8013226500e607e8039232900fe02d8f91030a349401f81811e2203d40b78e93019a01e434f86c902a2004c3aa40cd80b63e4400080fb101a026e82e8f9680b703fc7c981851a4a016c0c0816f1e223a4c1ca84fb1f2d016e07f8f931a4a04047cb805b03023c4202dcd25095e371c2508f95019a11dc7cd84c90846499469280ed0072016c3ae86ad013606e40de8ce51dc5040607f8f9303023c441ca816f1d2503fe02d8c6d245203fc77181012666048c08f8e930206164469041038852114423590271f2a12fc7cc924b0a721b2c3b684868203016c21484490ac2211c0a3805b245210a401a886b00b648a42148449004203fc7718c6d0a4e06140b7818103ee34947498f11023a0404126934282031a9435880f500c602240008f57057a1da40bb829b1b8e3e147ce84af1b560ccc0b282f523c103fe02d9229085211240008091024221ac07f8f110a4e06147cc8d2503ea052c0dc8561039e371c992803908d2140c0fc85811f2d03fe09081cb0d8503ee23d81851a49037e9448f92819b108c26492530e2d027e3148f9c813b14ac40340318a563e4a013c4c7098a3e7440f8f98801b))))) (q (q (q (ReplayFast.packedGroup 6 0x32ec30740bb89c6241205cc683244902de84591ea815f194c2c9807b19f2098c163898d10c9027e45187ec813b332c2d6409b9df232f4798407da19645ec6214079832e101203bc66f0c920e8203ac22524c21622037c1971d82088c0e285670ad20fbc1f983bd0db501a63c48735192d012e34186530c2a32cc025879280cb164c04c826304ca4c7424c803480c3008425c405b84f60002025ccdb0a5a0d12020c509071d00fe2058afc807715841da80ad0ba60ae201cc0a705dd00c61328a08805330040148b390cae2a1c5798bfb0ca600c45b78bdb004226cc746912919ae196c12e87bf0e6627845cc83b1210215745fa81971bea0acc17884ab0add00c6579802916723004543803104ba44a45118ab90bce1e9c5fe4031950e01ec5ff402997fe2bcc60080bf00522dbc018861517fa195432d87bf0e3e451412e821717f500c60148b6f15e62fec5ed88f3090649e415985930ca62a1c47e8021135a0d8c67c89b317ea204c0cb86511bea141c710402991da2a1a013cac11536009c13483310cc21f243a7802914de1bb41f980310be63f6c1c2818702f6063c1ae8e4f1d4e350c3db86cb20fa447c35280770542291489f825f06023efa018cac1004e0cc401885f91fb500c62d98ac11536009c33087c90e9e00a453783f30f8a1a5c198838506ba17e40c3817b031e393c7538d430f6e03d436586d120fa1ab486b86a5050e4b2c7c68a81153213d46ee80310c6e3fac30684a50e1500c60af84750ba23fa2014cac104d22672013c2bf1535007e441915a801f2d746b7400d9f6e40cc2dd902c80173ee42dc902e8007178c514400180163e640018f91001e34940068001005241f435292f70135002e293800c800700fc71d800f1a4a018c006800b1e22000c7ca808d0002007c14d8f9d099a009c7cb80f90a4e14ac7cc8e93005204640ff86cb22123c148618cfd0d5a0bd417e8f8f1efe3e14200832f05ba02da013c00120ba003200fc00f1a4a00340018f95007e38ec000801f1f2e135c0138e930062371c07685271f32132c0ff802902a21b2c77190ef01fd00c62578c36804f003483084d71f36364c01f8e3b001e349401d800b1e22000c7ca808d0002081429980311dda3e6417a84cb004e3e3c100868101823e1455f80f71779009e00684d71f36364c007800b1e2200040ab87590baa2afc2cc8a16803f3e6c006800b1e22007c749820500f9007e0078d251f3611fc01f8e3b007603e403c869f0d9244d42748d93001a002c78880010fae492c0ff8ee31f32138c01382ba801f002c0c58f10801b002c788817500063e547c984230992003c0064013873a40f2006c0031f2a3e4c74984230992003401f8e3b023201a40058f11011a000463687d702a61b1492592fb03da0d747cc8ee31f1e443c7ab8047090a1dbc345823d04823dfc76e87f1073a0cdc20083f9080615e40d9819505e500367498f9300063e5401f8e3b1a4a00ec009800d2511004e01f8e3b1d2604640018f951f26108c264880700723e64362800f8d8e1b2a006c7610eca41f435480b90fad002e00580131b8e00340318996801b00340058f970b0203f40018f95099607d4046803f1c76007c88e917924de447c0dc81bb1dc6003c025805a801f002c0078f911f2e03f40018f95001a132c0fa808d007e38ec214804100b748c474940418002002c0098dc7001e3e4402b80af011e049c6a28693006a221c1c3839d047a45b47bf401f803e3a4c020852b0097002c7c9804b02f2201a025c0031f2a108c88c800b00de3e5a020c00b0026371c0078f9100ae023c0068f970b0203f40fa8565000600fc71d80010dde08a411581b903760c9405786851dc63e1416e82e7024e351409291ef0aa5007e17a800b001a3e5c2c080fd03ea000400f8f850082442437790dc808300fc4608e3a803f00fc71d8119001a002c7cb858101fa07d4192822b0dde4424362400f8016004c6e3800d1f2e16040018f9501f6265a005c00d007e38ec0058dc709ea1abc356910900b600a47c9400b803e002c00681f500063e5401f8e3b00823e4c007875700c24424025880c8083007c0018f95001a132c0fa808d0a5600a4749907d00ca01048f04061803e00340fa80031f2a003c996875680b7007c0018f95001a132c0fa808d00d2003c8bc404181ea265a00fc0bb007e38ec0058f910092000c7ca801f1d260104692852b1f26203402d40418226007e01f8e3b11820104692811d003d010683e86a5017600fc71d800b1f220124000807300f24174406400b801a07d401f8e3b0082002c74988c1221241f437786a500c20bd405d822707d24324692807500ed0186006800b1d2600fc71d811900063e5426581f5011a3d3c1ff80f51f0a0f1c692400b80c2000c7ca800d099607d48648d2501ea0274771820b00623e6c295800b1f2614dc21181b7013e1d5c88c9264813f024400082f501d2136c7ce8309060613447c7400b8a563e4c864809d1dc6086400580031f2a432469280f500c6003426581f5011a45e43b687ce8017049c1058091007e000417a80e909b63e7417e830906063e147c78f7f08b20e7483983b300160b62018c4770061027669280f5007e38ec031804100063e5400684cb03ea023429c85fb05a643dc36a91e10dd60bd411383e900eb0c8c22c8f8480c3) (ReplayFast.packedGroup 6 0x1943df82ab0fb601840a287a71dae2092030c0650f7e093c04280650f7e1cac0a2824f00c2021c32b922d0cb609c42ee871b0bbe1f6a043c0650f7e093c330884d01160224680825d049e33dc4454085a07e21ea03bc48d0fb2180a032c733028a0214135806511d2075445080af11fd01961358787011202346f2806500ee24340a281d70e66073a03bc08d01121e1c6f287330dc6051404388eb10b632b471b889f0bfa1fca032c08d01121e1c6f2826b0e66051404286530b2601940108cf900ed01960a2885b11d632b40324077815e03ec03b426b906e20cc410808d01121e1c6f2883b0e661b8c0a28087195a38dc415868f0fbd051649481450f7e1b8c0308845123e37ac401802111e905161278ab90cc101861278061028a381c32d85e90219051612781450cae19543ed826b109a4b8c10f426b849e19543ed8657028a09ac139887b07a23d6c30a889284d709ac139c24f00c203fa135ccad0e6e1e2c12786570c7209ac044808d0a862212135c145049e09ac13986570caa1f6c2ba86830f26224a139c24f00c2197a135c58d02890756656885c839f21a465688a880ef1e1c3998089011a01dc0ea8cad039d07563c38733114232b403b41cf9bca229203bc089011a09aa030c7bf0f0e1ccc0a28089011a073c030868300ee20f40ea8109050e09cc0be8cad04d50a1e399808901160a1c426858b10a507563c381d51222157447a41d5811202346f2890280ef1a0c1d88085125221a465688a907a20b5c163843723a2075403b42878e6632b43718089010e1fac71b88a080c3022412787bf0f0e1ccc371808d010e210441282870022208441b8cad1c6e379441587df00c220ea143c7bf0e3e0974740882084db012c10b426b90ba379443041cf828a09ac4108085039d09ae3df826b0e6632b413642738042227a136c08504da073c415426d8ca602141d583471c5e39d41e58a1d0d06323449a8efd1f0e164442281fb00f509ae3998869195a22a450e8928828b20bc13587bf0e66051413988ed118d09ae12780ff028b215c417887f049e017c04288c304d6051439a82730e2222d2135c24f0112022c6578021113609ac0084065913e0194477426b84ba3402127c84912720a1c12786e1225a09b445781d711f1093e12788c904d60a6c404428784d6202412788c912260a1c14dcdeb12450a1e044808d0dc21e1414d426b90ee09ac48982a10f1a1ce41438cad115d0a1e1438897109223b40e642a18112023414dcde5121109ae143889704d601c4457426b849e232443b88490112022c656826b1a021ccc099825d0e8e22e447c428790ee212449c8287115e32bc4964287849e232409d88f8850702b45f64281921e0b1c1a783a507c2030a139c89b195a215a127c08501120234043824f122624246f2878d0dd20a0445788771c6e202411a827310920cb4195861285030234044824f122624246f2878d0e7209b6656887684d72494656424f8112021c43b8435115e32b439b86e7049e202471b8908849f29fc496424d8b8e4042120c3cf058202842bd88e284570ed42af83cf1426086a114c561267a12f40548202844f15748404187830e03f2112c9af172a088c5f5402b803600aa05cc1350d0634bc1e885750afe15f478987031086236c11c80b8843b213c35c83a4842b24c45614213a3020bca108c35b043d08060198200805700ac98d820484031684100420b84da093c100c2c50401082601a880b25cd081613687f8840702543864201942a181206ec34b068e03747e490c483f30d5407e41f799761a020fac6531352169a0f8c575132648ca0f7c5950875078e81e81350c85077633286670559076e80c837a839f0ec447241cd984a2fcc0108a9e8397143442a800f0c3a236a0e2c1db1621033610480cc838311040ef41bf849218ba0dec43305dd015e226805705e506ee95381e30c0906de288851317a60d9c01a41af9e2605a20d0c3c717be10620cec75905c906566948e06830f4524070417fa28a03820b7c1a70a6245340bf884f0ce618120a2c6570e421f0474081450cb505967028e2482131a0c0844065a636019201cc3b50071057e2b082c282af0ddc239415398a20bb208ec0e5023905462ae8858828f0ed43fc40078c2e001a093c373043904961d982e282431a0c1df411f938a1c6a08ec0e71659046609f8509032e2b7c9369344822f10e4432410d821a283a089c7a722f6336a086c10d143225044f58e6f1421043608d802113b1042e5e08e6f1349040e53d80211771040639d802881fb0404582821f161203f45558a4313e23b5c3df87330f4e040c581859301c214fc1a140fd820603f4521410987a22f92081c10315cd04163be87870081040e581821f159a04045828a4313e20c9c010896d25da156c45d87a70566120c57d80e11612065c7118aab0052397407f410182022c0c5738b091486008432985b310ce00a46a987bf0efa087c2c98cf901f603bc57d410196062b9c521886700421c4410f404b8c2a486c02540ff817e198207ec3b110ce239207dc7ad0e7d032699180c881eb058c2ad40f387a219ec69786150aea068203dc54d262d0196032807a81df17dc6a5827e81db0b3412d40e3955e2002070c02916fa2d6c5bf85e915761cec4c48a6300422d9206fcc3b018f32742388c988187)) (q (ReplayFast.packedGroup 6 0x1f7442142d185760ec4341841507aa0afa0e4c61b05760b3c1618683076204ac0588863108603a420a89431e1202941ea85ff039212dc74893091fc10b3e341812e82570c4c09542c389b60aaa15fc3c304ba0ad2155c2bb01e64b3c1d880b10d060554281887d082a041c47283b905e6097458682ab0cb642d411542bb948a25647378a88840b10bc1f2411382261a1a00dc01b040903ce65985f901e60aec1dc83d107b20afc1d886ff0586187c7688bed01d2210c78480a519dd0b0e341867919663b445f68b4f043e195c19d865f0f7a1ca41b282710baa152478488da857f0aec1e885f917262a6215dc6830cf6185454c867d09ce32cc76883b10d064b841e688da81e724d42938683016217e40798bab023611f407f87c70f3e24d42b292e307aa02fc90e8ce90706400c08981d11aa2038423a858281e71a0c23c80f285572ab457e896f157a0d040cb9142845745147208b1e828f051c42140d18d06347465d883f0cf502c62ba84350d060aac15d82bf01a21cf405882ab057615dc15f8795046e034445883b310860284109822a857f15dc458885485771a0c21a82ab0cfa0f6439e83c304ba02c449a82b595d2390459842ab886a0aac15a80b117d90ad6341855d2102008c32381510aaa19f46b7883f065a3c241868ce6855702c454c41f1947a451452e40b18ca61a0c2c68435262a38341ec81f10162157464887f50b222072058c0b1002107c694c8e5103e2345c5df8f4a8163194c05884e1093a39e42c386151e9619fc276923285431aec10f41af9d02451458b400b801616dc2da8faa82ff05fc07e408d835e27a2037c71f011a1df4371806f12ea2c6439d8aa080df4514553895f00de2aa214dcab104f627e2145cb89241a2922037c06f04fd0a162c982c71122032a0a5c14b0b220d1c7098653010e1e42087c593021d09d65cd8653036222f45648b9f171e29ac2c9802119f223b44c880fb16ae2e5c19e8197174203fc3df871f0e660d546fa825d056604d413a41b196462b2419d828503622e72144c3af0df10a165d08b230cae2e2c2f4865b0f7e1ccc02f8ac9039e0ee497682b324e22d5c3d38a6a839f185434085650e5e00a20d9c31511e626c40088445102906c65058b9b0b662e842fb82ab0f7e1c7c1aa825d18562e7a0d7cad11545068604183c70b61066604e917a803b28f400e8445187e02a467a85611922316c02c84e90c76199c4ea8a3b03420c9c3e287c90d2e1d3c0cc914a8343068407f8a4f0022195c02e81b28343111462d866082cf311c008414d87ba33520a5c26314e1043e1d68653058e197404c80af1d122cba06bc6150b220d1c1ee80d70fdd021e1328cf90021007e34183ab1a5e3c041e8843504ee1c0c2bf81b11d1e021a004c5910b5e19b434183c7003e002433d8d6f07f6048c2948190801319b42c885ad003e002400885af078e1a0c5d586150b8a09e4091814d13a5007e3418401021e0b9433d87f91acd00262c881230b5e129c2ad84ad088a10f42d685dd0cda32cc329868302ce00241fd867b0cfa187c00f81af039e052a0b3c591024616bc25685ad078e1a0c5d5814d050a19ec1fd8834829b1a0c41a814d07f6171c33d41238ca6103a00fcdf1094e156c3418bab0ca6007c137915104b6168a00fc66d19661fe41968166801319b4341841307b20f541e381910a4a056c004859b06ea210c3418bab0cda1774327864d104619249918cb3003e10f41ba81230cf60dbc55b85c5031a063c0a5814d86d60a24086414b92ba198454886891515048e1dc88d70472048c1fd818f0229048e33685dd0d060684091814b0322053441a895d12a614ec4aa41238246405a066c0cd0c9a0de2066c3b10ff2239432685af050e32cc1d887f90d061924327915b05160a6c2ce85cd1a5e0a84911823901990a8632686830b5e0a1c14d859d1a5e32cc1d887f9039d0a6e32685af050e193c3248cb322b60a2c30f83b10ff20bac1968cb685170ec43fc86830c9a19ec2ed8d6f0b9a0f64271845e850f192484086830ab631dc59484a722dd0186030877a84e70184145426b80c243a2127c06119e5087603091e0841f018434541f980c244120eac0610e29051e3ee814682e7283418a903c827729dc5e681d5027505b61c0816d02e607aa0eacad9176a00840fc413b94ee2f340ea8ad9174a2f8c09d8bf71a8239bc09989bd1cae086445b8b4511da305209dcb7917ee39bc4de8be30276163c05f8b4483ab075408d41d797ee39bc4de41d583aa2b640eb820f1cde2db2107c98700422d8a0ebcad9021a075c12e8043192207e65dd899f1a81075e2f58ad9225245145958727191a1f245e5861505562f220eac3d123fa02145e541c983920f0a0e7c32d11b502161e880851a0d00ee01d869d117106ce62d865a831745148948b1a830b33c430541798162126a0a2c6411b91044e0c28e5b241a37a40bc818b1d62189c798402b87ee0f64196802b107e32ec52b8606811b03f458e81f88117293c8948a3c811328042ef89fe810f06cc0d8801d043902161e883b30d060b5c163867d124e02841d2820f19750196099803a80c3093c03287bf01fe01943df8145049e018404286570cb617742ef87db0b32021c67b809d0225021e127808500ca1efc32b865b0bbe1f6c03081450f4e2102042c80f049e) (q (ReplayFast.packedGroup 6 0x4412e81f081030024013403184ba0d548a2835b067204cc04f89dd00622d9a02fc21f228a2da2016c1b1134644a44bb8b2713f604fc32a819480572b3c55690a115790096004805e803728fc00bd12914a1003e2778ba6801b171c646400b801608e43418793196603d2005c00b00122fba005c4fb0b2600243418389167e17dc61585ab019e04f4118800b001900260048081001e1a0c00d83b1241a005c01285f721a206840de4025802e003c00d8009241a02041d88cb30b22021c834832d0fca0bca00bc00f0036002441e8017010604dc0c78b10802f006c0078593010e0ec432980b1042e0c5466e828712f9002600b802d07ae006c004916308020fec04083b1004a00ac09982d9032100ae00d802d002e0cb4004870900562ae433087bf0e3e09741084025801e00b400b801b0d060cb4004870900562ae41eb916308020fec04080b11756009404d88350b4a048a012c017005a0f64012801b0d06029432b859f0fce0dd442140a580360094040802d002e0cb4004870900562ae433087bf0e3e097406840098102005c0078683016200446488bab1be2003c0088c9100360cb441e80b10d0a4e0400480cd06f2085c2cb816a802f00b4040800f003620f41d8801700220bac17984b302e5005e00d83b1001e21f4341883d0ca602c400b80c5014a158c0e58943095a128c6688f82814b031400d83b1001e098c43e802d010220f4058903d05de02ec41f80a50ac502ee00d83b1001e00b40408263207a0bbc0628683002e106443e883d01aa02ec4d58685095615f40f78bd302f62c52068c0d11572087c740823f0e31034655c86610f7e1c7c10840c5801e1a0c00d83b1002e1064131802d10fa0f641eb8081018a40f47d980e9017605ec4df887d036d03160078683003632441d88017005a21f40588593018a20fc05084fb11b1031630d8495181e173a00bc00f0036098c1d8887d005a0f641eb8081107a1a0c1fe8017038a08dc09092d5111227bc21940178d0602c40408bab005a006c007826307620f641eb883d002e40f417786b709661d4c25580bb04ca098c1ba81ef20ee17dc0ba8181026216aa00bc02d00360ec443e800f0b260f5c34182390462005c33c402d801e006c41e8683076200b41e991f8805b006c196832b0d0619ec33e81c9001e020401283b125c2236c20d8091005a023c04a8d93105a05a43fc81d102aa10342d484b7072d02061e893290d06006c97081c910860a7405c407d8bee038a012c0ff0f8a1c1c64683d5017e003c341801b07620e0c848891d11ca3f8c20880cd011e09c412680c50642097415886a68037003c00d8c91004a2ae41504057952209fc545404b9cde2c62012c025191a1874007804b0036085c87a893507aa4c6c2c986530bee16ac04e8d190a5e07d2012c00f0096006c648865301621a0c01283ab07a234bc33d8127197217dc4d04025801e09b4007804b004a195c32a8a54804b1a0c012867d0772006c00780b10b26012c40b8c911822097412a8057027601f4523865b0f7a1ca44ea8a370cb228e203ed129149a29445b9895280af164c32989170bee16ac25084a707ea044a012c00f004a194c8114025801e164c012804b1822144c44e80438bee16aa012c00f0b26194c6de8650803702c400d800f00221b748658a791505006e341800f0022006c13b804b0b260f440e480b100fa17dc04e401b801e1a0c32980b10ac6385a007c683025e006c54c801b00ae003c1d98683004a158433787f7045e072c11b87d2804b1e5400dc02503060f441eb808100ae003c1d980b1023a0344100801b046a210c0748043025634fc050812481a315842a7823701a100960078081004a0f4408a804301e6015c0fd40258d0608d426c8147004907ee1eb811d21da3ecc41f4115810213a400786830ac2347446781fb015a2ae405886610f7e1f1c3cf82830b12160c10c8565022a19f2141cc0d020a00a2040c00f0d0602040c18ab90506086411b8f5b0cfa159420d82ab12322fa4172886c855714142c242838102003c34180f3004a09e642181c98cfa139c33d4183801e1a0c0c180f3004a210c30d867a810302040c1c235001d02060078183014e02b40798081016209e409581c884f3003c1418182839308040e44183801e0f4402b80b1022a15840c181e100861ebc12e805904162ae4598912915d1072624a80348307003c05883d1022a1584838812b98b2010a08ac3b3091e4b12079c3b310bd02060078843107e028408a800f07661a0c20c83d10162101c0c1808100861afc0f5405783b2003a028cae9228a2d9a007c0b10d0603cc15d83b1001e0f4421b86830e062d0a007c2bb00ae0144646868307620afc09588631ade15fc290800f1086250c0c784188257015c02885210555015e15d886300a208e4007405181e617e40288057078604ac09b87af233a112c675412b89b647ea02bc05101e64b3c15d85f902361a0c02b840904f2218c08989f70f62210a02bc2bb00a20ec443e80572086136c088885480af0aec1d8887d11ca03cc02b84e508a2467482f84b50cd212c202bc05101e64b3c2fc811b031a044a028c0f3259e0aec1d885f90d0604ac16181c90c4603544a384e5059e046c028838b21463f847488056859f1a0c967811b1962044a0e4c2cf0576186c0e483c305a2) (ReplayFast.packedGroup 6 0x1600e8005002a0ebc0128009004e194c98d80110d1e453400d81a7004605bc166839d22f61222011c56102be30fc67a8a13091a34da00dc0250d1e0024013801b075e008c0ee8c3e80470024013802511aa4c6c2c9865324d6127c66088648023002400e8005002a009c008825d004a006c2ee808a80374c6c2c98653075e3e0c615809d1342406c6cc917b0d2a0e9c744861b02de45ba00ac3af004a06e40048caf0bfa0b1c3d3800707520bc489085f3145e0e1484180ab0f5e31647e18de900020bfc122921f1aa2013c105816f0411001e1d7808f0142029c14081a70346030a002c01b076a0074002855f000e012400a8025161a1b7c47d4015803a009400280490abe008c00a8009000e197c3df871f008e014401c861d056a097417880a10ae500e67e586810c0a1a5432580390ae23eba028cfcb0abe17fc16082c50d02242c1f3820d040e014a023c0250abe008c00485571692069432582b70c06182465d82b3005608ac0238e38809315d4002404784ba04cc1f1401b800e020200ac01d000a102c0124007800a00740128593000e005424988bb1822085a00ac005003a00942c980070022304424b80090ca6005491e9074802b36643d2826706a20154328854b0aa2077400a4007804a164c01080870022098c2ba821a800b002400e8025000a006c0038021002208041c2829304ba000408f80470092198432f8c5b13ca18e421e8eba80931ef43948049156a02345528aeb228e27b2024c7bf0e3e06ba023cb61167a33b4571400780360074004800703622c940288826800f015c2ee801b003a0ed40028025008e1efc81f865f155a17c456e88f70fc6001c0998561015a0942023c0570bba006c00e80250012011c3a487c1207e17c456e8b45020a1f8a023c049008d015e00d801d001219843df87c90e9e011c028804980922d140828b3080a32e940828b9080931ccc38f83b50092234c0828afc80930ad412e8e6716cd011e38f81b116762bd44698bdc80370024013801d004a006c2ee8cf7172609742ef8a471c8217a456b401b803a009433087bf0e3e1df402480471f0630ac21e825d00a209fc00d40498f7e1df438f801d004a164c014817f04ba16bc21e8a8e808f19843e4874f0f7a1ca4004801d009206c400d8a5f14a228fc32b8143214248b45e880471289012633087bf0efa1c7c00e80250b260024024813b00a216bc21e85190a3e18e43978a5314c22c1c536405184ba062c52040498f7e1df413f801d004a001421e83151fe2336c2fb4005803a009406980e70c3a012402880570ca6164c93c88f3062e0b240bc867b0ac233d433382031fbe144c328812d03d200148bd831480af002400e80250c3a0124013805181ce17bc160888d17aa32fc68882b88093039c0698502803b015c004801d11da009c02b831905960d1c1ee803f0022035c87a8d6a807f164c3298319059a0ebc76681a7068e3eb474c83dd0ac231bc455807701d2028c74a820502920a2200ec05701fe1efc3be8051007e194c01085932636095402f801d02ce16bc409843d04fa194200ec05100ae00fc01082552636164c07f87bf0e3e0974608849300920ce4409835500390126028803f01fe1efc12e80570b260084608849300be1c7c0bf84832636194c3e3879f0f0e1df432885070a3210f47c18049228a00743c885f704964bb2024c5190a36012401081b9147220a453083550272003c2a1833f0ad2066c52d86d9087e083a02fc0290b2603fc3e287670f7e1c7c05f8a5f147e451412e85af14ea10f4278848108a6256c10b403f80a2002407f87c90e9e1efc01f827515122dc438f8af5228a23448a4403f80a2017c522805701fe1efc082803e80bf014407f87bf0e661c7c02f825d00e22a540708065030d01c6004805700a2017c12e80ff0f921d3c3df8d41026602041da80ad020a395c45c80710ff22d2c40d8ba50a0e0542038c0bf0e25017e07f87bf0e3e05fc07f87bf0e3e451405f8a6506aa0ed4056814480a3015c07f87bf0e3e017c038825d00a2097407f87bf0e3e07c498d85930ca6002407f87bf04ba1f14383877d017e0994131809b13da2b1c19382b104e2027c0be874b043619c41a5890a813f2b9408f827f087a17dc7c1409b81fe1efc38f835501070ce43c8407180be015c041801101fe1f1c3cf87bf0f0e1df4399871f15022fa4574823b076a35048a28133008e026c175807105660b045f192711bea09fc1dc8193001e159433e86810cca186c40d81d2801f160c007850a813700440048b9101fe1f243a787bf0f0e1df405f83210dda0fcc1dc821901362f8c8c683b5013e199433d86151976067c05080b503c1027e1da868d1b4a15940fb409b876a157c3678da503d6074c65d80a70f51020e0088b6680e30ed4175824105e5017e07f87bf0e3e2b8c5b0914504ba00445ee40578106015c010801104ba03fc3df871f013601c402f409b8106015c010801104ba03fc3df871f00be0f7404180570042004413183b506320d1c7d6814b085a0b2c1708159052a19940b6408397da002402b808300e203fc3df8c05020a3052041c0bf17da087c5c0858f1759015e54c827701fe1efc10f80830ac2211c38f8a67228a097404d877d051a1ffc02b409b8ca616447f781670ca6330401a826f04b5020e07f87bf0e3e)))) (q (q (ReplayFast.packedGroup 6 0x30ec5d182911955007632985f30ca64b3c00e8c8f07f6198c970801d000a333464783fb0046198c13c401d8046194c33192cf166646348418c8f02c2314c0ce8c5d004a0c4c06087fb003900961ae8663194e19ec33c862506da16f446d8c73194203ac18384c7049d008e329864501260254304892a803b328461d800f2146495c23d8c98802f04cc01d400f800a2b840078017134d003e08d8bd90b26194c00783870372239c53d801d177233e407d401d97b2046c0078bcd00f22f0a007cb5f001e29ea00bc1030235003e473811b17b202bc5dc4005802e007400780051cde087a00ec00f004a03fc3e4874f001209d400280290486289a002c005001e087c4db800f004a007401183dd068e35ac89f8ecb11c2199c18e8f86804700140078025003a17dc00480ff0f7e1c7c55c83b71a8222048a2825d1be216b415e864d054226ec0f18d6a802f003c00289cd001e087c7378009001e009407f87c90e9e00a43518274801f00740028009002e003c0148275144a26d460185e70caa071a007c0170012008c002801d001e0e147378979139626544a4846100b6262c4ac8299052e094c6fd400f8046005c0028031001e39bc4c5400f81fe1f243a787c70f3e1efc3c3877d0e3e1ef400b80090046001400e9145229246c412e81410272272c4e189950ffa25241e1865504be01d48a59249081607cc1de89bd0a1209fc00786910ace10841354031801223b401340238012001400b801d13e621cc5678c551615005e002801701fe1f243a787bf0e3e164c00e8217019e0974011914506aa0ce40188043005200e44c282431409010e0188017003a085c12e802301fe1efc38f800506aa0ce41ad91450b26033c3e4874f027e010c49f802b2295010e00b80ff0f7e1c7c00e821704ba008c2c983550672033c01cc3dd1ad500c6011801d042e09740048005002e09d407f87bf0e3e4514004835b027e21bc47689568047007410b801701fe1f243a787c12636164c3298005001203f4011808704c623b4018827515662b1c07d8acb048e020c0344031800a005c07f87c90e9e03f43e3879f006224f453e822319fd00c60028009002e03fc3e4874f01fa008c4768593010e00743df877d2636194c924822312d2259c07d80ef12d500b621e80428047275451d824312a1005e004801d000a005c1c282171916000412e8039005a008c018833d102e34ca016c385000200b4046403993ce390402589748047001400e821704ba008c8a28e41067a1c7c69987471296022412189fc8047164c0438009000a007400b8c8b070a0004033821704ba4c6c32980fd13ca19843df87c70f921e7c3a78023154a03ec037402397a237fc111893c802f008c002800926360d34087801d0b2606ec1c28217102e000412e80312252005c39d89528047164c98d86530046032c01c809d022d00e600e85f68063291c51b827b13a9008e00e82c70b26085c2fb8198803b007432985910046185470a8cdb11e600e402392e90862137401882cd10ca059c04e825d0bba34cc19c804480630074011861511e6336c02392e909ba00c43298b930092411c29388de8093095c02240478062007401180050c2a00e466d85910ca603fc3df877d008e017c02486cd0496141c13085ae809332d407f87bf0e3e06cc823825d1dce35aa023c615029a366c333807b1d9900c600e8023000a185401c859111e638543298171010e17bc02380ff12661e440d987bf09320d8c233851101ba1c7c0184047804618542f7801d0b22021c0b88009000a00e409188f31c2a194c06483850dfe04d44be80350bba0ce40948d3304ba0f0c2d7828b0952053c3dc81908073007401180fd001200142c881230c2a336c01c92e908a6011c78e86610f8e1e7c0248aa3158a195c278872f06be16242b2843d04321b7c18a838522fa20d2024c2231d2e18641554047803a008c66d82b3000a00244b1895f214225843d38950807303f466d82b30012185407f87bf0f8e1f244d887330f3e1d3c01c84f10b12160c2b2879311be366c33283b920e623ec0238223229624f2023cab3048e0e4201cc0fd12ca2b14121810c8047087c002810b0012009400e80ff0f8e1e7c55c8005004603fc3e3879f138e13c42c18565133205844db8d41100a03fc3e4874f0b22194c7f781ad010e253416a914b06920a3c015c3b91ad50076002811b003a009455c80ff0f8e1e7c10f89cd0012008e0808e6f1c1609d200ec01d01fe1f1c3cf811b000a0024015802301fa21cc700402b8012001401482751c1626d2011c01d01fe1efc3c387330e3e001430a85991a8204fc4ac88ed0c0a156c4c582b309064514938825d07720f0c46f88bb0aca142c0eb401d800a008c22d8023003a002400286570cbe1efc38f803916ee00aa01cc1b124a22652015c0050046046c32b865f0f921d3c3df871f003a0fbc1dc81cf24a22562011c009000a03f44398aad159e195c67d86191d35007600480050c2a166408d87a70c0a156c1598483005617a433087bf0e3e1ccc3c38aff1c7209741a983c31176075c00e927107260ee40cb88df0aca142c4da401d90ea1c6200dc56101463a540f34015815215840d181a7035602441d7805d1166284c25d8e95106232ec16583df0f6619343ce40118ac2069c04883af02de0b341cf82050069) (q (ReplayFast.packedGroup 6 0x494438f874700cf090c51a4065800a2a7a031c005184200145c3821f00c2274c1118c0b23622bb4453871f0012064c3a388fb0aea38a41f74061800a073202fcfcb0011010e1a3803280834c6c03e401d803a23ca008c2eb016e0bc2006c5530011001e5f78041001a00440038c248023010c0088c24801b00240218b0f170600344e78c1d15da301a006cb830012010c5878baf1536003460340439536010c49780851849010e021805917dd010e5878b830d06002402189cf0232301a021c6830085017612e875f0395014608c80088087010c5f7404188163092003ca9b125e1e9c00388ed05ae0e240a98b51070a016c518400d801a09748a2871d0e4a1e143c08040804b00540284011953600442058bee8023273c5878c07027e002401288ed02ca2d42000c00100210166000822680af00040c240558002076a029c00101910146000816e809f000407d404b800224ca024c0011985011e0009036808b000443240438002415201ec0011fdd00ee0008fde807300048a6403780024202019c0010ca100964e78c1d161e466c5c140238aba002200bc15719510026002800917cd004e1c282da801b005c1bf40098012305c0108a92801300240128023001a25ac111813b04422c02006c00d0046004c111813b09e21af42c483270f361c7c50391b11441008e0028c12801b004c006802315522d1c7378b3680470014011800900262ea45808c13064e343c5fc4025800a2ea2011c0051459004e00289c0801b00141ee8c1b11e22a4a004c0091526004c006401d8bde080a009c3b1122a2392006c009160227040068c13168e0cec09d868309e22fe451683570bda1c8c39287970f021e7c28d85830c7a15946b7860d183616fc3c98388801b04fc5fc40018002063c01d4001802600340008653006616cc0128023003a30c463a8c6b261e3cf4878869f00fe1bdc01b401d8046009401985b30026003400086530cd600741348981047a00e4987803d18e24c0c878869f00fe1bdc2fc8ca0807b003c32985f9174500e6329800d0079008e0098653008600e46178023009100e6329803880870004329801318d6008c01bc5f9190900960068001004a092c3a2805d006e320c6188c7d08f6003a01bc0430ca6004c01b8039855e0a8c01c4037801a00948be804304961d1402e80370066004c61c8c2f185230cc0118044808700948be800d04961d1402e8042808b18b40ef8c3b187a11042e28c34808719a425e865314350096000801d26160094642401d801a194c00e803d987218d4024401d80260034329801d18e218d401cc5f918e5007601980130086011401e85b3001a194c98286fd21e21ab434f8f7d0dee00e42fc8ca1003a05747f98c98808b16cc009800d185a317c63281890c6a18b46318c670b8a31a2021c043008a30b41518c5e808b0aa42eb4043800230c4630829f18d500ce00680010ca617cc9678c850c663282009c0010ca619ac01985f3259e44fc61d8c850026319c17582a913bd004e00086530cd609240094039801a194c2fc90a28067194c01c8033001a17e40214039807200cc00685c90ba232843168ca68087428c0074039806616cc00680010cd632146418c310b92171c07c8c7f190e11d40218047188200e417592af18f201ac1b88c7b18960c240fe806119a6011463e40478002320c02186530cd6025c179803080870004329804323c606fc63e803703823102019c001006630c40068c8308fe003a022d2ff190100ce00680330c5618d465185d1193611dc007404380ba478a019c00d0c6a30e2006c025001900766338001190a03c4622400d801e010c00680010cd2194c022804700c617e46428c67055203dc01e804b003a286c01988c502ee16cc26b8001190a1a7c35090f10d5a4c140788c73188a0c6c2e8810709fe329c0748c9f05fa07b46e7403389ae0004642852708d611442958ca50066327c1859029099609cc639404b800232141548653088e12bc6558c44809317e461d404582ea0112021c043008f4c2c61d404380864c2c6478001190a324c17d818d18ba0fac5c640458222410c28184d70fa9010e00686530bf2319a006c0430019008e00082a7054a30c2009c98104d10036007930b004600ec98580010ca619ac33184d7004a30ec642806301ee09a43d7846b0b66149c2958ca518a607fc00685d118e60a8c02284cb193e13fc177821307b60fc4009867c808b0be40fc81d506ba0fa41c2400d83fe000464280f700c619a4322866b0cc6329c2ea82fd09a6003410e85e520fa1f5a021c05d0002194c33582690f5e1d1422784af042500ee329930d000218c463c401d80e60074063402381be007600e83c51869007623784771865003602c91e28003008c0b0800d00460004324917506f900360118001003a003401180010706194c3a88c8e804b194c3a8402380021fdc00e803906560cb43318ce2800300943298023000200145a84023804a00e4599866b01564634188939908b247ac16f80228003009401c866b070a00743318c890cfa18848f582df00020d842948c4c8073194c018c00515350096324802506220c3c6b54025a2c20d7400e865308b20cd48f587fb01d6008c007930b0ea2317465090a3191e17441b68371194e324c62984c70612093a011c653001e17e43a88ca1188a) (ReplayFast.packedGroup 6 0x3600b80e5015600240398005067a002c02880c30b2602c405f83571a1a1c7c06887470082037402f914b001a0ee405688df01e5005e05b800b0162001401b8025009e0292005c0510186001400580a5002e009c04240178162014406188ed0f4e042405a8385002e033402d8072801702dc00580ab0162001404a808500a2030c2c9801b043208cc1168cd911e6181444682b302c60064340401b801600240588005012a021419e8051018600ac39080690326006c0e9402b801602c41da8005012a021419e850900a200240619149228a04cc12e81e5062a064c21e80690efe1462005c0b1012a014405f81d90016017406b400b817e0014061805101620254042800b016e00b4099833d0e4201a40c9802a805b02c402880b7012a02140618005005a0da4465402d816e014400580b1000a0254042833d018602fc12e83590e4201a40c981d900a6072c5e980a105d100ae0f080a1039500968d8871d0f0a01440dc8037004a030c2c9802d01790006000802b00ae0112015c06500e203240438045068e00c405885930086141c015835b04ba0c5461585a301da085a015c089011a1c8c392871f0e0e1e043a3851d087a0c547c1825d0bba01bc06282b1229609c4015404580fa01c4022809d011a022c04480c51a1d01160228071008e02340b2807c808f03746974045819201c201fc0b7027e029201dc00f011500e617884a90c110096332855b0f261e9c2418565012e0054285807e802301d409f807e80130024058805100220acc16380250109009e03c80b6804b001433280ef014a00941dc80dd0cf900965eb813f016d004602880b1018619b4012859300210096061805119b602c401280850bee0a12012c0c30162099412e80510196120c2c98005015602fc004866d0cca0e1c012809b012e02b4019867d10261f445a689aa804b451438f87470e3a44b43c280150aca19f41dc891b229602a200ac50b0a82065c02c4009809e15840618051001249e40658cdb0c3601b42fb8438801315840288665037201ac06180b10566000404280090772072416080bf009e02dc40d801504ba0b84680819303c2006e0998970802b199433d8615042d0026027856124e21cd4390877f228a09743e680b6800300040044013812202b40734001812a09dc05f8031016200e400086730cea49e447982cd066e004a000c3af04ee164c00d8fad07460e8416582cd004a01dc2d780e9002a028c000401b869a006c012c443088a1c0200dc34d069e0ebc13b85930b5e08a400d839f0049006e1d782770b2601dc00d85028027004c04a83af04ee0b34165809312421804340867907c20e643328047007601b407880d5004e0ab402686f5062a17cc675403b891a03a4051881b03cd009e83b803b0165004e04a8277018e009c04a827725da0b3430a855b018e00fc9748013086209dc2cc80d510320ebc2b08045088a33d418a8d37199100fe04a8319059609dc058803f000d025606d800680130254027800881cb02ac193807281b732bc00f40d581ca035406d86c081e72f4c1bc408181020d5a078c4d500d900be06780230d32039c006802f256d002602080dd0011003e278800e81df14dc2b140098aaa0022073c5590011033e24980088177125c00440af834a0022056c4990011026e2a38008812f1514004409583560022048c5150011019e28b8008809f157c00440418a1e002200bc0171915007698d80ae800b087c00e8615019a02b403880bb000e02bc03581b90b2633e402780cf000a026c04b8067036a02544d88040803b001404d80ad00e2087c05d8007015e025c2c98cf900d626b400e80cf01221e3439c887101cd02460568071043e02ec00380af00d626b44798483019e00246f28090800b02b4038821f0176001c05780970b2633e403581b90762013c34180090122239404a80050cf219ec2b28ad2800b02ec10f806b0372001c2c980ad00e202bc67c804f0012024406780970762239404a834100d21cb434180671756048c30a823102ae033410b8659000a0ee457b82e7082901ae0358071015a03ae010800681cf26c404a40e388160022063c6152435004e27d80c7018a004a06fc09d04460222040c33d0676020206ec5750011035e0d780ac81a706a40044005800a0a6a068c0050449033e00282148007001400140cd800a0e22064c00512f5031e0028b3e818b001466740c3800a2fba060c005038502fe00288988177001443c40b9800a2d6205bc00517c102d60028b348163001454240ad800a2bba055c005172902a6002894e814b00144d7409f800a272204ec00512b9026e0028ad4812f00145614095800a2ac2048c00515f1023e0028b40811b0014546408b800a2a5a044c00514e5021e002884a810b00145b54083800a29a2040c005164101fe0028b7480fb001452c407b800a266a03ac005131d01ce0028a1e80e30014525406f800a278a035c00512e5019e00289f880c700144bf4061800a28a202cc005137101460028bf2803f00140318bb300a22e1c00f800500c62ecc0288b8700c202e2028c00500c62ecc341821f00c2274c6058051000a01940318bb300b22fca003c005000d018e002821f00c601ac1ee834700ca477c0c9806113a630841118c0b0bb21b9c3a6806680d700146108005043e01844e98b551816))) (q (ReplayFast.packedGroup 4 0x1994341801700f6012c81d8062804b003c003801f00020014010801d0016164c24186090566009439b87251bea065c29c80591eba006621e80c104ba0062012c01f000e164c24186090566003c002800b0f3e160c29c8df50e6a1c84003801f00020014010801d003209742ad8216801f003c005401b80fe00446ef4019a28a00441ad400d826a0062000c005000e007c0588001011a324400d4001818a0014006800101050036044800b001a037c0648d0c801b002c0468089070e02c400f800d019a256c2ad803b0906033c284888f0aca148c024400d81620e1c00f8561011a095419e80070b2616cc006825d182245147dd8483019e1c7438f872100fa14243c2874700d214f41f681930aca0ee40b0867d04b24a5402a86671c3900362d98007042e007a005c00d0016022a006c01f000e0034058808d000a006e04e85930002020c03c8041005d003600680048033164c5068263058a00e200bc443117e331a009c01301ce019c01a400d800e007c004801d0012007c00380e30052027c03c80e0801703ac004c0bf0186014405885930016002404280990f4e4c7405680f28013002c05880510186001405f801700120034099803f026a0064119822d19b223cc44680bb103500660e98da503d6034c0578cd9014e23cc2f780ad0069) (q (ReplayFast.packedGroup 3 0x1e2c3cf80150b12159400c819701b2088c014854304ea23cc31e855b126a1834066808f00c2000c2df40198efe1c84003801f00020014010801d00b2006413f402981b2088c13a81cb1ade17fc78440278016003c0128007003e000400680050042164c67c8027040600a402c891b032e00f41dc8799011e15941dd8da704e900a6003801f0b26000467c800b001a009c1018491001e00940028509111e159401482b30a264bb40ad89170a6900a619e838d0772144c46f868102b617fc33f8534804f002c0078025017e001c00f8001000a0cf400680210b2633e430482b3071a37d41dc819700b2142444785650cfa) (ReplayFast.packedGroup 2 0x48001000e007c2c980bf19f200340018023019e18240098017006a019c09680328007001c00f8001000a008400e800b001e000c008807500361e0c3be87270f36160c53e8565017224d40404003801e02fc003801f00020014010800b004a009c39a87370f42)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36632 : (runProg 6 (evenMask 217) (s36632,get4 s36632 0) p36632).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h76 h84 h90 h107 h108 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u108 (R u107 (R u76 Z2272 76) 107) 108)
  have u112 := (R u108 (R u107 (R u76 Z2275 76) 107) 108)
  have u100 := (R u108 (R u107 (R u76 Z2277 76) 107) 108)
  have u124 := (R u108 (R u107 (R u76 Z2278 76) 107) 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s36632 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4104,(R Z7749 u28 28),(R u1 Z4 1)⟩,⟨(R u7 Z725 7),(R (R Z5100 u84 84) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1640,(R (R (R Z5772 u106 106) u112 112) u124 124),Z1640,Z1640⟩,⟨Z2764,Z7029,Z2764,Z2764⟩⟩,⟨⟨(R u76 Z178 76),Z4320,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z935,(R (R (R Z5262 u22 22) u38 38) u50 50),Z935,Z935⟩,⟨(R Z1839 u44 44),Z6510,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z7183,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4571 u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1143 7),(R (R Z5395 u90 90) u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2080 u112 112) u120 120),Z6780,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨Z3503,Z7372,Z3503,Z3503⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z4966,(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R Z1393 u123 123),(R (R Z5573 u50 50) u53 53),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2463,Z6892,Z2463,Z2463⟩,⟨Z3713,Z7571,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4191 u22 22) u90 90),Z7786,(R u65 Z23 65)⟩,⟨Z773,(R (R Z5149 u84 84) u106 106),Z773,Z773⟩,⟨(R u1 Z1669 1),(R (R (R Z5848 u53 53) u112 112) u124 124),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u127 Z2869 127),Z7068,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z287,(R Z4383 u106 106),Z287,Z287⟩,⟨Z974,(R Z5313 u90 90),Z974,Z974⟩,⟨Z1951,Z6682,Z1951,Z1951⟩,⟨Z3352,Z7241,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4666 u112 112) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1182,(R Z5429 u124 124),Z1182,Z1182⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6806,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3566,Z7436,Z3566,Z3566⟩⟩,⟨⟨Z625,(R (R Z4995 u100 100) u112 112),Z625,Z625⟩,⟨(R Z1495 u125 125),(R (R Z5615 u106 106) u124 124),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u121 Z2551 121),Z6919,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3763,Z7599,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4231 u22 22) u50 50),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z817 1),(R (R Z5200 u22 22) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1735 u38 38) u50 50),Z6058,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R u57 Z2947 57),Z7102,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4442 u112 112),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1053,(R (R Z5336 u53 53) u90 90),Z1053,Z1053⟩,⟨(R u7 Z1981 7),Z6732,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3390,Z7272,Z3390,Z3390⟩⟩,⟨⟨Z460,(R (R Z4909 u84 84) u100 100),Z460,Z460⟩,⟨(R u57 Z1248 57),(R (R Z5471 u106 106) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6834,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3611,Z7467,Z3611,Z3611⟩⟩,⟨⟨Z663,(R Z5034 u124 124),Z663,Z663⟩,⟨Z1564,(R (R (R Z5668 u53 53) u100 100) u106 106),Z1564,Z1564⟩,⟨Z2642,Z6945,Z2642,Z2642⟩,⟨Z3860,(R Z7646 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z88,(R Z4283 u90 90),Z88,Z88⟩,⟨(R (R Z887 u22 22) u50 50),(R Z5227 u22 22),(R (R Z887 u22 22) u50 50),(R (R Z887 u22 22) u50 50)⟩,⟨(R Z1789 u43 43),Z6358,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7145,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4494 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1108,(R (R (R Z5361 u90 90) u100 100) u124 124),Z1108,Z1108⟩,⟨(R u71 Z2019 71),Z6751,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3451,Z7314,Z3451,Z3451⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R Z4938 u90 90),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨Z1358,(R (R Z5532 u38 38) u106 106),Z1358,Z1358⟩,⟨(R u126 Z2394 126),Z6864,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3647,Z7506,Z3647,Z3647⟩⟩,⟨⟨Z699,(R (R (R Z5069 u22 22) u53 53) u84 84),Z699,Z699⟩,⟨(R u127 Z1595 127),(R (R (R Z5715 u38 38) u106 106) u124 124),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u56 Z2672 56),(R Z6993 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨(R Z4056 u22 22),Z7705,(R Z4056 u22 22),(R Z4056 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4115 u124 124),(R Z7758 u28 28),(R u1 Z10 1)⟩,⟨(R u71 Z740 71),(R (R Z5113 u84 84) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1649,(R (R Z5781 u106 106) u124 124),Z1649,Z1649⟩,⟨(R (R Z2770 u118 118) u125 125),Z7042,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4342 u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z942,(R (R (R Z5271 u22 22) u50 50) u106 106),Z942,Z942⟩,⟨(R Z1897 u53 53),(R Z6534 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z3319,Z7197,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4583 u106 106) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5401 u90 90) u112 112) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),Z6785,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3517,Z7386,Z3517,Z3517⟩⟩,⟨⟨(R u76 Z589 76),(R Z4972 u112 112),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1461,(R (R Z5587 u38 38) u100 100),Z1461,Z1461⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6896,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3737,Z7582,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4197 u22 22),Z7803,(R u65 Z28 65)⟩,⟨(R Z780 u12 12),(R (R (R Z5155 u84 84) u106 106) u124 124),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1689 65),Z5954,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u56 Z2884 56),Z7073,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z291,(R Z4399 u50 50),Z291,Z291⟩,⟨Z982,(R Z5319 u90 90),Z982,Z982⟩,⟨Z1957,Z6713,Z1957,Z1957⟩,⟨Z3359,(R Z7250 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4679 u50 50) u53 53),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1203 u22 22),(R Z5439 u53 53),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6810,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3572,(R Z7444 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z632,(R (R Z5006 u38 38) u50 50),Z632,Z632⟩,⟨(R Z1499 u125 125),(R Z5630 u124 124),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2602,Z6925,Z2602,Z2602⟩,⟨Z3820,Z7612,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4247 u22 22) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z840 65),(R (R (R Z5204 u22 22) u53 53) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1760 u100 100) u106 106),Z6162,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u121 Z2953 121),Z7121,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4463 u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1062,(R (R Z5342 u90 90) u106 106),Z1062,Z1062⟩,⟨(R u7 Z1990 7),(R Z6738 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3422,Z7278,Z3422,Z3422⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4915 u50 50) u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1276 121),(R Z5489 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2330,(R Z6841 u28 28),Z2330,Z2330⟩,⟨Z3616,Z7473,Z3616,Z3616⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5040 u112 112) u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1578 u63 63),(R Z5682 u100 100),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2649,Z6964,Z2649,Z2649⟩,⟨Z3864,Z7667,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4291 u50 50) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5233 u22 22) u124 124),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u107 Z1808 107),Z6398,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u126 Z3205 126),Z7153,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4515 u38 38) u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1119,(R (R (R Z5367 u38 38) u50 50) u90 90),Z1119,Z1119⟩,⟨Z2030,Z6756,Z2030,Z2030⟩,⟨Z3458,Z7337,Z3458,Z3458⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4942 u90 90) u106 106),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1365 u28 28),(R (R Z5538 u38 38) u53 53),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2405,Z6873,Z2405,Z2405⟩,⟨Z3658,Z7520,Z3658,Z3658⟩⟩,⟨⟨Z703,(R (R Z5075 u84 84) u90 90),Z703,Z703⟩,⟨Z1606,(R (R (R Z5732 u38 38) u50 50) u112 112),Z1606,Z1606⟩,⟨(R u56 Z2683 56),(R Z6999 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z4066,Z7716,Z4066,Z4066⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4136 u84 84),Z7769,(R u1 Z15 1)⟩,⟨(R u71 Z748 71),(R (R (R Z5128 u84 84) u100 100) u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1654,(R (R Z5819 u53 53) u112 112),Z1654,Z1654⟩,⟨(R u56 Z2832 56),Z7054,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4352,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z961,(R (R Z5288 u22 22) u53 53),Z961,Z961⟩,⟨Z1903,Z6578,Z1903,Z1903⟩,⟨Z3327,Z7210,Z3327,Z3327⟩⟩,⟨⟨(R u71 Z369 71),(R Z4635 u53 53),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1163 71),(R (R Z5408 u53 53) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6790,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3524,(R Z7413 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u76 Z593 76),(R Z4981 u106 106),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5602 u38 38) u50 50),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2535 121),Z6901,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3752,(R Z7589 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4206 u22 22) u100 100),Z7834,(R u65 Z32 65)⟩,⟨(R u76 Z790 76),(R (R (R Z5181 u50 50) u84 84) u124 124),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1698 65),Z5986,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 (R u54 Z2891 54) 56),Z7077,(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩⟩,⟨⟨Z295,(R Z4416 u124 124),Z295,Z295⟩,⟨(R Z992 u28 28),(R (R Z5325 u90 90) u124 124),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1965,Z6718,Z1965,Z1965⟩,⟨Z3376,(R Z7255 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z436,(R Z4695 u53 53),Z436,Z436⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5458 u38 38) u50 50),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u107 Z2230 107),Z6816,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3589,(R Z7451 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z647,(R Z5013 u106 106),Z647,Z647⟩,⟨(R u126 Z1541 126),(R Z5645 u124 124),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2612 u118 118),Z6933,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3830,Z7620,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4258 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z849 65),(R (R Z5212 u22 22) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1764 u100 100) u106 106),Z6206,(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z7128 u28 28),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4473 u100 100) u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1072,(R Z5347 u90 90),Z1072,Z1072⟩,⟨(R u7 Z1996 7),Z6742,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3428,Z7293,Z3428,Z3428⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R (R Z4921 u22 22) u90 90),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R Z1282 u90 90),(R (R Z5497 u50 50) u124 124),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2339,(R Z6846 u28 28),Z2339,Z2339⟩,⟨Z3620,Z7481,Z3620,Z3620⟩⟩,⟨⟨Z684,(R Z5049 u124 124),Z684,Z684⟩,⟨(R u127 Z1583 127),(R (R (R Z5689 u53 53) u100 100) u112 112),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2658,(R Z6982 u28 28),Z2658,Z2658⟩,⟨Z3881,Z7676,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4298 u53 53) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z917,(R (R Z5243 u22 22) u53 53),Z917,Z917⟩,⟨Z1822,Z6430,Z1822,Z1822⟩,⟨(R u127 Z3245 127),Z7161,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4532 u38 38) u50 50),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1127 u118 118),(R (R Z5374 u90 90) u106 106),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u56 Z2047 56),Z6762,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3472,(R Z7355 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z4948 u53 53) u90 90),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1375,(R (R Z5545 u50 50) u106 106),Z1375,Z1375⟩,⟨(R (R Z2427 u43 43) u63 63),Z6884,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3670,(R Z7529 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5081 u84 84) u90 90) u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5745 u38 38) u124 124),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R (R Z2713 u100 100) u120 120) u124 124),Z7011,(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R (R Z2713 u100 100) u120 120) u124 124)⟩,⟨(R Z4074 u100 100),(R Z7735 u28 28),(R Z4074 u100 100),(R Z4074 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4168 u50 50) u84 84),Z7777,(R u65 Z19 65)⟩,⟨Z758,(R (R (R Z5136 u84 84) u100 100) u124 124),Z758,Z758⟩,⟨Z1658,(R Z5830 u124 124),Z1658,Z1658⟩,⟨Z2864,Z7059,Z2864,Z2864⟩⟩,⟨⟨(R Z268 u22 22),(R Z4364 u124 124),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z968 u84 84),(R (R (R Z5299 u22 22) u50 50) u53 53),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1914,Z6622,Z1914,Z1914⟩,⟨Z3337,Z7222,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4652 u50 50) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1171 71),(R Z5421 u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6795,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3548,Z7427,Z3548,Z3548⟩⟩,⟨⟨Z615,(R Z4987 u53 53),Z615,Z615⟩,⟨Z1484,(R (R Z5610 u106 106) u112 112),Z1484,Z1484⟩,⟨(R u121 Z2544 121),Z6911,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3758,(R Z7594 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4216 u22 22) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u76 Z801 76),(R (R Z5194 u22 22) u90 90),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u65 Z1704 65),Z6010,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2940 57),Z7090,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4430 u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z5332 u90 90),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R Z1974 u118 118),Z6724,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3384,Z7265,Z3384,Z3384⟩⟩,⟨⟨Z450,(R (R Z4715 u53 53) u124 124),Z450,Z450⟩,⟨Z1235,(R (R Z5466 u106 106) u112 112),Z1235,Z1235⟩,⟨Z2310,(R Z6829 u28 28),Z2310,Z2310⟩,⟨Z3596,Z7456,Z3596,Z3596⟩⟩,⟨⟨Z652,(R (R Z5019 u106 106) u124 124),Z652,Z652⟩,⟨Z1553,(R (R (R Z5661 u38 38) u100 100) u124 124),Z1553,Z1553⟩,⟨Z2623,Z6937,Z2623,Z2623⟩,⟨Z3841,Z7626,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4266 u90 90) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z856 65),(R (R Z5220 u22 22) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1771,Z6322,Z1771,Z1771⟩,⟨(R u57 Z3033 57),(R Z7132 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4489 u50 50) u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1103,(R (R Z5355 u90 90) u100 100),Z1103,Z1103⟩,⟨(R u71 Z2012 71),Z6747,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3445,Z7298,Z3445,Z3445⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4931 u22 22) u50 50),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5519 u124 124),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2346 u125 125),Z6856,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3639,Z7494,Z3639,Z3639⟩⟩,⟨⟨Z692,(R (R (R Z5061 u22 22) u84 84) u100 100),Z692,Z692⟩,⟨(R u127 Z1589 127),(R (R (R Z5703 u53 53) u100 100) u124 124),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2664 u123 123),Z6986,(R Z2664 u123 123),(R Z2664 u123 123)⟩,⟨(R Z3947 u112 112),(R Z7692 u28 28),(R Z3947 u112 112),(R Z3947 u112 112)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4308 u90 90) u124 124),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z924,(R (R (R Z5252 u22 22) u50 50) u100 100),Z924,Z924⟩,⟨Z1830,(R Z6494 u28 28),Z1830,Z1830⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),Z7173,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4547 u38 38) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5380 u90 90) u106 106) u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2052 u38 38),Z6772,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3491,(R Z7360 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z4960 u50 50),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R Z1389 u123 123),(R Z5560 u50 50),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u127 Z2441 127),Z6888,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3696,Z7546,Z3696,Z3696⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5086 u84 84) u90 90) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1635,(R (R Z5766 u106 106) u124 124),Z1635,Z1635⟩,⟨(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124),Z7021,(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124)⟩,⟨Z4092,(R Z7742 u28 28),Z4092,Z4092⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4107 u53 53),(R Z7752 u28 28),(R u1 Z5 1)⟩,⟨(R u71 Z733 71),(R Z5102 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1642,(R (R Z5774 u50 50) u106 106),Z1642,Z1642⟩,⟨(R (R Z2766 u118 118) u125 125),Z7030,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z4322 u100 100),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z938,(R (R (R Z5264 u22 22) u38 38) u53 53),Z938,Z938⟩,⟨Z1871,Z6514,Z1871,Z1871⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7191,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4575 u53 53) u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5397 u50 50) u90 90) u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z6782,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨Z3505,Z7377,Z3505,Z3505⟩⟩,⟨⟨(R u76 Z586 76),(R Z4968 u38 38),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u76 Z1426 76),(R (R Z5575 u50 50) u124 124),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6893,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3715,Z7572,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4192 u22 22) u90 90),Z7798,(R u65 Z25 65)⟩,⟨Z774,(R (R (R Z5150 u84 84) u106 106) u112 112),Z774,Z774⟩,⟨(R u1 Z1672 1),(R (R Z5855 u50 50) u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2874 u120 120),Z7069,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z288,(R Z4384 u106 106),Z288,Z288⟩,⟨Z976,(R Z5314 u90 90),Z976,Z976⟩,⟨Z1952,Z6686,Z1952,Z1952⟩,⟨Z3353,Z7242,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4667 u112 112) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1187,(R Z5433 u106 106),Z1187,Z1187⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6807,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3568,Z7437,Z3568,Z3568⟩⟩,⟨⟨Z628,(R (R Z4996 u50 50) u100 100),Z628,Z628⟩,⟨(R Z1496 u125 125),(R Z5625 u112 112),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2589,Z6920,Z2589,Z2589⟩,⟨Z3764,Z7605,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4235 u22 22),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z821 1),(R (R (R Z5201 u22 22) u90 90) u112 112),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1744,Z6074,Z1744,Z1744⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7112,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4447 u50 50),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1054,(R (R Z5338 u90 90) u124 124),Z1054,Z1054⟩,⟨(R u7 Z1984 7),Z6733,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3412,Z7273,Z3412,Z3412⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4911 u84 84) u106 106),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u57 Z1253 57),(R Z5481 u112 112),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6837,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3613,Z7468,Z3613,Z3613⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5036 u50 50) u112 112),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1565,(R (R (R Z5670 u100 100) u106 106) u124 124),Z1565,Z1565⟩,⟨Z2643,Z6953,Z2643,Z2643⟩,⟨Z3861,(R Z7650 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4284 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z897,(R (R Z5228 u22 22) u112 112),Z897,Z897⟩,⟨(R Z1790 u43 43),Z6374,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u126 Z3200 126),Z7147,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4498 u53 53) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1110,(R (R (R Z5363 u38 38) u90 90) u106 106),Z1110,Z1110⟩,⟨(R u71 Z2021 71),Z6752,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3452,(R Z7322 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z531,(R Z4939 u90 90),Z531,Z531⟩,⟨Z1361,(R Z5534 u38 38),Z1361,Z1361⟩,⟨(R (R Z2396 u106 106) u112 112),Z6867,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3649,(R Z7512 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z700,(R (R (R Z5071 u22 22) u84 84) u124 124),Z700,Z700⟩,⟨(R u127 Z1597 127),(R (R Z5726 u38 38) u50 50),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u56 Z2673 56),(R Z6994 u28 28),(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨(R Z4057 u90 90),Z7707,(R Z4057 u90 90),(R Z4057 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4116 u124 124),(R Z7760 u28 28),(R u1 Z12 1)⟩,⟨(R u71 Z742 71),(R (R Z5117 u84 84) u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1650,(R (R (R Z5784 u53 53) u106 106) u124 124),Z1650,Z1650⟩,⟨(R Z2771 u125 125),Z7046,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4347 u50 50),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z943,(R (R (R Z5273 u22 22) u53 53) u106 106),Z943,Z943⟩,⟨Z1899,(R Z6546 u28 28),Z1899,Z1899⟩,⟨Z3321,Z7200,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z366 71),(R Z4622 u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1151,(R (R Z5403 u50 50) u90 90),Z1151,Z1151⟩,⟨(R u57 Z2091 57),Z6786,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3519,Z7404,Z3519,Z3519⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z4973 u50 50),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1464,(R (R Z5588 u100 100) u106 106),Z1464,Z1464⟩,⟨Z2507,Z6898,Z2507,Z2507⟩,⟨Z3739,Z7583,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4199 u22 22),Z7810,(R u65 Z29 65)⟩,⟨(R Z783 u12 12),(R (R Z5165 u84 84) u112 112),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1692 65),Z5962,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 Z2885 56),Z7074,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z292,Z4403,Z292,Z292⟩,⟨Z983,(R (R Z5320 u90 90) u112 112),Z983,Z983⟩,⟨Z1959,Z6714,Z1959,Z1959⟩,⟨Z3372,(R Z7251 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4680 u50 50) u53 53),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1210,(R Z5446 u100 100),Z1210,Z1210⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6811,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3574,(R Z7446 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z635,(R Z5007 u38 38),Z635,Z635⟩,⟨(R u126 Z1530 126),(R (R Z5634 u53 53) u112 112),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2607 u118 118),Z6926,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3823,Z7613,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4248 u22 22) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z843 65),(R (R (R Z5206 u22 22) u90 90) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1761 u100 100),Z6190,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 Z2961 121),Z7122,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4464 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1064,(R Z5344 u90 90),Z1064,Z1064⟩,⟨(R u7 Z1992 7),Z6739,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3424,Z7284,Z3424,Z3424⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4916 u84 84),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u121 Z1277 121),(R (R Z5490 u53 53) u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2332,(R Z6842 u28 28),Z2332,Z2332⟩,⟨Z3617,Z7474,Z3617,Z3617⟩⟩,⟨⟨Z679,(R Z5042 u50 50),Z679,Z679⟩,⟨Z1580,(R (R Z5683 u53 53) u100 100),Z1580,Z1580⟩,⟨Z2651,Z6965,Z2651,Z2651⟩,⟨Z3866,Z7668,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4295 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z913 u84 84),(R (R Z5237 u22 22) u106 106),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1814 u100 100),Z6406,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u126 Z3206 126),Z7156,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z334,(R Z4523 u38 38),Z334,Z334⟩,⟨(R Z1124 u118 118),(R (R Z5368 u38 38) u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2035,Z6757,Z2035,Z2035⟩,⟨Z3469,Z7346,Z3469,Z3469⟩⟩,⟨⟨(R u76 Z574 76),(R Z4944 u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1369,(R (R Z5540 u38 38) u124 124),Z1369,Z1369⟩,⟨(R Z2423 u43 43),Z6875,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3661,(R Z7524 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z704,(R (R (R Z5076 u84 84) u90 90) u100 100),Z704,Z704⟩,⟨Z1614,(R (R (R Z5736 u38 38) u112 112) u124 124),Z1614,Z1614⟩,⟨(R u56 Z2684 56),Z7003,(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z4067,Z7725,Z4067,Z4067⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4142 u84 84) u100 100),Z7770,(R u1 Z16 1)⟩,⟨(R u71 Z749 71),(R (R (R Z5132 u50 50) u84 84) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1655,(R (R Z5821 u112 112) u124 124),Z1655,Z1655⟩,⟨(R (R Z2851 u53 53) u63 63),Z7055,(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4355 u53 53),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z964 u84 84),(R (R Z5290 u22 22) u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1905,Z6594,Z1905,Z1905⟩,⟨Z3328,(R Z7217 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z370 71),(R Z4643 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1165 71),(R (R Z5410 u90 90) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6791,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3543,Z7416,Z3543,Z3543⟩⟩,⟨⟨Z599,Z4983,Z599,Z599⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5604 u38 38) u53 53),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2538 121),Z6902,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3754,(R Z7590 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4211 u22 22) u38 38),Z7848,(R u65 Z33 65)⟩,⟨(R u76 Z795 76),(R (R Z5185 u84 84) u124 124),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1700 65),Z5998,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 (R u54 Z2894 54) 56),Z7081,(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩⟩,⟨⟨Z296,(R Z4422 u100 100),Z296,Z296⟩,⟨Z1023,(R Z5327 u90 90),Z1023,Z1023⟩,⟨Z1968,Z6720,Z1968,Z1968⟩,⟨Z3378,(R Z7256 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z440,(R Z4696 u53 53),Z440,Z440⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5460 u38 38) u53 53),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u107 Z2233 107),Z6822,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3591,Z7453,Z3591,Z3591⟩⟩,⟨⟨Z649,(R (R Z5014 u106 106) u112 112),Z649,Z649⟩,⟨(R u126 Z1542 126),(R (R Z5648 u53 53) u124 124),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2613,Z6934,Z2613,Z2613⟩,⟨Z3833,Z7621,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4259 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z851 65),(R Z5214 u22 22),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,Z6226,Z1765,Z1765⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7129 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4474 u100 100) u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1073,(R (R Z5348 u53 53) u90 90),Z1073,Z1073⟩,⟨(R u7 Z1997 7),Z6743,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3430,Z7294,Z3430,Z3430⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z4922 u22 22),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨Z1296,(R Z5501 u124 124),Z1296,Z1296⟩,⟨(R Z2342 u125 125),(R Z6847 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3632,Z7482,Z3632,Z3632⟩⟩,⟨⟨Z686,(R (R Z5052 u53 53) u124 124),Z686,Z686⟩,⟨Z1585,(R (R Z5693 u50 50) u100 100),Z1585,Z1585⟩,⟨(R Z2660 u123 123),Z6983,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨(R Z3903 u84 84),Z7677,(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4299 u53 53) u90 90),Z141,Z141⟩,⟨Z918,(R (R Z5245 u22 22) u124 124),Z918,Z918⟩,⟨Z1824,Z6442,Z1824,Z1824⟩,⟨(R u127 Z3246 127),Z7162,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4535 u38 38),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1128 u118 118),(R (R (R Z5375 u90 90) u106 106) u112 112),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2048,Z6764,Z2048,Z2048⟩,⟨Z3475,(R Z7356 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z4950 u90 90) u124 124),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1378,(R (R Z5547 u53 53) u106 106),Z1378,Z1378⟩,⟨(R u107 Z2438 107),Z6885,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3689,Z7532,Z3689,Z3689⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5082 u50 50) u84 84) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5748 u38 38) u53 53) u124 124),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),Z7015,(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩,⟨(R Z4079 u38 38),(R Z7736 u28 28),(R Z4079 u38 38),(R Z4079 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4172 u84 84),Z7780,(R u65 Z20 65)⟩,⟨Z761,(R (R (R Z5142 u38 38) u50 50) u84 84),Z761,Z761⟩,⟨Z1659,(R (R Z5833 u53 53) u124 124),Z1659,Z1659⟩,⟨(R u127 Z2865 127),Z7061,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R Z269 u38 38),Z4371,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z969,(R (R (R Z5301 u22 22) u50 50) u124 124),Z969,Z969⟩,⟨Z1919,Z6634,Z1919,Z1919⟩,⟨Z3339,Z7232,Z3339,Z3339⟩⟩,⟨⟨(R u1 Z392 1),(R Z4654 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1172 71),Z5423,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6796 u28 28),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3550,Z7428,Z3550,Z3550⟩⟩,⟨⟨Z620,(R Z4989 u124 124),Z620,Z620⟩,⟨Z1485,(R (R Z5611 u50 50) u106 106),Z1485,Z1485⟩,⟨(R u121 Z2547 121),Z6912,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3759,(R Z7595 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4223 u22 22),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z808 u112 112),(R (R Z5195 u22 22) u90 90),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1706,Z6022,Z1706,Z1706⟩,⟨(R u57 Z2941 57),(R Z7097 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4431 u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1047 u22 22) u53 53),(R (R Z5333 u90 90) u112 112),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R Z1975 u118 118),Z6725,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3385,Z7266,Z3385,Z3385⟩⟩,⟨⟨Z457,(R (R Z4716 u53 53) u124 124),Z457,Z457⟩,⟨(R u57 Z1239 57),(R (R Z5467 u50 50) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2313,Z6831,Z2313,Z2313⟩,⟨Z3608,Z7461,Z3608,Z3608⟩⟩,⟨⟨Z653,(R Z5029 u112 112),Z653,Z653⟩,⟨Z1554,(R (R Z5664 u100 100) u106 106),Z1554,Z1554⟩,⟨Z2632,Z6939,Z2632,Z2632⟩,⟨Z3854,Z7636,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4271 u38 38) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z859,(R (R Z5223 u22 22) u100 100),Z859,Z859⟩,⟨Z1777,Z6326,Z1777,Z1777⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z7135 u28 28),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4490 u50 50) u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1104,(R (R (R Z5356 u90 90) u100 100) u112 112),Z1104,Z1104⟩,⟨(R u71 Z2013 71),Z6748,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3446,Z7300,Z3446,Z3446⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R (R Z4933 u22 22) u53 53),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5525 u100 100) u112 112),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2347 u125 125),Z6858,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3642,Z7495,Z3642,Z3642⟩⟩,⟨⟨Z693,(R (R (R Z5062 u22 22) u38 38) u84 84),Z693,Z693⟩,⟨Z1591,(R (R (R Z5710 u38 38) u106 106) u112 112),Z1591,Z1591⟩,⟨(R Z2665 u123 123),Z6987,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3955,(R Z7695 u28 28),Z3955,Z3955⟩⟩⟩,⟨⟨⟨Z164,Z4315,Z164,Z164⟩,⟨Z926,(R (R (R Z5256 u22 22) u100 100) u124 124),Z926,Z926⟩,⟨Z1831,Z6498,Z1831,Z1831⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),(R Z7178 u28 28),(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4562 u106 106) u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1137 7),(R (R Z5390 u90 90) u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z6773,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨Z3498,Z7364,Z3498,Z3498⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z4961,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R Z1390 u123 123),(R Z5564 u124 124),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u127 Z2443 127),Z6889,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3707,Z7547,Z3707,Z3707⟩⟩,⟨⟨(R u7 Z720 7),(R Z5089 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1637,(R (R (R Z5768 u50 50) u106 106) u112 112),Z1637,Z1637⟩,⟨Z2757,Z7022,Z2757,Z2757⟩,⟨(R Z4094 u112 112),(R Z7743 u28 28),(R Z4094 u112 112),(R Z4094 u112 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4108 u53 53),(R Z7754 u28 28),(R u1 Z6 1)⟩,⟨(R u71 Z736 71),(R (R Z5105 u84 84) u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1643,(R (R (R Z5775 u50 50) u53 53) u106 106),Z1643,Z1643⟩,⟨(R (R Z2767 u118 118) u125 125),Z7037,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z194,Z4339,Z194,Z194⟩,⟨Z940,(R (R (R Z5266 u22 22) u38 38) u124 124),Z940,Z940⟩,⟨(R (R Z1894 u38 38) u53 53),Z6526,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨Z3317,Z7195,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4576 u53 53) u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1146 7),(R (R Z5398 u90 90) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R Z6783 u28 28),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨Z3506,Z7378,Z3506,Z3506⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z4969 u106 106),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R Z5579 u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6894,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3733,(R Z7578 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4195 u22 22),Z7800,(R u65 Z26 65)⟩,⟨Z778,(R (R (R Z5151 u50 50) u84 84) u106 106),Z778,Z778⟩,⟨(R u1 Z1674 1),(R (R (R Z5858 u50 50) u53 53) u124 124),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u56 (R u54 Z2881 54) 56),Z7070,(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩⟩,⟨⟨Z289,Z4391,Z289,Z289⟩,⟨Z977,(R (R Z5316 u38 38) u90 90),Z977,Z977⟩,⟨Z1954,Z6702,Z1954,Z1954⟩,⟨Z3355,Z7243,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z422 65),(R Z4675 u50 50),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u56 Z1191 56),(R Z5437 u50 50),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z6808 u28 28),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3569,Z7438,Z3569,Z3569⟩⟩,⟨⟨Z629,(R (R Z4998 u53 53) u100 100),Z629,Z629⟩,⟨(R Z1497 u125 125),(R Z5626 u50 50),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2590,(R Z6922 u28 28),Z2590,Z2590⟩,⟨Z3787,Z7606,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4239 u22 22) u53 53),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z823 1),(R (R (R Z5202 u22 22) u50 50) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1757,Z6094,Z1757,Z1757⟩,⟨(R u121 Z2951 121),Z7119,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4451,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1056,(R (R Z5340 u90 90) u100 100),Z1056,Z1056⟩,⟨(R u7 Z1986 7),Z6735,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3413,Z7276,Z3413,Z3413⟩⟩,⟨⟨(R Z462 u12 12),(R Z4913 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u57 Z1254 57),(R Z5482 u50 50),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2323,(R Z6839 u28 28),Z2323,Z2323⟩,⟨Z3614,Z7469,Z3614,Z3614⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5037 u112 112),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1574,(R (R Z5680 u100 100) u112 112),Z1574,Z1574⟩,⟨Z2645,Z6954,Z2645,Z2645⟩,⟨Z3862,Z7654,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4286 u90 90) u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z909,(R (R Z5229 u22 22) u50 50),Z909,Z909⟩,⟨(R Z1791 u43 43),Z6382,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u126 Z3202 126),Z7151,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4506 u100 100) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1113,(R (R Z5365 u38 38) u90 90),Z1113,Z1113⟩,⟨(R u71 Z2022 71),Z6753,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3454,Z7325,Z3454,Z3454⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4940 u90 90) u100 100),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1363 u28 28),(R (R Z5535 u38 38) u112 112),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2401,Z6869,Z2401,Z2401⟩,⟨Z3651,Z7515,Z3651,Z3651⟩⟩,⟨⟨Z701,(R (R Z5073 u84 84) u90 90),Z701,Z701⟩,⟨(R u127 Z1598 127),(R (R Z5728 u38 38) u53 53),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2674,(R Z6995 u28 28),Z2674,Z2674⟩,⟨(R Z4059 u90 90),Z7712,(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4128 u84 84) u90 90),(R Z7761 u28 28),(R u1 Z13 1)⟩,⟨(R u71 Z745 71),(R Z5122 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1652,(R (R Z5817 u50 50) u112 112),Z1652,Z1652⟩,⟨Z2825,Z7047,Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4348 u50 50),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z954,(R (R (R Z5275 u22 22) u106 106) u124 124),Z954,Z954⟩,⟨Z1900,(R Z6550 u28 28),Z1900,Z1900⟩,⟨Z3322,Z7208,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z367 71),(R Z4627 u50 50),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5404 u50 50) u53 53) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2100 57),Z6787,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3521,Z7405,Z3521,Z3521⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z4975 u53 53),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5592 u50 50) u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2521 57),Z6899,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3741,Z7586,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4200 u22 22),Z7825,(R u65 Z30 65)⟩,⟨(R u76 Z785 76),(R (R Z5170 u84 84) u124 124),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1694 65),Z5974,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u56 Z2888 56),Z7075,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z293,(R Z4408 u53 53),Z293,Z293⟩,⟨Z986,(R (R Z5321 u50 50) u90 90),Z986,Z986⟩,⟨Z1961,Z6715,Z1961,Z1961⟩,⟨Z3373,(R Z7252 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4687 u50 50) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1222,(R (R Z5448 u50 50) u100 100),Z1222,Z1222⟩,⟨(R u107 Z2226 107),Z6812,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3575,(R Z7447 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z644,(R (R Z5008 u38 38) u53 53),Z644,Z644⟩,⟨(R u126 Z1535 126),(R (R Z5639 u50 50) u53 53),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2608 u118 118),Z6927,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3824,Z7616,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4255 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z845 65),(R Z5208 u22 22),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z6194 u28 28),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u121 Z2962 121),Z7123,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4470 u38 38) u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1067,(R (R Z5345 u90 90) u112 112),Z1067,Z1067⟩,⟨(R u7 Z1993 7),Z6740,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3425,Z7285,Z3425,Z3425⟩⟩,⟨⟨Z493,(R (R Z4917 u53 53) u84 84),Z493,Z493⟩,⟨(R u121 Z1279 121),(R Z5494 u50 50),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2334,(R Z6843 u28 28),Z2334,Z2334⟩,⟨Z3618,Z7476,Z3618,Z3618⟩⟩,⟨⟨Z680,(R (R Z5043 u50 50) u53 53),Z680,Z680⟩,⟨Z1581,(R (R Z5685 u100 100) u124 124),Z1581,Z1581⟩,⟨Z2652,Z6966,Z2652,Z2652⟩,⟨Z3868,Z7673,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4296 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5239 u22 22),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1819,(R Z6410 u28 28),Z1819,Z1819⟩,⟨(R u126 Z3209 126),Z7157,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4530 u38 38) u50 50),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1125 u118 118),(R (R (R Z5369 u38 38) u53 53) u90 90),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u56 Z2036 56),Z6758,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3470,Z7347,Z3470,Z3470⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4945 u90 90) u112 112),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1372,(R Z5543 u106 106),Z1372,Z1372⟩,⟨(R Z2425 u63 63),Z6876,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3663,(R Z7525 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z705,(R (R (R Z5077 u38 38) u84 84) u90 90),Z705,Z705⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5739 u38 38) u50 50) u53 53),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2685 56),Z7009,(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z4068,Z7732,Z4068,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4146 u38 38) u84 84),Z7771,(R u1 Z17 1)⟩,⟨(R u71 Z751 71),(R (R Z5133 u84 84) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1656,(R (R Z5824 u50 50) u53 53),Z1656,Z1656⟩,⟨(R u127 Z2862 127),Z7056,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4356 u53 53),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z966 u84 84),(R (R (R Z5292 u22 22) u50 50) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1909,Z6602,Z1909,Z1909⟩,⟨Z3333,Z7220,Z3333,Z3333⟩⟩,⟨⟨Z386,(R Z4644 u124 124),Z386,Z386⟩,⟨(R u71 Z1167 71),(R (R (R Z5413 u53 53) u90 90) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2126 121),Z6792,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3545,Z7417,Z3545,Z3545⟩⟩,⟨⟨Z602,(R Z4985 u50 50),Z602,Z602⟩,⟨Z1475,(R (R Z5606 u38 38) u124 124),Z1475,Z1475⟩,⟨(R u121 Z2541 121),Z6906,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3756,(R Z7591 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4212 u22 22) u38 38),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u76 Z796 76),(R (R (R Z5188 u53 53) u84 84) u124 124),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u65 Z1701 65),Z6002,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u56 Z2897 56),Z7088,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z298,(R Z4427 u38 38),Z298,Z298⟩,⟨Z1034,(R (R Z5329 u38 38) u90 90),Z1034,Z1034⟩,⟨(R Z1971 u118 118),(R Z6721 u28 28),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z3380,Z7259,Z3380,Z3380⟩⟩,⟨⟨Z446,(R Z4703 u124 124),Z446,Z446⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5462 u38 38) u124 124),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R u107 Z2241 107) u123 123),Z6823,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3593,Z7454,Z3593,Z3593⟩⟩,⟨⟨Z650,(R (R Z5015 u50 50) u106 106),Z650,Z650⟩,⟨(R u126 Z1546 126),(R (R Z5655 u38 38) u100 100),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2619,Z6935,Z2619,Z2619⟩,⟨Z3835,Z7622,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4260 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z853 65),(R Z5217 u22 22),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1766,Z6266,Z1766,Z1766⟩,⟨(R u57 Z3020 57),(R Z7130 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4475 u100 100) u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1074,(R (R Z5350 u90 90) u124 124),Z1074,Z1074⟩,⟨(R u71 Z2007 71),Z6745,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3441,Z7295,Z3441,Z3441⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z4923 u22 22),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5504 u53 53) u124 124),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2344 u125 125),Z6850,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3633,Z7490,Z3633,Z3633⟩⟩,⟨⟨Z687,(R (R (R Z5057 u22 22) u84 84) u90 90),Z687,Z687⟩,⟨(R u127 Z1586 127),(R (R (R Z5694 u50 50) u53 53) u100 100),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2661 u123 123),Z6984,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3923,(R Z7690 u28 28),Z3923,Z3923⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4300 u53 53) u90 90),Z160,Z160⟩,⟨Z919,(R (R (R Z5248 u22 22) u100 100) u106 106),Z919,Z919⟩,⟨Z1825,Z6450,Z1825,Z1825⟩,⟨(R u127 Z3247 127),Z7165,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4539 u38 38) u53 53),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1129,(R (R (R Z5376 u50 50) u90 90) u106 106),Z1129,Z1129⟩,⟨(R u56 Z2049 56),Z6766,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3488,(R Z7357 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z4952,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1381,(R (R Z5549 u106 106) u124 124),Z1381,Z1381⟩,⟨(R u127 (R u107 Z2439 107) 127),Z6886,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3690,Z7533,Z3690,Z3690⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5083 u84 84) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1633,(R (R Z5761 u106 106) u112 112),Z1633,Z1633⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z7016,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,⟨(R Z4082 u106 106),(R Z7739 u28 28),(R Z4082 u106 106),(R Z4082 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4176 u53 53) u84 84),Z7782,(R u65 Z21 65)⟩,⟨Z762,(R (R (R Z5144 u38 38) u53 53) u84 84),Z762,Z762⟩,⟨(R u1 Z1663 1),(R (R (R Z5841 u50 50) u112 112) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u127 Z2866 127),Z7062,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4374 u100 100),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z971,(R (R Z5305 u22 22) u124 124),Z971,Z971⟩,⟨Z1920,Z6646,Z1920,Z1920⟩,⟨Z3341,Z7239,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z398 1),(R Z4655 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1174 71),(R Z5424 u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6800,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3563,(R Z7434 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z621,(R (R Z4992 u100 100) u106 106),Z621,Z621⟩,⟨Z1487,(R Z5612 u106 106),Z1487,Z1487⟩,⟨(R u121 Z2548 121),Z6916,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3760,(R Z7596 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4224 u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z811,(R (R (R Z5197 u22 22) u38 38) u90 90),Z811,Z811⟩,⟨Z1712,Z6026,Z1712,Z1712⟩,⟨(R u57 Z2945 57),Z7100,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4432 u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1049 u53 53),(R (R Z5334 u50 50) u90 90),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1976 u118 118),Z6726,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3386,Z7267,Z3386,Z3386⟩⟩,⟨⟨Z458,(R (R Z4905 u84 84) u90 90),Z458,Z458⟩,⟨(R u57 Z1242 57),(R Z5468 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6832,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3609,Z7463,Z3609,Z3609⟩⟩,⟨⟨Z654,(R Z5030 u50 50),Z654,Z654⟩,⟨Z1555,(R (R (R Z5665 u100 100) u106 106) u112 112),Z1555,Z1555⟩,⟨Z2634,Z6940,Z2634,Z2634⟩,⟨Z3858,Z7637,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4275 u90 90) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z864,(R (R Z5224 u22 22) u38 38),Z864,Z864⟩,⟨(R Z1787 u43 43),Z6342,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7138,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4491 u50 50) u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1105,(R (R (R Z5357 u50 50) u90 90) u100 100),Z1105,Z1105⟩,⟨(R u71 Z2016 71),Z6749,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3447,Z7301,Z3447,Z3447⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4935 u22 22) u124 124),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1341,(R (R Z5526 u50 50) u100 100),Z1341,Z1341⟩,⟨(R u126 Z2382 126),Z6861,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3644,Z7496,Z3644,Z3644⟩⟩,⟨⟨Z695,(R (R (R Z5063 u22 22) u84 84) u106 106),Z695,Z695⟩,⟨(R u127 Z1592 127),(R (R (R Z5711 u38 38) u50 50) u106 106),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2666,Z6990,Z2666,Z2666⟩,⟨(R Z4052 u84 84),Z7698,(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4316,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z928,(R (R (R Z5258 u22 22) u38 38) u106 106),Z928,Z928⟩,⟨Z1834,Z6502,Z1834,Z1834⟩,⟨(R u127 (R (R Z3260 u123 123) u125 125) 127),Z7181,(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4564 u106 106) u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1139 7),(R (R Z5391 u50 50) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2078 u100 100) u112 112),Z6774,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨Z3500,Z7370,Z3500,Z3500⟩⟩,⟨⟨(R u76 Z583 76),(R Z4962 u53 53),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1391 u123 123),(R (R Z5566 u50 50) u112 112),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u127 (R u107 Z2444 107) 127),Z6890,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,⟨Z3708,Z7552,Z3708,Z3708⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5095 u84 84) u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1638,(R (R Z5769 u106 106) u112 112),Z1638,Z1638⟩,⟨Z2758,Z7024,Z2758,Z2758⟩,⟨(R Z4097 u50 50),(R Z7746 u28 28),(R Z4097 u50 50),(R Z4097 u50 50)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4114 u124 124),(R Z7757 u28 28),(R u1 Z7 1)⟩,⟨(R u71 Z739 71),(R Z5107 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1646,(R (R (R Z5777 u50 50) u106 106) u124 124),Z1646,Z1646⟩,⟨(R (R Z2769 u118 118) u125 125),Z7038,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4340,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z941,(R (R (R Z5270 u22 22) u106 106) u112 112),Z941,Z941⟩,⟨(R (R Z1895 u38 38) u53 53),Z6530,(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨Z3318,Z7196,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4581 u106 106) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5399 u53 53) u90 90) u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,Z6784,Z2083,Z2083⟩,⟨Z3512,Z7383,Z3512,Z3512⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z4971,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1447,(R (R Z5582 u53 53) u124 124),Z1447,Z1447⟩,⟨(R (R Z2478 u46 46) u64 64),Z6895,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3735,Z7581,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4196 u22 22),Z7801,(R u65 Z27 65)⟩,⟨(R Z779 u12 12),(R (R (R Z5153 u53 53) u84 84) u106 106),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u1 Z1675 1),(R (R Z5864 u53 53) u124 124),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u56 (R u54 Z2882 54) 56),(R Z7072 u28 28),(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩⟩,⟨⟨Z290,Z4392,Z290,Z290⟩,⟨Z980,(R (R Z5317 u90 90) u106 106),Z980,Z980⟩,⟨Z1955,Z6710,Z1955,Z1955⟩,⟨Z3357,Z7246,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z424 65),(R Z4676 u50 50),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u56 Z1200 56),Z5438,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6809,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3570,Z7439,Z3570,Z3570⟩⟩,⟨⟨Z631,(R (R Z5000 u100 100) u124 124),Z631,Z631⟩,⟨(R Z1498 u125 125),(R Z5628 u53 53),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2596,Z6923,Z2596,Z2596⟩,⟨Z3789,Z7607,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4240 u22 22) u53 53),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u1 Z830 1),(R (R Z5203 u22 22) u90 90),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1759 u100 100) u106 106),Z6146,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u121 Z2952 121),Z7120,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4455 u53 53),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1058,(R (R Z5341 u38 38) u90 90),Z1058,Z1058⟩,⟨(R u7 Z1987 7),Z6737,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3415,Z7277,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4914 u84 84) u112 112),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1274 121),(R Z5486 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2326,(R Z6840 u28 28),Z2326,Z2326⟩,⟨Z3615,Z7472,Z3615,Z3615⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5038 u53 53) u112 112),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1577 u63 63),(R (R Z5681 u50 50) u100 100),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2646,(R Z6961 u28 28),Z2646,Z2646⟩,⟨Z3863,Z7661,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4288 u90 90) u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5231 u22 22) u53 53),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u107 Z1805 107),Z6394,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u126 Z3203 126),Z7152,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4508 u100 100) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1114,(R (R (R Z5366 u38 38) u90 90) u112 112),Z1114,Z1114⟩,⟨(R u71 Z2023 71),(R Z6754 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3456,Z7326,Z3456,Z3456⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4941 u38 38) u90 90),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1364 u28 28),(R (R Z5536 u38 38) u50 50),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2403,Z6871,Z2403,Z2403⟩,⟨Z3656,Z7517,Z3656,Z3656⟩⟩,⟨⟨Z702,(R (R Z5074 u84 84) u90 90),Z702,Z702⟩,⟨Z1600,(R (R Z5730 u38 38) u124 124),Z1600,Z1600⟩,⟨Z2675,(R Z6996 u28 28),Z2675,Z2675⟩,⟨Z4064,Z7713,Z4064,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4131 u84 84),(R Z7768 u28 28),(R u1 Z14 1)⟩,⟨(R u71 Z746 71),(R (R (R Z5127 u38 38) u84 84) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1653,(R Z5818 u112 112),Z1653,Z1653⟩,⟨(R u56 Z2831 56),Z7048,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4351,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z958,(R (R Z5285 u22 22) u112 112),Z958,Z958⟩,⟨Z1902,(R Z6562 u28 28),Z1902,Z1902⟩,⟨Z3326,Z7209,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z368 71),Z4631,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5406 u50 50) u90 90) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6788,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3522,Z7406,Z3522,Z3522⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z4977 u124 124),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5598 u38 38) u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2522 57),Z6900,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3750,(R Z7588 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4203 u22 22),Z7826,(R u65 Z31 65)⟩,⟨Z787,(R (R Z5178 u50 50) u84 84),Z787,Z787⟩,⟨(R u65 Z1695 65),Z5978,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u56 (R u54 Z2890 54) 56),Z7076,(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩⟩,⟨⟨Z294,(R Z4415 u124 124),Z294,Z294⟩,⟨Z989,(R (R Z5323 u53 53) u90 90),Z989,Z989⟩,⟨Z1963,Z6716,Z1963,Z1963⟩,⟨Z3375,(R Z7254 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4688 u50 50) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1229 u84 84),(R Z5449 u100 100),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u107 Z2228 107),Z6813,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3579,(R Z7448 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z646,(R (R Z5010 u38 38) u124 124),Z646,Z646⟩,⟨(R u126 Z1536 126),(R (R Z5641 u50 50) u124 124),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2611 u118 118),Z6932,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3829,Z7618,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4256 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z847 65),(R (R Z5211 u22 22) u38 38),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1763 u106 106),Z6202,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 Z2963 121),Z7126,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4472 u38 38) u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1070,(R (R Z5346 u50 50) u90 90),Z1070,Z1070⟩,⟨(R u7 Z1995 7),Z6741,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3427,Z7286,Z3427,Z3427⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4919 u84 84) u124 124),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1280 121),(R (R Z5495 u50 50) u53 53),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2336,(R Z6845 u28 28),Z2336,Z2336⟩,⟨Z3619,Z7478,Z3619,Z3619⟩⟩,⟨⟨Z683,(R (R Z5045 u50 50) u124 124),Z683,Z683⟩,⟨Z1582,(R (R (R Z5687 u50 50) u100 100) u112 112),Z1582,Z1582⟩,⟨Z2655,Z6976,Z2655,Z2655⟩,⟨Z3875,Z7675,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4297 u53 53) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5241 u22 22) u50 50),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1821,Z6422,Z1821,Z1821⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7158,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4531 u38 38) u50 50),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1126 u118 118),(R (R (R Z5371 u38 38) u90 90) u124 124),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u56 Z2038 56),Z6759,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3471,(R Z7353 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R (R Z4946 u50 50) u90 90),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1373,(R (R Z5544 u106 106) u112 112),Z1373,Z1373⟩,⟨(R (R Z2426 u43 43) u63 63),Z6877,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3665,(R Z7526 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5080 u84 84) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5741 u38 38) u50 50) u124 124),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2686,Z7010,Z2686,Z2686⟩,⟨Z4072,(R Z7734 u28 28),Z4072,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4162 u84 84) u112 112),Z7776,(R u1 Z18 1)⟩,⟨Z754,(R (R (R Z5134 u53 53) u84 84) u100 100),Z754,Z754⟩,⟨Z1657,(R (R Z5826 u50 50) u124 124),Z1657,Z1657⟩,⟨Z2863,(R Z7058 u28 28),Z2863,Z2863⟩⟩,⟨⟨Z247,(R Z4363 u124 124),Z247,Z247⟩,⟨(R Z967 u84 84),(R (R (R Z5296 u22 22) u112 112) u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1911,Z6610,Z1911,Z1911⟩,⟨Z3335,Z7221,Z3335,Z3335⟩⟩,⟨⟨Z387,(R (R Z4650 u50 50) u112 112),Z387,Z387⟩,⟨(R u71 Z1169 71),(R Z5420 u38 38),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2128 121),Z6793,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3547,Z7418,Z3547,Z3547⟩⟩,⟨⟨Z609,Z4986,Z609,Z609⟩,⟨Z1481,(R Z5609 u106 106),Z1481,Z1481⟩,⟨(R u121 Z2542 121),Z6910,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3757,(R Z7592 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4215 u22 22) u106 106),Z35,Z35⟩,⟨Z798,(R (R Z5193 u22 22) u90 90),Z798,Z798⟩,⟨(R u65 Z1703 65),Z6006,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R u56 Z2903 56) u64 64),Z7089,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4429 u106 106),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1044 u22 22),(R (R Z5330 u90 90) u106 106),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z1973 u118 118),Z6723,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3382,Z7260,Z3382,Z3382⟩⟩,⟨⟨Z447,(R Z4704 u124 124),Z447,Z447⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5465 u106 106),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2295,Z6824,Z2295,Z2295⟩,⟨Z3595,Z7455,Z3595,Z3595⟩⟩,⟨⟨Z651,(R (R Z5017 u53 53) u106 106),Z651,Z651⟩,⟨(R Z1547 u90 90),(R (R (R Z5657 u38 38) u50 50) u100 100),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2620,(R Z6936 u28 28),Z2620,Z2620⟩,⟨Z3840,Z7625,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4263 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z854 65),(R (R Z5218 u22 22) u53 53),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1768,Z6270,Z1768,Z1768⟩,⟨(R u57 Z3022 57),(R Z7131 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4482 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1075,(R (R (R Z5353 u90 90) u100 100) u106 106),Z1075,Z1075⟩,⟨(R u71 Z2010 71),Z6746,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3443,(R Z7297 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R Z519 u43 43),(R Z4924 u22 22),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5511 u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2345 u125 125),Z6851,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3635,(R Z7491 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z689,(R (R Z5059 u22 22) u84 84),Z689,Z689⟩,⟨(R u127 Z1588 127),(R (R (R Z5696 u50 50) u100 100) u124 124),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2663 u123 123),Z6985,(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨(R Z3931 u38 38),(R Z7691 u28 28),(R Z3931 u38 38),(R Z3931 u38 38)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4307 u90 90) u124 124),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z922,(R (R Z5250 u22 22) u100 100),Z922,Z922⟩,⟨Z1828,Z6470,Z1828,Z1828⟩,⟨(R u127 Z3257 127),Z7166,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4540 u38 38) u53 53),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5378 u53 53) u90 90) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u56 Z2050 56),(R Z6769 u28 28),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3489,(R Z7359 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u76 Z580 76),Z4953,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1384,(R Z5559 u112 112),Z1384,Z1384⟩,⟨(R u107 Z2440 107),Z6887,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3691,Z7540,Z3691,Z3691⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5084 u53 53) u84 84) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1634,(R (R Z5762 u50 50) u106 106),Z1634,Z1634⟩,⟨(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124),Z7017,(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124)⟩,⟨(R Z4084 u106 106),(R Z7741 u28 28),(R Z4084 u106 106),(R Z4084 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4182 u84 84) u124 124),Z7784,(R u65 Z22 65)⟩,⟨Z768,(R (R (R Z5146 u38 38) u84 84) u124 124),Z768,Z768⟩,⟨(R u1 Z1666 1),(R (R Z5845 u112 112) u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u127 Z2868 127),Z7063,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4379 u38 38),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z973,(R (R (R Z5308 u22 22) u53 53) u124 124),Z973,Z973⟩,⟨Z1923,Z6666,Z1923,Z1923⟩,⟨Z3351,Z7240,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4659 u53 53) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1175 71),(R Z5425 u50 50),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6804,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3564,Z7435,Z3564,Z3564⟩⟩,⟨⟨Z623,(R Z4994 u100 100),Z623,Z623⟩,⟨Z1490,(R (R Z5613 u53 53) u106 106),Z1490,Z1490⟩,⟨(R u121 Z2550 121),Z6918,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3762,Z7598,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4226 u22 22) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z814 1),(R (R (R Z5198 u22 22) u90 90) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1714,Z6030,Z1714,Z1714⟩,⟨(R u57 Z2946 57),Z7101,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4440,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1051,(R Z5335 u90 90),Z1051,Z1051⟩,⟨Z1977,Z6731,Z1977,Z1977⟩,⟨Z3388,Z7271,Z3388,Z3388⟩⟩,⟨⟨Z459,(R Z4907 u84 84),Z459,Z459⟩,⟨(R u57 Z1244 57),(R (R Z5469 u53 53) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6833,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3610,Z7465,Z3610,Z3610⟩⟩,⟨⟨Z657,(R Z5032 u53 53),Z657,Z657⟩,⟨Z1556,(R (R (R Z5666 u50 50) u100 100) u106 106),Z1556,Z1556⟩,⟨Z2635,Z6941,Z2635,Z2635⟩,⟨Z3859,Z7641,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4276 u90 90) u106 106),Z87,Z87⟩,⟨Z866,(R (R Z5225 u22 22) u106 106),Z866,Z866⟩,⟨Z1788,Z6350,Z1788,Z1788⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7139,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4492 u50 50) u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1107,(R (R (R Z5359 u53 53) u90 90) u100 100),Z1107,Z1107⟩,⟨(R u71 Z2018 71),Z6750,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3449,Z7302,Z3449,Z3449⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R Z4937 u90 90),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨Z1355,(R (R Z5530 u100 100) u124 124),Z1355,Z1355⟩,⟨(R u126 Z2384 126),Z6863,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3645,Z7499,Z3645,Z3645⟩⟩,⟨⟨Z696,(R (R (R Z5067 u22 22) u50 50) u84 84),Z696,Z696⟩,⟨(R u127 Z1594 127),(R (R (R Z5713 u38 38) u53 53) u106 106),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u56 Z2671 56),(R Z6992 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨(R Z4055 u22 22),Z7699,(R Z4055 u22 22),(R Z4055 u22 22)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4319,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z930,(R (R Z5260 u22 22) u38 38),Z930,Z930⟩,⟨Z1837,Z6506,Z1837,Z1837⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7182,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4567 u50 50) u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1141 7),(R (R Z5393 u53 53) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2079 u100 100) u120 120),Z6779,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3501,Z7371,Z3501,Z3501⟩⟩,⟨⟨(R u76 Z584 76),(R Z4964 u124 124),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1392 u123 123),(R (R Z5570 u112 112) u124 124),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u127 (R u107 Z2446 107) 127),(R Z6891 u28 28),(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,⟨Z3710,(R Z7568 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R u7 Z723 7),(R Z5097 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1639,(R (R (R Z5770 u53 53) u106 106) u112 112),Z1639,Z1639⟩,⟨Z2761,Z7026,Z2761,Z2761⟩,⟨Z4103,(R Z7748 u28 28),Z4103,Z4103⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36632 ok36632)
