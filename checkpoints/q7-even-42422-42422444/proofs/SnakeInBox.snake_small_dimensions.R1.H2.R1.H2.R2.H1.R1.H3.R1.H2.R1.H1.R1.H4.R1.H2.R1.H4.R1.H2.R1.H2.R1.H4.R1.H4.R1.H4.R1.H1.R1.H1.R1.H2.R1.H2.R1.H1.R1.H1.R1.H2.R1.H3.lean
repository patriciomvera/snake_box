import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s22490 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8855211858086892765208) (lf 155653) (lf 155653)) (node (lf 93469629776035) (lf 8412580083304722071596) (lf 93469629776035) (lf 93469629776035)) (node (lf 16040714443) (lf 1053954470105104460) (lf 16040714443) (lf 16040714443)) (node (lf 3408231) (lf 7305676353091263610912) (lf 3408231) (lf 3408231))) (node (node (lf 1400971) (lf 85768752398364) (lf 1400971) (lf 1400971)) (node (lf 7449485359) (lf 1053952271081603126) (lf 7449485359) (lf 7449485359)) (node (lf 53332690034775) (lf 125352379465828) (lf 53332690034775) (lf 53332690034775)) (node (lf 774704907143184412) (lf 107763548586026) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 10268876947) (lf 8043735265026314502172) (lf 10268876947) (lf 10268876947)) (node (lf 35738356211759) (lf 8855392020763685584954) (lf 35738356211759) (lf 35738356211759)) (node (lf 1080992568731861164) (lf 84671790792716) (lf 1080992568731861164) (lf 1080992568731861164)) (lf 123154631229494)) (node (node (lf 88521223397525) (lf 954873077803057192) (lf 88521223397525) (lf 88521223397525)) (node (lf 1646665) (lf 105561170165824) (lf 1646665) (lf 1646665)) (node (lf 3195157) (lf 87970996813846) (lf 3195157) (lf 3195157)) (lf 1053958870097805396))) (node (node (node (lf 1335435) (lf 8412580072309605793816) (lf 1335435) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 8633995055385167888428) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912724066449) (lf 981901275053113428) (lf 114912724066449) (lf 114912724066449)) (node (lf 3424627) (lf 7010510435711887654948) (lf 3424627) (lf 3424627))) (node (node (lf 7527046286980976582794) (lf 900805692213346332) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1450033) (lf 1053958868151468086) (lf 1450033) (lf 1450033)) (node (lf 15101313184) (lf 7010456377123196321800) (lf 15101313184) (lf 15101313184)) (node (lf 1080949681804935196) (lf 130853695766576) (lf 1080949681804935196) (lf 1080949681804935196))) (node (node (lf 84023517546408279848181766) (lf 8855446047466539712540) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1441187619047604256) (lf 102262635282490) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 202317723713616) (lf 7674638245168773726220) (lf 202317723713616) (lf 202317723713616)) (lf 1008908577555300363)) (node (node (lf 10805829787) (lf 1008922871206674472) (lf 10805829787) (lf 10805829787)) (node (lf 1044949476249747592) (lf 8634031099575349706824) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 3227943) (lf 12349259798) (lf 3227943) (lf 3227943)) (lf 119856096542810))) (node (node (node (lf 13221568645) (lf 8043735262827291246616) (lf 13221568645) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 8634058105779951190060) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5704933445) (lf 119853613269078) (lf 5704933445) (lf 5704933445)) (node (lf 109960223064075) (lf 8781541981979301953572) (lf 109960223064075) (lf 109960223064075))) (node (node (lf 1695903) (lf 8412553052910864777244) (lf 1695903) (lf 1695903)) (node (lf 1080961229026328720) (lf 125352379449398) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 61029808365639) (lf 6494019600652427411464) (lf 61029808365639) (lf 61029808365639)) (node (lf 125353386082344) (lf 130857454469230) (lf 125353386082344) (lf 125353386082344))) (node (node (lf 88520954912905) (lf 94564845453352) (lf 88520954912905) (lf 88520954912905)) (node (lf 1613893) (lf 918839883945574464) (lf 1613893) (lf 1613893)) (node (lf 3080313) (lf 6124994653782087483412) (lf 3080313) (lf 3080313)) (lf 105562176946240)) (node (node (lf 87045020344130017658339344) (lf 123153356161064) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1679437) (lf 8855464086054305038408) (lf 1679437) (lf 1679437)) (node (lf 3408183) (lf 7010483408616565243930) (lf 3408183) (lf 3408183)) (lf 1080992562489983082))) (node (node (node (lf 40134926082057) (lf 8855464059666025971736) (lf 40134926082057) (lf 40134926082057)) (node (lf 26941055082509) (lf 918836583665713206) (lf 26941055082509) (lf 26941055082509)) (node (lf 122610245001371) (lf 8634103167064992415834) (lf 122610245001371) (lf 122610245001371)) (node (lf 900803497418096664) (lf 1044939578295173158) (lf 900803497418096664) (lf 900803497418096664))) (node (node (lf 10805715081) (lf 900805693153017884) (lf 10805715081) (lf 10805715081)) (node (lf 1396149973036613654) (lf 8855337977568157040698) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 1630361895557480490) (lf 122054918258696) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 1008900883591462956) (lf 1044949476047454278) (lf 1008900883591462956) (lf 1008900883591462956))) (node (node (lf 120409073901723) (lf 954865381221548072) (lf 120409073901723) (lf 120409073901723)) (node (lf 7822338331541218279556) (lf 1053947873035206720) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 3383707) (lf 1044942875622146068) (lf 3383707) (lf 3383707)) (lf 954875280517398604)) (node (node (lf 106113677861009) (lf 94564845535276) (lf 106113677861009) (lf 106113677861009)) (node (lf 936861435992506508) (lf 1026932871938097228) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3211591) (lf 7674611231267590848538) (lf 3211591) (lf 3211591)) (lf 900803493189976088)))) (node (node (node (node (lf 548899) (lf 954846689523843096) (lf 548899) (lf 548899)) (node (lf 88255274378863047984037892) (lf 7527172396562072010796) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 62127843434569) (lf 1080976068808933452) (lf 62127843434569) (lf 62127843434569)) (node (lf 3391851) (lf 127555698163744) (lf 3391851) (lf 3391851))) (node (node (lf 42334217674757) (lf 774704901438930972) (lf 42334217674757) (lf 42334217674757)) (node (lf 7449468967) (lf 981896874993221686) (lf 7449468967) (lf 7449468967)) (node (lf 123710025195679) (lf 128650914381926) (lf 123710025195679) (lf 123710025195679)) (node (lf 900805696441352220) (lf 891813893100847152) (lf 900805696441352220) (lf 900805696441352220))) (node (node (lf 10537345173) (lf 8634031075386093895708) (lf 10537345173) (lf 10537345173)) (node (lf 106115691405487) (lf 8412697184591615311930) (lf 106115691405487) (lf 106115691405487)) (node (lf 62129856929839) (lf 6272631652368769122316) (lf 62129856929839) (lf 62129856929839)) (lf 128651921014838)) (node (node (lf 720662262378037388) (lf 1053952271081603112) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 44535120437257) (lf 7822338331533634011208) (lf 44535120437257) (lf 44535120437257)) (node (lf 3227927) (lf 7305649325995941199894) (lf 3227927) (lf 3227927)) (lf 119856096297046))) (node (node (node (lf 7158066364012550996100) (lf 864774699392434200) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11208507526) (lf 8265096202707324796972) (lf 11208507526) (lf 11208507526)) (node (lf 123709085524113) (lf 8855446078252865290324) (lf 123709085524113) (lf 123709085524113)) (node (lf 3408249) (lf 7010528450110397169700) (lf 3408249) (lf 3408249))) (node (node (lf 1187979) (lf 981870486713974812) (lf 1187979) (lf 1187979)) (node (lf 62126769446953) (lf 8053768246) (lf 62126769446953) (lf 62126769446953)) (node (lf 6913040483) (lf 6493974564656153624584) (lf 6913040483) (lf 6913040483)) (node (lf 9328574504) (lf 936856486981271620) (lf 9328574504) (lf 9328574504))) (node (node (lf 86871620378758) (lf 8855464061865049227292) (lf 86871620378758) (lf 86871620378758)) (node (lf 106115691389089) (lf 7527172407557188288576) (lf 106115691389089) (lf 106115691389089)) (node (lf 16175194289) (lf 936849886958714892) (lf 16175194289) (lf 16175194289)) (lf 900825487650652224)) (node (node (lf 12819095707) (lf 1080980466318344232) (lf 12819095707) (lf 12819095707)) (node (lf 58829040083011) (lf 109959216545864) (lf 58829040083011) (lf 58829040083011)) (node (lf 3162411) (lf 7674728322658879438870) (lf 3162411) (lf 3162411)) (lf 1053965467167572064))) (node (node (node (lf 11074183301) (lf 8634031073187070640152) (lf 11074183301) (lf 11074183301)) (node (lf 102815948431523) (lf 1008900881376870444) (lf 102815948431523) (lf 102815948431523)) (node (lf 1745044) (lf 123153356161110) (lf 1745044) (lf 1745044)) (node (lf 702645113813434392) (lf 15570599972) (lf 702645113813434392) (lf 702645113813434392))) (node (node (lf 2214731789) (lf 7379562406379015110684) (lf 2214731789) (lf 2214731789)) (node (lf 3959873587) (lf 131949449314358) (lf 3959873587) (lf 3959873587)) (node (lf 1612349146650951718) (lf 96766150443016) (lf 1612349146650951718) (lf 1612349146650951718)) (node (lf 128652189450280) (lf 130854635290686) (lf 128652189450280) (lf 128652189450280))) (node (node (lf 720660063086346376) (lf 102258474139688) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 55531042054213) (lf 954868679890862144) (lf 55531042054213) (lf 55531042054213)) (node (lf 1958079) (lf 5903651739295679725588) (lf 1958079) (lf 1958079)) (lf 109960223178824)) (node (node (lf 87046201075363972785569808) (lf 125352379449384) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 42336231399437) (lf 109959216676936) (lf 42336231399437) (lf 42336231399437)) (node (lf 3440955) (lf 6272631660065350516762) (lf 3440955) (lf 3440955)) (lf 702645108377616408))) (node (node (node (lf 684626317392527492) (lf 1053925883742339096) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 97318390292645) (lf 102262634922038) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698496154) (lf 119854821326938) (lf 14698496154) (lf 14698496154)) (node (lf 981868290710913048) (lf 114360350015526) (lf 981868290710913048) (lf 981868290710913048))) (node (node (lf 14027071633) (lf 900805694226759708) (lf 14027071633) (lf 14027071633)) (node (lf 34638576050203) (lf 8043699252721969889338) (lf 34638576050203) (lf 34638576050203)) (node (lf 131407411765419) (lf 81373255860236) (lf 131407411765419) (lf 131407411765419)) (node (lf 1080958477897957420) (lf 15570911306) (lf 1080958477897957420) (lf 1080958477897957420))) (node (node (lf 8043618172539944263818) (lf 1026922976333217832) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8412670172896167501956) (lf 8412697187890150195264) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 3260681) (lf 122055723565076) (lf 3260681) (lf 3260681)) (lf 1026932874287022156)) (node (node (lf 8264866511433774596240) (lf 7379535393577343860780) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 7449747535) (lf 8412697194487219961932) (lf 7449747535) (lf 7449747535)) (node (lf 3342673) (lf 108861986488346) (lf 3342673) (lf 3342673)) (lf 1026904284635398168)))) (node (node (node (node (lf 1204357) (lf 1053925882802389016) (lf 1204357) (lf 1204357)) (node (lf 11611185285) (lf 8633977040986658373676) (lf 11611185285) (lf 11611185285)) (node (lf 62128917192777) (lf 1053958868151484500) (lf 62128917192777) (lf 62128917192777)) (node (lf 3285391) (lf 107762877497376) (lf 3285391) (lf 3285391))) (node (node (lf 81000834017446539126980612) (lf 7822194192156302082076) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819243183) (lf 1053954470104891446) (lf 12819243183) (lf 12819243183)) (node (lf 14967070879) (lf 81372987424776) (lf 14967070879) (lf 14967070879)) (node (lf 954848891969896476) (lf 107763951239216) (lf 954848891969896476) (lf 954848891969896476))) (node (node (lf 10537312389) (lf 8265123215508996046876) (lf 10537312389) (lf 10537312389)) (node (lf 12953575583) (lf 8634085135074296856634) (lf 12953575583) (lf 12953575583)) (node (lf 16175194347) (lf 91268860657676) (lf 16175194347) (lf 16175194347)) (lf 9060679734)) (node (node (lf 87971467526284) (lf 981896874993221672) (lf 87971467526284) (lf 87971467526284)) (node (lf 128107132035269) (lf 918844281992085576) (lf 128107132035269) (lf 128107132035269)) (node (lf 3277083) (lf 91269531746326) (lf 3277083) (lf 3277083)) (lf 128652189450326))) (node (node (node (lf 4630585349) (lf 8265042148516679974936) (lf 4630585349) (lf 4630585349)) (node (lf 22542605918217) (lf 8855392013067104190508) (lf 22542605918217) (lf 22542605918217)) (node (lf 8855378520966094717072) (lf 8855464092651374805076) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3506553) (lf 828759099465662500) (lf 3506553) (lf 3506553))) (node (node (lf 1695889) (lf 1053928081825644572) (lf 1695889) (lf 1695889)) (node (lf 91882494649641645491159056) (lf 119854821228598) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 195719848542276) (lf 828752500516749320) (lf 195719848542276) (lf 195719848542276)) (node (lf 112159246352424) (lf 127556637884486) (lf 112159246352424) (lf 112159246352424))) (node (node (lf 13745439023113) (lf 1080949680529866780) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115624272048) (lf 8412616123096857378880) (lf 106115624272048) (lf 106115624272048)) (node (lf 16175145169) (lf 108861046964236) (lf 16175145169) (lf 16175145169)) (lf 981890280943468608)) (node (node (lf 14966841503) (lf 8053768232) (lf 14966841503) (lf 14966841503)) (node (lf 120410416439491) (lf 8855419050058031251528) (lf 120410416439491) (lf 120410416439491)) (node (lf 3375405) (lf 1044943975268007958) (lf 3375405) (lf 3375405)) (lf 123154631426144))) (node (node (node (lf 73735) (lf 8412697165899917639704) (lf 73735) (lf 73735)) (node (lf 6862972516324592599178) (lf 8855464070661142249516) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 47834326425623) (lf 8053899350) (lf 47834326425623) (lf 47834326425623)) (node (lf 83565568262155) (lf 1044928583178731558) (lf 83565568262155) (lf 83565568262155))) (node (node (lf 3288473609) (lf 8265006121918684200988) (lf 3288473609) (lf 3288473609)) (node (lf 1343636) (lf 8412580091001303466042) (lf 1343636) (lf 1343636)) (node (lf 131957033566408) (lf 104462731952136) (lf 131957033566408) (lf 131957033566408)) (node (lf 94567060127788) (lf 114362363281476) (lf 94567060127788) (lf 94567060127788))) (node (node (lf 1269787) (lf 123151745204264) (lf 1269787) (lf 1269787)) (node (lf 125908377182403) (lf 954868680964603968) (lf 125908377182403) (lf 125908377182403)) (node (lf 3187075) (lf 6272613642368306118676) (lf 3187075) (lf 3187075)) (lf 109960223309896)) (node (node (lf 123705863954585) (lf 128650914381864) (lf 123705863954585) (lf 123705863954585)) (node (lf 14027432139) (lf 8043735291414593568844) (lf 14027432139) (lf 14027432139)) (node (lf 3309887) (lf 90170288537626) (lf 3309887) (lf 3309887)) (lf 8412417942723020161048))) (node (node (node (lf 900803498022609030) (lf 864776894657396764) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11611234469) (lf 1053947873035026486) (lf 11611234469) (lf 11611234469)) (node (lf 745501) (lf 1026943867188707424) (lf 745501) (lf 745501)) (node (lf 1053925884748972056) (lf 1071984265803972646) (lf 1053925884748972056) (lf 1053925884748972056))) (node (node (lf 10134659219) (lf 7822338307344378200092) (lf 10134659219) (lf 10134659219)) (node (lf 1414162721943142426) (lf 8633995063081749282874) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1925325) (lf 7674521151578461880332) (lf 1925325) (lf 1925325)) (node (lf 109960223064118) (lf 15571075166) (lf 109960223064118) (lf 109960223064118))) (node (node (lf 18143888236565) (lf 918839882200645672) (lf 18143888236565) (lf 18143888236565)) (node (lf 56630687948871) (lf 8634085138372831739968) (lf 56630687948871) (lf 56630687948871)) (node (lf 3244301) (lf 6125012669280108625942) (lf 3244301) (lf 3244301)) (lf 1080976069815566412)) (node (node (lf 8265006124671490523280) (lf 8264979109117012951084) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 6375989319) (lf 981896877006602316) (lf 6375989319) (lf 6375989319)) (node (lf 3342687) (lf 6493992592248802672672) (lf 3342687) (lf 3342687)) (lf 774702702415675416)))) (node (node (node (node (lf 1204359) (lf 8412553050711841521688) (lf 1204359) (lf 1204359)) (node (lf 30239321546787) (lf 918828887755554860) (lf 30239321546787) (lf 30239321546787)) (node (lf 123709085573321) (lf 8412697198885266473044) (lf 123709085573321) (lf 123709085573321)) (node (lf 3482023) (lf 114359947362336) (lf 3482023) (lf 3482023))) (node (node (lf 112711552966797) (lf 8412490002516081475612) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040452267) (lf 981901273039798326) (lf 16040452267) (lf 16040452267)) (node (lf 6510223393) (lf 5903651732698609958920) (lf 6510223393) (lf 6510223393)) (node (lf 1026906486276390940) (lf 111062486171696) (lf 1026906486276390940) (lf 1026906486276390940))) (node (node (lf 47830836387863) (lf 981870488727535644) (lf 47830836387863) (lf 47830836387863)) (node (lf 1581121) (lf 8855464078357723643962) (lf 1581121) (lf 1581121)) (node (lf 16040943791) (lf 93467883945996) (lf 16040943791) (lf 16040943791)) (lf 102263641784378)) (node (node (lf 4228128799) (lf 1053954470104891432) (lf 4228128799) (lf 4228128799)) (node (lf 1044949476249747652) (lf 8043735289215570313288) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 3277089) (lf 1044928582104989718) (lf 3277089) (lf 3277089)) (lf 1008926172627337306))) (node (node (node (lf 4630814725) (lf 900803496411463704) (lf 4630814725) (lf 4630814725)) (node (lf 1333091880732491784) (lf 1080958476085805100) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 5839167571) (lf 8855491114249139077204) (lf 5839167571) (lf 5839167571)) (node (lf 3416479) (lf 127555698196516) (lf 3416479) (lf 3416479))) (node (node (lf 1302663) (lf 7527109337371195686940) (lf 1302663) (lf 1302663)) (node (lf 132504104607917) (lf 123153356161078) (lf 132504104607917) (lf 132504104607917)) (node (lf 15638241445) (lf 6272640657369000624136) (lf 15638241445) (lf 15638241445)) (node (lf 9060401192) (lf 127557308973136) (lf 9060401192) (lf 9060401192))) (node (node (lf 1261021641035644936) (lf 954857684640038952) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 4765294659) (lf 918839882871832640) (lf 4765294659) (lf 4765294659)) (node (lf 1085498367650955440) (lf 15570403340) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 105562445234240)) (node (node (lf 53328528777241) (lf 1080983764853276712) (lf 53328528777241) (lf 53328528777241)) (node (lf 8634004080183119200394) (lf 8634085142770878251080) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 3211569) (lf 130851950936086) (lf 3211569) (lf 3211569)) (lf 125353654681700))) (node (node (node (lf 1122439) (lf 8412724187497681911832) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 94566053888044) (lf 1417261) (lf 1417261)) (node (lf 1794139) (lf 1008926170144309338) (lf 1794139) (lf 1794139)) (node (lf 83571943850008) (lf 1044931881713664038) (lf 83571943850008) (lf 83571943850008))) (node (node (lf 9731940489) (lf 8855301932278463594524) (lf 9731940489) (lf 9731940489)) (node (lf 34638307581975) (lf 7822320309438543102010) (lf 34638307581975) (lf 34638307581975)) (node (lf 1925227) (lf 1044943974328483848) (lf 1925227) (lf 1925227)) (node (lf 954857688062918700) (lf 130855037943876) (lf 954857688062918700) (lf 954857688062918700))) (node (node (lf 120407194837147) (lf 131948911968296) (lf 120407194837147) (lf 120407194837147)) (node (lf 117111478853765) (lf 981890277923536960) (lf 117111478853765) (lf 117111478853765)) (node (lf 3449251) (lf 7010528441314304147476) (lf 3449251) (lf 3449251)) (lf 1080973871060746312)) (node (node (lf 123705863938201) (lf 918828887084285996) (lf 123705863938201) (lf 123705863938201)) (node (lf 14027432133) (lf 8634031101774372962380) (lf 14027432133) (lf 14027432133)) (node (lf 3473729) (lf 6494019610548032061466) (lf 3473729) (lf 3473729)) (lf 774702701744554008))) (node (node (node (lf 352267) (lf 85767678656540) (lf 352267) (lf 352267)) (node (lf 11611185293) (lf 954873077803057206) (lf 11611185293) (lf 11611185293)) (node (lf 696397) (lf 123153356210272) (lf 696397) (lf 696397)) (node (lf 83572212826136) (lf 909828291207708714) (lf 83572212826136) (lf 83572212826136))) (node (node (lf 46731190542357) (lf 918820092736274460) (lf 46731190542357) (lf 46731190542357)) (node (lf 104466155389082) (lf 8265096210403906191418) (lf 104466155389082) (lf 104466155389082)) (node (lf 1974445) (lf 6272586616372495335436) (lf 1974445) (lf 1974445)) (lf 116557561364534)) (node (node (lf 1946378253) (lf 1026926274868150312) (lf 1946378253) (lf 1946378253)) (node (lf 927851487757353094) (lf 8634103152771341254720) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 3211535) (lf 7453178242589612261398) (lf 3211535) (lf 3211535)) (lf 1008922874092453972)) (node (node (lf 2886000675) (lf 837764096744439852) (lf 2886000675) (lf 2886000675)) (node (lf 14966989007) (lf 8855446073854818779212) (lf 14966989007) (lf 14966989007)) (node (lf 3391845) (lf 7305658338692754096160) (lf 3391845) (lf 3391845)) (lf 7822194189957278826520))))) (node (node (node (node (node (lf 286725) (lf 774702706844860440) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 864785693300752428) (lf 1351717) (lf 1351717)) (node (lf 14966972615) (lf 112158239932492) (lf 14966972615) (lf 14966972615)) (node (lf 3424615) (lf 7305703374689027883040) (lf 3424615) (lf 3424615))) (node (node (lf 1663115) (lf 1053928081825529884) (lf 1663115) (lf 1663115)) (node (lf 3154468903) (lf 1080973869248479286) (lf 3154468903) (lf 3154468903)) (node (lf 105784551419033653416149022) (lf 8855491123045232099428) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 85770967105564) (lf 108863060230186) (lf 85770967105564) (lf 85770967105564))) (node (node (lf 10537312403) (lf 8265096193911231774748) (lf 10537312403) (lf 10537312403)) (node (lf 35738356211743) (lf 954865383637680186) (lf 35738356211743) (lf 35738356211743)) (node (lf 1957999) (lf 6272613637970259607564) (lf 1957999) (lf 1957999)) (lf 125353386082358)) (node (node (lf 88521223397517) (lf 981894675969933352) (lf 88521223397517) (lf 88521223397517)) (node (lf 44535120453701) (lf 8855491103254022799424) (lf 44535120453701) (lf 44535120453701)) (node (lf 3227925) (lf 1044923084546768918) (lf 3227925) (lf 3227925)) (lf 1080980467862077524))) (node (node (node (lf 1335443) (lf 864774698184474648) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 918828890037256236) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 132506252353741) (lf 8412724220483030745172) (lf 132506252353741) (lf 132506252353741)) (node (lf 3539315) (lf 91270471270436) (lf 3539315) (lf 3539315))) (node (node (lf 7527046286980775231620) (lf 918820090991263772) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 35737416605737) (lf 1080980466318344246) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709957996704) (lf 84671522357256) (lf 123709957996704) (lf 123709957996704)) (node (lf 85770967646236) (lf 12752191550) (lf 85770967646236) (lf 85770967646236))) (node (node (lf 711652314142883974) (lf 1008892086491807772) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1441187619047604256) (lf 8855491099955487916090) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 202317723713584) (lf 96766418878476) (lf 202317723713584) (lf 202317723713584)) (lf 1008908580441292858)) (node (node (lf 10805829783) (lf 1026937269984591912) (lf 10805829783) (lf 10805829783)) (node (lf 1044949476249731208) (lf 8855392028460266979400) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 3260711) (lf 127555698081814) (lf 3260711) (lf 3260711)) (lf 1026943869403299936))) (node (node (node (lf 10000375941) (lf 8265096191712208519192) (lf 10000375941) (lf 10000375941)) (node (lf 90068884532267569981440010) (lf 8855419034664868462636) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5704818709) (lf 1053962166686400598) (lf 5704818709) (lf 5704818709)) (node (lf 116557292929035) (lf 114360215797796) (lf 116557292929035) (lf 116557292929035))) (node (node (lf 1695919) (lf 8633913981795782049820) (lf 1695919) (lf 1695919)) (node (lf 8855301943827497320592) (lf 128649974825014) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 61029808136231) (lf 7010528434717234380808) (lf 61029808136231) (lf 61029808136231)) (node (lf 125353654517800) (lf 108864402407486) (lf 125353654517800) (lf 125353654517800))) (node (node (lf 101715631349909) (lf 1053936877918584872) (lf 101715631349909) (lf 101715631349909)) (node (lf 42336097181763) (lf 8633995066380284166208) (lf 42336097181763) (lf 42336097181763)) (node (lf 3080313) (lf 6272568606372032331796) (lf 3080313) (lf 3080313)) (lf 918844284206678088)) (node (node (lf 87046200935750735069642768) (lf 125351171489832) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 44535388921925) (lf 1026930674257133640) (lf 44535388921925) (lf 44535388921925)) (node (lf 3522871) (lf 7305631313796454940698) (lf 3522871) (lf 3522871)) (lf 128652189565034))) (node (node (node (lf 79790579942186610048679940) (lf 1026904285978066968) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1351106279510458404) (lf 954865381221548086) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14899962058) (lf 8855464095949909688410) (lf 14899962058) (lf 14899962058)) (node (lf 918817895927611416) (lf 107763280150566) (lf 918817895927611416) (lf 918817895927611416))) (node (node (lf 11879456905) (lf 8043681221830785957916) (lf 11879456905) (lf 11879456905)) (node (lf 12953526425) (lf 900822188109135930) (lf 12953526425) (lf 12953526425)) (node (lf 16040943819) (lf 15570370568) (lf 16040943819) (lf 16040943819)) (node (lf 1008900883859898412) (lf 122059079008326) (lf 1008900883859898412) (lf 1008900883859898412))) (node (node (lf 120409073868947) (lf 102260353220648) (lf 120409073868947) (lf 120409073868947)) (node (lf 8412634141899923931268) (lf 1080969471202082880) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 3178761) (lf 108861583835156) (lf 3178761) (lf 3178761)) (lf 112159246434380)) (node (node (lf 123708011454617) (lf 1053936877918666796) (lf 123708011454617) (lf 123708011454617)) (node (lf 5436465227) (lf 1080976068271849548) (lf 5436465227) (lf 5436465227)) (node (lf 3293511) (lf 96767358402586) (lf 3293511) (lf 3293511)) (lf 918817891967893528)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981868287690719256) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348921001831055364) (lf 7822320301741961707564) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 53331750395977) (lf 1008922871206690900) (lf 53331750395977) (lf 53331750395977)) (node (lf 3441003) (lf 7305766425083811184672) (lf 3441003) (lf 3441003))) (node (node (lf 42334217805837) (lf 7084324429206577840156) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449600047) (lf 1008918473160097846) (lf 7449600047) (lf 7449600047)) (node (lf 15101321423) (lf 1080992561483350122) (lf 15101321423) (lf 15101321423)) (node (lf 900805696709787676) (lf 909828291610361904) (lf 900805696709787676) (lf 900805696709787676))) (node (node (lf 117108525703317) (lf 8855392004271011168284) (lf 117108525703317) (lf 117108525703317)) (node (lf 106115691405471) (lf 981886981401952314) (lf 106115691405471) (lf 106115691405471)) (node (lf 61030076833871) (lf 6493992581253686394892) (lf 61030076833871) (lf 61030076833871)) (lf 128652189450294)) (node (node (lf 87971467575444) (lf 1080973869248479272) (lf 87971467575444) (lf 87971467575444)) (node (lf 1477224663142154308) (lf 8043699260418551283784) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 3293463) (lf 90170020102166) (lf 3293463) (lf 3293463)) (lf 123154362794070))) (node (node (node (lf 872488965) (lf 7527172385566955733016) (lf 872488965) (lf 872488965)) (node (lf 11678310534) (lf 8412670155297269645356) (lf 11678310534) (lf 11678310534)) (node (lf 132506252353681) (lf 1008922872817385556) (lf 132506252353681) (lf 132506252353681)) (node (lf 3424633) (lf 7305676355290286866468) (lf 3424633) (lf 3424633))) (node (node (lf 1187975) (lf 1008892084880850972) (lf 1187975) (lf 1187975)) (node (lf 62126769446929) (lf 1008926169741606966) (lf 62126769446929) (lf 62126769446929)) (node (lf 7181475939) (lf 87970057289736) (lf 7181475939) (lf 7181475939)) (node (lf 105562176487464) (lf 13154844740) (lf 105562176487464) (lf 105562176487464))) (node (node (lf 86871553228934) (lf 85769960865820) (lf 86871553228934) (lf 86871553228934)) (node (lf 106115691323553) (lf 7822320312737077985344) (lf 106115691323553) (lf 106115691323553)) (node (lf 132507192074449) (lf 12349177868) (lf 132507192074449) (lf 132507192074449)) (lf 918839886160166976)) (node (node (lf 14966579355) (lf 125351037157416) (lf 14966579355) (lf 14966579355)) (node (lf 58829979623499) (lf 8412697192288196706376) (lf 58829979623499) (lf 58829979623499)) (node (lf 3244331) (lf 107762206408726) (lf 3244331) (lf 3244331)) (lf 1053965467436007520))) (node (node (node (lf 13221666949) (lf 8855392002071987912728) (lf 13221666949) (lf 13221666949)) (node (lf 129205167038635) (lf 8855446056262632734764) (lf 129205167038635) (lf 129205167038635)) (node (lf 14295793812) (lf 1080989262411497558) (lf 14295793812) (lf 14295793812)) (node (lf 702645114081869848) (lf 6494019617145101828134) (lf 702645114081869848) (lf 702645114081869848))) (node (node (lf 3288473613) (lf 7527136358968959959068) (lf 3288473613) (lf 3288473613)) (node (lf 12416491669) (lf 7527136375461634375738) (lf 12416491669) (lf 12416491669)) (node (lf 132506789388489) (lf 1044931879700398088) (lf 132506789388489) (lf 132506789388489)) (node (lf 131950724382760) (lf 108864805060676) (lf 131950724382760) (lf 131950724382760))) (node (node (lf 828746454143238280) (lf 105557411676200) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 55531042086981) (lf 8043735284817523802176) (lf 55531042086981) (lf 55531042086981)) (node (lf 1827007) (lf 6125012668180596998164) (lf 1827007) (lf 1827007)) (lf 981894679258415176)) (node (node (lf 106113677910173) (lf 128649974825000) (lf 106113677910173) (lf 106113677910173)) (node (lf 5436448837) (lf 8855491107652069310536) (lf 5436448837) (lf 5436448837)) (node (lf 3473723) (lf 6493992588950267789338) (lf 3473723) (lf 3473723)) (lf 7379400274593406222360))) (node (node (node (lf 7379382255801213173892) (lf 1080947481506611224) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318390292621) (lf 918839882200645686) (lf 97318390292621) (lf 97318390292621)) (node (lf 794715) (lf 8855491117547673960538) (lf 794715) (lf 794715)) (node (lf 981868290979348504) (lf 1044949473899970598) (lf 981868290979348504) (lf 981868290979348504))) (node (node (lf 14027202705) (lf 8633977032190565351452) (lf 14027202705) (lf 14027202705)) (node (lf 32439015923739) (lf 8265060181606887161914) (lf 32439015923739) (lf 32439015923739)) (node (lf 130857655943338) (lf 5682272791614206427148) (lf 130857655943338) (lf 130857655943338)) (node (lf 94567060668460) (lf 122059750096976) (lf 94567060668460) (lf 94567060668460))) (node (node (lf 8043618171440365453450) (lf 1053944574500093992) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 47834058006599) (lf 8634058116775067467840) (lf 47834058006599) (lf 47834058006599)) (node (lf 3293449) (lf 15570468884) (lf 3293449) (lf 3293449)) (lf 1026932874555457612)) (node (node (lf 8265006124671624773784) (lf 7527109346167288709164) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 5302214727) (lf 981896875798642764) (lf 5302214727) (lf 5302214727)) (node (lf 3375445) (lf 15570518042) (lf 3375445) (lf 3375445)) (lf 1053925882802274328)))) (node (node (node (node (lf 1335429) (lf 1080947480969265176) (lf 1335429) (lf 1335429)) (node (lf 15369347237) (lf 8855337969871575646252) (lf 15369347237) (lf 15369347237)) (node (lf 101553310987325458780586000) (lf 1080980466318360660) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3408241) (lf 7674737335355692335136) (lf 3408241) (lf 3408241))) (node (node (lf 95118293082253) (lf 774704903586414620) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040468655) (lf 1080976068271767606) (lf 16040468655) (lf 16040468655)) (node (lf 1008928926708908190) (lf 5682272789415183171592) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 85770967367708) (lf 1044942877501194288) (lf 85770967367708) (lf 85770967367708))) (node (node (lf 14295474325) (lf 8412697168098940895260) (lf 14295474325) (lf 14295474325)) (node (lf 12819325103) (lf 8855446063959214129210) (lf 12819325103) (lf 12819325103)) (node (lf 16175194319) (lf 1044926382410612748) (lf 16175194319) (lf 16175194319)) (lf 9329115190)) (node (node (lf 1302559) (lf 1008918473160097832) (lf 1302559) (lf 1302559)) (node (lf 114912455598217) (lf 8633995070778330677320) (lf 114912455598217) (lf 114912455598217)) (node (lf 3178785) (lf 1044926383081701398) (lf 3178785) (lf 3178785)) (lf 131950455947350))) (node (node (node (lf 1409392645) (lf 8412616101106624823320) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663433) (lf 954857687056285740) (lf 26940786663433) (lf 26940786663433)) (node (lf 8855446076609906966672) (lf 1026937271326900308) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3539321) (lf 7010555471708161441828) (lf 3539321) (lf 3539321))) (node (node (lf 1302667) (lf 1080949679992520732) (lf 1302667) (lf 1302667)) (node (lf 106114751783085) (lf 1026943867054456886) (lf 106114751783085) (lf 106114751783085)) (node (lf 195719848542244) (lf 7010501413119470108680) (lf 195719848542244) (lf 195719848542244)) (node (lf 112159514787880) (lf 936859785516154954) (lf 112159514787880) (lf 112159514787880))) (node (node (lf 18143619768329) (lf 94561624227880) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115624272032) (lf 8855337980866691924032) (lf 106115624272032) (lf 106115624272032)) (node (lf 16175145137) (lf 111060070252556) (lf 16175145137) (lf 16175145137)) (lf 1008911878707740736)) (node (node (lf 1318945) (lf 1008926169741606952) (lf 1318945) (lf 1318945)) (node (lf 129207314800843) (lf 981894677983346760) (lf 129207314800843) (lf 129207314800843)) (node (lf 3391789) (lf 7674755344256643710998) (lf 3391789) (lf 3391789)) (lf 1053967666459263076))) (node (node (node (lf 188423) (lf 981868288496320536) (lf 188423) (lf 188423)) (node (lf 8633859947400709554314) (lf 1026915281094344748) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 52232641372183) (lf 128650914381910) (lf 52232641372183) (lf 52232641372183)) (node (lf 83572212170776) (lf 828759099599880230) (lf 83572212170776) (lf 83572212170776))) (node (node (lf 5435957257) (lf 8412580074508629049372) (lf 5435957257) (lf 5435957257)) (node (lf 12349374612) (lf 8633941019886220738618) (lf 12349374612) (lf 12349374612)) (node (lf 15638233288) (lf 107761266884616) (lf 15638233288) (lf 15638233288)) (node (lf 864785695515344940) (lf 1044949475913236548) (lf 864785695515344940) (lf 864785695515344940))) (node (node (lf 50031738724379) (lf 125351036895272) (lf 50031738724379) (lf 50031738724379)) (node (lf 117111747322053) (lf 8634031095177303195712) (lf 117111747322053) (lf 117111747322053)) (node (lf 3195139) (lf 7305631310497920057364) (lf 3195139) (lf 3195139)) (lf 1053952273028038728)) (node (node (lf 123708011454623) (lf 131949449314344) (lf 123708011454623) (lf 123708011454623)) (node (lf 114912724082829) (lf 8265096220299510841420) (lf 114912724082829) (lf 114912724082829)) (node (lf 3350935) (lf 6272640667264605274138) (lf 3350935) (lf 3350935)) (lf 702645111598841880))) (node (node (node (lf 1138699) (lf 900805692213231644) (lf 1138699) (lf 1138699)) (node (lf 97318390243469) (lf 1080969471201902646) (lf 97318390243469) (lf 97318390243469)) (node (lf 794709) (lf 8634103170363527299168) (lf 794709) (lf 794709)) (node (lf 1053925885017407512) (lf 7010555475006696325162) (lf 1053925885017407512) (lf 1053925885017407512))) (node (node (lf 10403094675) (lf 8043699236229295472668) (lf 10403094675) (lf 10403094675)) (node (lf 105015911211163) (lf 8855355991966666555450) (lf 105015911211163) (lf 105015911211163)) (node (lf 1925293) (lf 1044917586317459468) (lf 1925293) (lf 1925293)) (node (lf 112159246352438) (lf 15973810286) (lf 112159246352438) (lf 112159246352438))) (node (node (lf 18143888236557) (lf 954868679756480552) (lf 18143888236557) (lf 18143888236557)) (node (lf 98530627489893313900199942) (lf 8855446067257749012544) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 3260685) (lf 6272586621870053474326) (lf 3260685) (lf 3260685)) (lf 1080976070084001868)) (node (node (lf 1335331) (lf 8412553061706957799468) (lf 1335331) (lf 1335331)) (node (lf 7449731143) (lf 8412724216084984234060) (lf 7449731143) (lf 7449731143)) (node (lf 3490145) (lf 7305649331493499338784) (lf 3490145) (lf 3490145)) (lf 7084324427007554584600)))) (node (node (node (node (lf 1335431) (lf 8633913979596758794264) (lf 1335431) (lf 1335431)) (node (lf 56628540153895) (lf 8043699245025388494892) (lf 56628540153895) (lf 56628540153895)) (node (lf 132506252353743) (lf 981901273845153876) (lf 132506252353743) (lf 132506252353743)) (node (lf 3539313) (lf 15570567200) (lf 3539313) (lf 3539313))) (node (node (lf 6346382602072256233604) (lf 8633850931400998748188) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819226791) (lf 1008922871206674486) (lf 12819226791) (lf 12819226791)) (node (lf 1585320401457250336) (lf 6051225685288554807304) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 85770967498780) (lf 114361021104176) (lf 85770967498780) (lf 85770967498780))) (node (node (lf 47832447000599) (lf 8412724189696705167388) (lf 47832447000599) (lf 47832447000599)) (node (lf 35738356162593) (lf 1026922977675739194) (lf 35738356162593) (lf 35738356162593)) (node (lf 1080995317913600174) (lf 1044928581433901068) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 981886982677020730)) (node (node (lf 4228112411) (lf 112158239719464) (lf 4228112411) (lf 4228112411)) (node (lf 936859236700815496) (lf 8265096218100487585864) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 3178789) (lf 828759098526138390) (lf 3178789) (lf 3178789)) (lf 1026940571136852058))) (node (node (node (lf 9463472261) (lf 8412634115505134338072) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 94566053756972) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 1053958869091172436) (lf 6107603027) (lf 6107603027)) (node (lf 3383707) (lf 7305766427282834440228) (lf 3383707) (lf 3383707))) (node (node (lf 1433735) (lf 7822257242551085383708) (lf 1433735) (lf 1433735)) (node (lf 132504104607889) (lf 125351171489846) (lf 132504104607889) (lf 132504104607889)) (node (lf 128108474179749) (lf 828753600028393480) (lf 128108474179749) (lf 128108474179749)) (node (lf 119856096297000) (lf 1900728) (lf 119856096297000) (lf 119856096297000))) (node (node (lf 1261025489527685128) (lf 94563771711528) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 13356277955) (lf 8043699256020504772672) (lf 13356277955) (lf 13356277955)) (node (lf 811059) (lf 130851279847436) (lf 811059) (lf 811059)) (lf 1053947874981527616)) (node (node (lf 35736342732817) (lf 119854821228584) (lf 35736342732817) (lf 35736342732817)) (node (lf 8634058124478226456714) (lf 8855446071655795523656) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 3244337) (lf 6125039693076896153626) (lf 3244337) (lf 3244337)) (lf 128652189450342))) (node (node (node (lf 1237127) (lf 1008889887468552216) (lf 1237127) (lf 1237127)) (node (lf 26941055131685) (lf 8855491092258906521644) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376087627) (lf 8634085152666482901082) (lf 6376087627) (lf 6376087627)) (node (lf 83566507786251) (lf 12349390886) (lf 83566507786251) (lf 83566507786251))) (node (node (lf 10805715085) (lf 864776898415689756) (lf 10805715085) (lf 10805715085)) (node (lf 1396149973036711974) (lf 8043681238323460374586) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 61030076604459) (lf 111059801817096) (lf 61030076604459) (lf 61030076604459)) (node (lf 954857688331354156) (lf 1044957172494745668) (lf 954857688331354156) (lf 954857688331354156))) (node (node (lf 102814874558611) (lf 8053506088) (lf 102814874558611) (lf 102814874558611)) (node (lf 125908377247941) (lf 1008911876090413120) (lf 125908377247941) (lf 125908377247941)) (node (lf 3482023) (lf 828759098391920660) (lf 3482023) (lf 3482023)) (lf 109960223457352)) (node (node (lf 106113677893777) (lf 954857684640120876) (lf 106113677893777) (lf 106113677893777)) (node (lf 114912724033677) (lf 8855392030659290234956) (lf 114912724033677) (lf 114912724033677)) (node (lf 3522881) (lf 828755800259641370) (lf 3522881) (lf 3522881)) (lf 83566507917336))) (node (node (node (lf 614411) (lf 981870486713860124) (lf 614411) (lf 614411)) (node (lf 792728653582860428) (lf 981894675969933366) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 696349) (lf 8855491120846208843872) (lf 696349) (lf 696349)) (node (lf 85770966990876) (lf 12349423658) (lf 85770966990876) (lf 85770966990876))) (node (node (lf 10182728842672787832836) (lf 8633995046589074866204) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12550750362) (lf 8412670162993851039802) (lf 12550750362) (lf 12550750362)) (node (lf 1876173) (lf 6493947545257412608012) (lf 1876173) (lf 1876173)) (lf 119855827861558)) (node (node (lf 18143888187405) (lf 1053947873035026472) (lf 18143888187405) (lf 18143888187405)) (node (lf 109964519030918) (lf 8855464081656258527296) (lf 109964519030918) (lf 109964519030918)) (node (lf 3244303) (lf 84672461881366) (lf 3244303) (lf 3244303)) (lf 1026937272333533268)) (node (node (lf 11208532131) (lf 7379562415175108132908) (lf 11208532131) (lf 11208532131)) (node (lf 16040730831) (lf 1008918474770874444) (lf 16040730831) (lf 16040730831)) (node (lf 3424613) (lf 91270202834976) (lf 3424613) (lf 3424613)) (lf 8264916047727113371672))))) (node (node (node (node (node (lf 548869) (lf 864774695634255896) (lf 548869) (lf 548869)) (node (lf 55528357437477) (lf 8633941012189639344172) (lf 55528357437477) (lf 55528357437477)) (node (lf 16040714439) (lf 8855491109851092566092) (lf 16040714439) (lf 16040714439)) (node (lf 3457383) (lf 891813892027105312) (lf 3457383) (lf 3457383))) (node (node (lf 1155085) (lf 1080949679992406044) (lf 1155085) (lf 1155085)) (node (lf 4228243499) (lf 109959216431158) (lf 4228243499) (lf 4228243499)) (node (lf 123710025195727) (lf 1053967665184194660) (lf 123710025195727) (lf 123710025195727)) (node (lf 85771235541020) (lf 15570649130) (lf 85771235541020) (lf 85771235541020))) (node (node (lf 117108525670547) (lf 8412670146501176623132) (lf 117108525670547) (lf 117108525670547)) (node (lf 96111964126363120197550110) (lf 1026922976333447226) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 62129856929895) (lf 7305631306099873546252) (lf 62129856929895) (lf 62129856929895)) (lf 125353654517814)) (node (node (lf 86322065875085) (lf 1008916274136809512) (lf 86322065875085) (lf 86322065875085)) (node (lf 40136939708425) (lf 1053947873974894656) (lf 40136939708425) (lf 40136939708425)) (node (lf 3162391) (lf 6272631657866327261206) (lf 3162391) (lf 3162391)) (lf 116557293224020))) (node (node (node (lf 1597587) (lf 8633941001194523066392) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 954857684774584364) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 123709085556881) (lf 1008922871609426004) (lf 123709085556881) (lf 123709085556881)) (node (lf 3252619) (lf 1044926384021225508) (lf 3252619) (lf 3252619))) (node (node (lf 385055) (lf 954848888547098652) (lf 385055) (lf 385055)) (node (lf 62125695672361) (lf 116556286296118) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709957996704) (lf 6051252706886319079432) (lf 123709957996704) (lf 123709957996704)) (node (lf 85771236081692) (lf 127556101013566) (lf 85771236081692) (lf 85771236081692))) (node (node (lf 711652314142883974) (lf 1026906483793362972) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 175926222913568) (lf 1053944575440011322) (lf 175926222913568) (lf 175926222913568)) (node (lf 202317723467824) (lf 882806691430170636) (lf 202317723467824) (lf 202317723467824)) (lf 1053944576715079738)) (node (node (lf 14966595743) (lf 116555078336552) (lf 14966595743) (lf 14966595743)) (node (lf 1663051) (lf 954873080219074632) (lf 1663051) (lf 1663051)) (node (lf 3309863) (lf 104463671476246) (lf 3309863) (lf 3309863)) (lf 1026943869671735392))) (node (node (node (lf 11074117765) (lf 8412670144302153367576) (lf 11074117765) (lf 11074117765)) (node (lf 96218878664867) (lf 981879284820557868) (lf 96218878664867) (lf 96218878664867)) (node (lf 1531270608053633044) (lf 119854821228630) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 9060401163) (lf 1044949473765752868) (lf 9060401163) (lf 9060401163))) (node (node (lf 7600842271574581133446) (lf 8855274910680699322396) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1080969475564880016) (lf 1080992560946430006) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1612349146651181126) (lf 93467615510536) (lf 1612349146651181126) (lf 1612349146651181126)) (node (lf 9060532264) (lf 114361960628286) (lf 9060532264) (lf 9060532264))) (node (node (lf 101715094446217) (lf 1080958476085461032) (lf 101715094446217) (lf 101715094446217)) (node (lf 46734412161093) (lf 8855355995265201438784) (lf 46734412161093) (lf 46734412161093)) (node (lf 3080313) (lf 7010438369321756573716) (lf 3080313) (lf 3080313)) (lf 918844284475113544)) (node (node (lf 87046201075363972919820304) (lf 1053967664244621352) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 44535388921869) (lf 1053952271081848904) (lf 44535388921869) (lf 44535388921869)) (node (lf 3359035) (lf 87971265249306) (lf 3359035) (lf 3359035)) (lf 131950456012912))) (node (node (node (lf 79791760533807327459983364) (lf 1053925882802782232) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1351106279510458380) (lf 981886979388424246) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14899962010) (lf 1026940569861783642) (lf 14899962010) (lf 14899962010)) (node (lf 954846692946640920) (lf 108862791794726) (lf 954846692946640920) (lf 954846692946640920))) (node (node (lf 14026940553) (lf 8265042150715703230492) (lf 14026940553) (lf 14026940553)) (node (lf 12886417560) (lf 7822338323837052616762) (lf 12886417560) (lf 12886417560)) (node (lf 16040943787) (lf 5534689831825006821388) (lf 16040943787) (lf 16040943787)) (node (lf 1026915282100977708) (lf 15570878534) (lf 1026915282100977708) (lf 1026915282100977708))) (node (node (lf 6862900449933387776138) (lf 981886979388424232) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8412670170696942895236) (lf 105561170034752) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 3211529) (lf 114359142055956) (lf 3211529) (lf 3211529)) (lf 981896878281670732)) (node (node (lf 123708011454609) (lf 1080958476085542956) (lf 123708011454609) (lf 123708011454609)) (node (lf 5436465223) (lf 112158239801420) (lf 5436465223) (lf 5436465223)) (node (lf 3457353) (lf 12349292570) (lf 3457353) (lf 3457353)) (lf 954846689523728408)))) (node (node (node (node (lf 1106053) (lf 1008889885857595416) (lf 1106053) (lf 1106053)) (node (lf 11611185315) (lf 8043681230626878980140) (lf 11611185315) (lf 11611185315)) (node (lf 62127843418185) (lf 1026937269984608340) (lf 62127843418185) (lf 62127843418185)) (node (lf 3457387) (lf 1044939577892519968) (lf 3457387) (lf 3457387))) (node (node (lf 80999653353768227677749252) (lf 7379472334386467536924) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702699) (lf 1026932871938015286) (lf 11879702699) (lf 11879702699)) (node (lf 15101321375) (lf 5682227753418909384712) (lf 15101321375) (lf 15101321375)) (node (lf 918820094950866972) (lf 12349472816) (lf 918820094950866972) (lf 918820094950866972))) (node (node (lf 10268876933) (lf 954848890963263516) (lf 10268876933) (lf 10268876933)) (node (lf 12953575611) (lf 8412724206189379584058) (lf 12953575611) (lf 12953575611)) (node (lf 61030076833839) (lf 7010501415318493364236) (lf 61030076833839) (lf 61030076833839)) (lf 131950455947318)) (node (node (lf 87971467575436) (lf 109959216431144) (lf 87971467575436) (lf 87971467575436)) (node (lf 1477224663142154248) (lf 8265060189303468556360) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 3326231) (lf 6494001593950499291158) (lf 3326231) (lf 3326231)) (lf 125353386082390))) (node (node (node (lf 1409359877) (lf 7822320290746845429784) (lf 1409359877) (lf 1409359877)) (node (lf 95668720124038) (lf 954857685848326188) (lf 95668720124038) (lf 95668720124038)) (node (lf 8855446076609906966728) (lf 1026937270118940756) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3449251) (lf 7453250307880231714852) (lf 3449251) (lf 3449251))) (node (node (lf 1302673) (lf 1026906483658768412) (lf 1302673) (lf 1302673)) (node (lf 91880723694654925561987088) (lf 1026940568519524406) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 7181492323) (lf 6272631650169745866760) (lf 7181492323) (lf 7181492323)) (node (lf 105562444922920) (lf 127556503666756) (lf 105562444922920) (lf 105562444922920))) (node (node (lf 1253401) (lf 8855491083462813499420) (lf 1253401) (lf 1253401)) (node (lf 106115288670369) (lf 8043681241621995257920) (lf 106115288670369) (lf 106115288670369)) (node (lf 132507192074417) (lf 127555697999884) (lf 132507192074417) (lf 132507192074417)) (lf 954868683179196480)) (node (node (lf 12819095703) (lf 128649974693928) (lf 12819095703) (lf 12819095703)) (node (lf 120410416455883) (lf 981894676775387208) (lf 120410416455883) (lf 120410416455883)) (node (lf 3260715) (lf 1044942875756363798) (lf 3260715) (lf 3260715)) (lf 1080987064931844192))) (node (node (node (lf 13221798021) (lf 954846691940007960) (lf 13221798021) (lf 13221798021)) (node (lf 129205167055019) (lf 1008900882584829996) (lf 129205167055019) (lf 129205167055019)) (node (lf 14295793812) (lf 125352379449430) (lf 14295793812) (lf 14295793812)) (node (lf 83565568262151) (lf 7010528451209908797478) (lf 83565568262151) (lf 83565568262151))) (node (node (lf 5435957261) (lf 7822284264148849655836) (lf 5435957261) (lf 5435957261)) (node (lf 1507492) (lf 7822284280641524072506) (lf 1507492) (lf 1507492)) (node (lf 131957033566408) (lf 12349145096) (lf 131957033566408) (lf 131957033566408)) (node (lf 9060679720) (lf 1044943978355015748) (lf 9060679720) (lf 9060679720))) (node (node (lf 828750302635278472) (lf 112155286749224) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 117111478853827) (lf 8265096213702441074752) (lf 117111478853827) (lf 117111478853827)) (node (lf 16040845503) (lf 6272586620770541846548) (lf 16040845503) (lf 16040845503)) (lf 1008916276754251848)) (node (node (lf 123705863954589) (lf 8053899304) (lf 123705863954589) (lf 123705863954589)) (node (lf 44535388872717) (lf 1053952272021405768) (lf 44535388872717) (lf 44535388872717)) (node (lf 3522875) (lf 7010501423015074758682) (lf 3522875) (lf 3522875)) (lf 7526974227183351070744))) (node (node (node (lf 900799099506311300) (lf 774704900767809564) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879686315) (lf 954868679756480566) (lf 11879686315) (lf 11879686315)) (node (lf 745557) (lf 1053962167626055770) (lf 745557) (lf 745557)) (node (lf 1026904286984699928) (lf 122056931524646) (lf 1026904286984699928) (lf 1026904286984699928))) (node (node (lf 1543675923) (lf 8855337961075482624028) (lf 1543675923) (lf 1543675923)) (node (lf 1414164371814629418) (lf 8412634134196832010298) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1974507) (lf 7231799293808627335180) (lf 1974507) (lf 1974507)) (node (lf 94567329103916) (lf 15570960464) (lf 94567329103916) (lf 94567329103916))) (node (node (lf 8043618172539877081226) (lf 1080966172666970152) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 56630151028807) (lf 981890279936835648) (lf 56630151028807) (lf 56630151028807)) (node (lf 3178765) (lf 5903651740395191353366) (lf 3178765) (lf 3178765)) (lf 112159515000908)) (node (node (lf 8265006124671624773776) (lf 7822257251347178405932) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 6375989323) (lf 8634058123372137234508) (lf 6375989323) (lf 6375989323)) (node (lf 3359063) (lf 6125057710773940551712) (lf 3359063) (lf 3359063)) (lf 1080947480969150488)))) (node (node (node (node (lf 1597573) (lf 83570937217048) (lf 1597573) (lf 1597573)) (node (lf 15369281669) (lf 900814491527741484) (lf 15369281669) (lf 15369281669)) (node (lf 101553901283135817486237712) (lf 116556286312532) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3441009) (lf 108862389141536) (lf 3441009) (lf 3441009))) (node (node (lf 112710479126669) (lf 8043555121041219354652) (lf 112710479126669) (lf 112710479126669)) (node (lf 11745452199) (lf 112158239719478) (lf 11745452199) (lf 11745452199)) (node (lf 1843297) (lf 82472499068936) (lf 1843297) (lf 1843297)) (node (lf 981870490002604060) (lf 108863462883376) (lf 981870490002604060) (lf 981870490002604060))) (node (node (lf 14295408773) (lf 8634058096983858167836) (lf 14295408773) (lf 14295408773)) (node (lf 12819325087) (lf 1026922976467779642) (lf 12819325087) (lf 12819325087)) (node (lf 16175194287) (lf 7010528436916257636364) (lf 16175194287) (lf 16175194287)) (lf 900822189384204346)) (node (node (lf 2214846491) (lf 1026932871938015272) (lf 2214846491) (lf 2214846491)) (node (lf 128106595131529) (lf 918844283200045128) (lf 128106595131529) (lf 128106595131529)) (node (lf 3211553) (lf 7453250300183650320406) (lf 3211553) (lf 3211553)) (lf 9060679766))) (node (node (node (lf 2483134469) (lf 8633977029991542095896) (lf 2483134469) (lf 2483134469)) (node (lf 26940786647049) (lf 981879282807259180) (lf 26940786647049) (lf 26940786647049)) (node (lf 8855446076609906933904) (lf 1053958868151615572) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3187075) (lf 96768029491236) (lf 3187075) (lf 3187075))) (node (node (lf 1433739) (lf 85769960472604) (lf 1433739) (lf 1433739)) (node (lf 132504104607919) (lf 1053965465221333046) (lf 132504104607919) (lf 132504104607919)) (node (lf 195719848296484) (lf 90169080578056) (lf 195719848296484) (lf 195719848296484)) (node (lf 116557292929064) (lf 127556906319946) (lf 116557292929064) (lf 116557292929064))) (node (node (lf 18143619751945) (lf 900814488306286632) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115624206496) (lf 900825486644019264) (lf 106115624206496) (lf 106115624206496)) (node (lf 16174948529) (lf 1044946173620207628) (lf 16174948529) (lf 16174948529)) (lf 1026926277217255488)) (node (node (lf 35736342749209) (lf 1026940568519524392) (lf 35736342749209) (lf 35736342749209)) (node (lf 129207314768067) (lf 8412724213885960978504) (lf 129207314768067) (lf 129207314768067)) (node (lf 3440941) (lf 114359276273686) (lf 3440941) (lf 3440941)) (lf 1080989263955099748))) (node (node (node (lf 319495) (lf 8634058094784834912280) (lf 319495) (lf 319495)) (node (lf 8633913991695816810634) (lf 1053936877919060012) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1540282755446358086) (lf 131949449314390) (lf 1540282755446358086) (lf 1540282755446358086)) (node (lf 774702707851493400) (lf 7305703377987562766374) (lf 774702707851493400) (lf 774702707851493400))) (node (node (lf 5436088337) (lf 864776897207730204) (lf 5436088337) (lf 5436088337)) (node (lf 34638307680295) (lf 864793391090106426) (lf 34638307680295) (lf 34638307680295)) (node (lf 16108036296) (lf 1044942874816839688) (lf 16108036296) (lf 16108036296)) (node (lf 900814492534374444) (lf 122058944790596) (lf 900814492534374444) (lf 900814492534374444))) (node (node (lf 85232590831888008332066826) (lf 6845546536) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 112713432342661) (lf 8855392024062220468288) (lf 112713432342661) (lf 112713432342661)) (node (lf 3227907) (lf 87970862596116) (lf 3227907) (lf 3227907)) (lf 1053952273296474184)) (node (node (lf 88521223381137) (lf 864785690750533676) (lf 88521223381137) (lf 88521223381137)) (node (lf 13758980293) (lf 8412670172889455689804) (lf 13758980293) (lf 13758980293)) (node (lf 3375425) (lf 91269800181786) (lf 3375425) (lf 3375425)) (lf 8633778871607937433624))) (node (node (node (lf 106507) (lf 918820090991149084) (lf 106507) (lf 106507)) (node (lf 11879686309) (lf 105561169854518) (lf 11879686309) (lf 11879686309)) (node (lf 794701) (lf 8855464099248444571744) (lf 794701) (lf 794701)) (node (lf 1080947482513244184) (lf 96768432144426) (lf 1080947482513244184) (lf 1080947482513244184))) (node (node (lf 10403111059) (lf 8265060165114212745244) (lf 10403111059) (lf 10403111059)) (node (lf 12752216234) (lf 918836586618650682) (lf 12752216234) (lf 12752216234)) (node (lf 1974501) (lf 6051225687487578062860) (lf 1974501) (lf 1974501)) (lf 112159514787894)) (node (node (lf 2214830107) (lf 105558888153128) (lf 2214830107) (lf 2214830107)) (node (lf 98531217785703672605851654) (lf 1008911877701107776) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 3293453) (lf 6493947550754970746902) (lf 3293453) (lf 3293453)) (lf 116557292945492)) (node (node (lf 2617548835) (lf 8633913990591875072044) (lf 2617548835) (lf 2617548835)) (node (lf 14027448523) (lf 1008918473562914892) (lf 14027448523) (lf 14027448523)) (node (lf 3514795) (lf 90170691190816) (lf 3514795) (lf 3514795)) (lf 7379472332187444281368)))) (node (node (node (node (lf 1597575) (lf 837753101628162072) (lf 1597575) (lf 1597575)) (node (lf 56628540137507) (lf 8412634126500250615852) (lf 56628540137507) (lf 56628540137507)) (node (lf 123709085556937) (lf 8634058127770183745620) (lf 123709085556937) (lf 123709085556937)) (node (lf 3359091) (lf 6272640672762163413028) (lf 3359091) (lf 3359091))) (node (node (lf 7526974222789667537028) (lf 8855211860285916020764) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040452263) (lf 1026937269984591926) (lf 16040452263) (lf 16040452263)) (node (lf 123710025113761) (lf 6125012661583527231496) (lf 123710025113761) (lf 123710025113761)) (node (lf 1053928084040663068) (lf 122057602613296) (lf 1053928084040663068) (lf 1053928084040663068))) (node (node (lf 84022336846697872777953286) (lf 1008892085283848220) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 175926223028272) (lf 1053944574500454458) (lf 175926223028272) (lf 175926223028272)) (node (lf 1974385) (lf 828759097855049740) (lf 1974385) (lf 1974385)) (lf 1008908577555300359)) (node (node (lf 4228112407) (lf 116554004594728) (lf 4228112407) (lf 4228112407)) (node (lf 8560226109437932765320) (lf 8412670170690432434248) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 3195173) (lf 96767089967126) (lf 3195173) (lf 3195173)) (lf 1053962168901124186))) (node (node (node (lf 10000343173) (lf 8855355973274968883224) (lf 10000343173) (lf 10000343173)) (node (lf 58827831877675) (lf 8265123224305089069100) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107619411) (lf 1080980466855444564) (lf 6107619411) (lf 6107619411)) (node (lf 83571943604235) (lf 7674737337554715590692) (lf 83571943604235) (lf 83571943604235))) (node (node (lf 1695879) (lf 8043618171436002656284) (lf 1695879) (lf 1695879)) (node (lf 864788446912544912) (lf 1053967664244621366) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15369543845) (lf 91268592222216) (lf 15369543845) (lf 15369543845)) (node (lf 123154362794024) (lf 15973417070) (lf 123154362794024) (lf 123154362794024))) (node (node (lf 88520954929301) (lf 1008900880973791272) (lf 88520954929301) (lf 88520954929301)) (node (lf 13624713411) (lf 8265060184905422045248) (lf 13624713411) (lf 13624713411)) (node (lf 203416228479026) (lf 5682272796012252938260) (lf 203416228479026) (lf 203416228479026)) (lf 1080969472745799744)) (node (node (lf 53330676293661) (lf 1026943867054456872) (lf 53330676293661) (lf 53330676293661)) (node (lf 8634058123378647646346) (lf 1008916275747618888) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 3309873) (lf 6272613645666841002010) (lf 3309873) (lf 3309873)) (lf 131950724382822))) (node (node (node (lf 1368199) (lf 1026904284770107416) (lf 1368199) (lf 1368199)) (node (lf 26941055131661) (lf 1053936878858616876) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107521051) (lf 1008926171352268890) (lf 6107521051) (lf 6107521051)) (node (lf 837753102634795032) (lf 127555698212902) (lf 837753102634795032) (lf 837753102634795032))) (node (node (lf 11879456909) (lf 7527172387765978988572) (lf 11879456909) (lf 11879456909)) (node (lf 1396149973036711958) (lf 8412616119798322495546) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 1630363545429098570) (lf 114358336749576) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 94567060389932) (lf 111063962566726) (lf 94567060389932) (lf 94567060389932))) (node (node (lf 120407060603027) (lf 900822184887795752) (lf 120407060603027) (lf 120407060603027)) (node (lf 125908377182341) (lf 1026926274868330560) (lf 125908377182341) (lf 125908377182341)) (node (lf 3514795) (lf 12349243412) (lf 3514795) (lf 3514795)) (lf 109960491892808)) (node (node (lf 123705863938193) (lf 1008900880973873196) (lf 123705863938193) (lf 123705863938193)) (node (lf 14027432077) (lf 954875279242330188) (lf 14027432077) (lf 14027432077)) (node (lf 3547567) (lf 7010528444612839030810) (lf 3547567) (lf 3547567)) (lf 837753097467265048))) (node (node (node (lf 1155211) (lf 1008892084880736284) (lf 1155211) (lf 1155211)) (node (lf 3288719403) (lf 1008916274136809526) (lf 3288719403) (lf 3288719403)) (node (lf 630813) (lf 1053965466160939104) (lf 630813) (lf 630813)) (node (lf 85771235426332) (lf 127555698245674) (lf 85771235426332) (lf 85771235426332))) (node (node (lf 83418980732527781374738436) (lf 8855355975473992138780) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1564735) (lf 954865382429720634) (lf 1564735) (lf 1564735)) (node (lf 1876141) (lf 828747003226963980) (lf 1876141) (lf 1876141)) (lf 119856096297014)) (node (node (lf 2214830101) (lf 105561169854504) (lf 2214830101) (lf 2214830101)) (node (lf 113263121064070) (lf 1026926276210622528) (lf 113263121064070) (lf 113263121064070)) (node (lf 3293455) (lf 1044919786011836438) (lf 3293455) (lf 3293455)) (lf 1026937272601968724)) (node (node (lf 11476967587) (lf 7822284272944942678060) (lf 11476967587) (lf 11476967587)) (node (lf 13893198023) (lf 8855464088253328293964) (lf 13893198023) (lf 13893198023)) (node (lf 3539301) (lf 1044926383752790048) (lf 3539301) (lf 3539301)) (lf 8412490000317058220056))))) (node (node (node (node (node (lf 286739) (lf 918817891968008216) (lf 286739) (lf 286739)) (node (lf 10773096719422698307588) (lf 864785694508711980) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1712209) (lf 1053954471044661324) (lf 1712209) (lf 1712209)) (node (lf 3359083) (lf 12349341728) (lf 3359083) (lf 3359083))) (node (node (lf 42334217707533) (lf 85769960357916) (lf 42334217707533) (lf 42334217707533)) (node (lf 4228243495) (lf 954875276826345526) (lf 4228243495) (lf 4228243495)) (node (lf 15101321435) (lf 1080989262948466788) (lf 15101321435) (lf 15101321435)) (node (lf 837755301926486044) (lf 855785096081817648) (lf 837755301926486044) (lf 837755301926486044))) (node (node (lf 14295408787) (lf 954848889755303964) (lf 14295408787) (lf 14295408787)) (node (lf 11732417495893667069982) (lf 8265123232001670463546) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 62129856929871) (lf 87970325725196) (lf 62129856929871) (lf 62129856929871)) (lf 9060532278)) (node (node (lf 88521223348365) (lf 1026930672914726952) (lf 88521223348365) (lf 88521223348365)) (node (lf 44535120453641) (lf 1080969471739166784) (lf 44535120453641) (lf 44535120453641)) (node (lf 3211543) (lf 6493992586751244533782) (lf 3211543) (lf 3211543)) (lf 116557561659476))) (node (node (node (lf 1597603) (lf 8855301930079440338968) (lf 1597603) (lf 1597603)) (node (lf 95668720124038) (lf 8043735273822407524396) (lf 95668720124038) (lf 95668720124038)) (node (lf 132506252353737) (lf 8634085149367948017748) (lf 132506252353737) (lf 132506252353737)) (node (lf 3375481) (lf 6494019616045590200356) (lf 3375481) (lf 3375481))) (node (node (lf 81605370723245044590002182) (lf 85767678771228) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62126769446957) (lf 128649974693942) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101198496) (lf 6125039683181291503624) (lf 15101198496) (lf 15101198496)) (node (lf 9060139048) (lf 909834889216999492) (lf 9060139048) (lf 9060139048))) (node (node (lf 83573018345606) (lf 8634103132980131954716) (lf 83573018345606) (lf 83573018345606)) (node (lf 106115691389105) (lf 1080966173204283450) (lf 106115691389105) (lf 106115691389105)) (node (lf 16175194345) (lf 909828289194442764) (lf 16175194345) (lf 16175194345)) (lf 102263910498362)) (node (node (lf 10671579287) (lf 1053958868151468072) (lf 10671579287) (lf 10671579287)) (node (lf 58829174317131) (lf 1080973869248593992) (lf 58829174317131) (lf 58829174317131)) (node (lf 3457321) (lf 7453367393773962166294) (lf 3457321) (lf 3457321)) (lf 123154362843232))) (node (node (node (lf 13221601413) (lf 954846690732048408) (lf 13221601413) (lf 13221601413)) (node (lf 102816082665643) (lf 8412724198492798189612) (lf 102816082665643) (lf 102816082665643)) (node (lf 1745092) (lf 1026943867054456918) (lf 1745092) (lf 1745092)) (node (lf 123154362793995) (lf 8781587017975575740452) (lf 123154362793995) (lf 123154362793995))) (node (node (lf 1140957193) (lf 837755300651417628) (lf 1140957193) (lf 1140957193)) (node (lf 1080969475564863632) (lf 128650914381878) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 1612349146651181094) (lf 828759097586614280) (lf 1612349146651181094) (lf 1612349146651181094)) (node (lf 9328967720) (lf 15570812990) (lf 9328967720) (lf 9328967720))) (node (node (lf 101715631349897) (lf 94566053412904) (lf 101715631349897) (lf 101715631349897)) (node (lf 55530505183301) (lf 918839885153534016) (lf 55530505183301) (lf 55530505183301)) (node (lf 1958111) (lf 82473304375316) (lf 1958111) (lf 1958111)) (lf 954873081225707592)) (node (node (lf 87046201075363972919787536) (lf 1080989262411497512) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5167996997) (lf 1080973869248725064) (lf 5167996997) (lf 5167996997)) (node (lf 3391803) (lf 6125057707475405668378) (lf 3391803) (lf 3391803)) (lf 702645107438092312))) (node (node (node (lf 79791760605864921497911300) (lf 83570937610264) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1351106279510409228) (lf 1026922976333217846) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 122060489179290) (lf 1053962166686498906) (lf 122060489179290) (lf 122060489179290)) (node (lf 83571944112152) (lf 111061815083046) (lf 83571944112152) (lf 83571944112152))) (node (node (lf 11879587985) (lf 8412616103305648078876) (lf 11879587985) (lf 11879587985)) (node (lf 1531963) (lf 918836584336949306) (lf 1531963) (lf 1531963)) (node (lf 15772246187) (lf 6272559594774731063308) (lf 15772246187) (lf 15772246187)) (node (lf 1053936879865249836) (lf 130855172161606) (lf 1053936879865249836) (lf 1053936879865249836))) (node (node (lf 8043492070650799079562) (lf 1008908577555300392) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8412670172895966150788) (lf 8265123235300205346880) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 3227913) (lf 1044949472692011028) (lf 3227913) (lf 3227913)) (lf 1008918476045942860)) (node (node (lf 7084274890716363292816) (lf 94566053494828) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 6376005711) (lf 8265123241897275113548) (lf 6376005711) (lf 6376005711)) (node (lf 3178833) (lf 107762474844186) (lf 3178833) (lf 3178833)) (lf 1008889885857480728)))) (node (node (node (node (lf 1138821) (lf 1026904284635512856) (lf 1138821) (lf 1138821)) (node (lf 15369281699) (lf 8412616112101741101100) (lf 15369281699) (lf 15369281699)) (node (lf 62128917192781) (lf 116555078352980) (lf 62128917192781) (lf 62128917192781)) (node (lf 3162479) (lf 7305793446681575456800) (lf 3162479) (lf 3162479))) (node (node (lf 81000833945388945089052676) (lf 7527046286976412385308) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702695) (lf 112157031759926) (lf 11879702695) (lf 11879702695)) (node (lf 14967070927) (lf 76974940848136) (lf 14967070927) (lf 14967070927)) (node (lf 918820095219302428) (lf 127555698294832) (lf 918820095219302428) (lf 918820095219302428))) (node (node (lf 14295441557) (lf 85769960734748) (lf 14295441557) (lf 14295441557)) (node (lf 12953575599) (lf 1008908577958264890) (lf 12953575599) (lf 12953575599)) (node (lf 13503521126143398363182) (lf 90169349013516) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 131950724382774)) (node (node (lf 86321998758028) (lf 954875276826345512) (lf 86321998758028) (lf 86321998758028)) (node (lf 128106595147913) (lf 8412634141893413404744) (lf 128106595147913) (lf 128106595147913)) (node (lf 3490073) (lf 828753600967917590) (lf 3490073) (lf 3490073)) (lf 128651921014870))) (node (node (node (lf 2483101701) (lf 8043681219631762702360) (lf 2483101701) (lf 2483101701)) (node (lf 26940786663461) (lf 8634031084182186917932) (lf 26940786663461) (lf 26940786663461)) (node (lf 8265082710607389065360) (lf 8634103163766457532500) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3473785) (lf 93469494558756) (lf 3473785) (lf 3473785))) (node (node (lf 1433745) (lf 85768752513052) (lf 1433745) (lf 1433745)) (node (lf 91882494582086001678942224) (lf 1053962166686400566) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1876069) (lf 6493992579054663139336) (lf 1876069) (lf 1876069)) (node (lf 109960223064104) (lf 13289062470) (lf 109960223064104) (lf 109960223064104))) (node (node (lf 18143619768341) (lf 1053928082765594652) (lf 18143619768341) (lf 18143619768341)) (node (lf 869299194036617376) (lf 8265042170506912530496) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 132507191877809) (lf 107761535320076) (lf 132507191877809) (lf 132507191877809)) (lf 105562176667712)) (node (node (lf 14966579351) (lf 131948912230440) (lf 14966579351) (lf 14966579351)) (node (lf 129207314784459) (lf 8634058121173113978952) (lf 129207314784459) (lf 129207314784459)) (node (lf 3309867) (lf 108861718052886) (lf 3309867) (lf 3309867)) (lf 123154362990688))) (node (node (node (lf 1105927) (lf 8265123213309972791320) (lf 1105927) (lf 1105927)) (node (lf 129205167022243) (lf 8634103141776224976940) (lf 129205167022243) (lf 129205167022243)) (node (lf 14295793812) (lf 128649974825046) (lf 14295793812) (lf 14295793812)) (node (lf 83571943735320) (lf 7453250308979743342630) (lf 83571943735320) (lf 83571943735320))) (node (node (lf 2214731785) (lf 8043645193033766928412) (lf 2214731785) (lf 2214731785)) (node (lf 1507476) (lf 8265006138411358617658) (lf 1507476) (lf 1507476)) (node (lf 16108036324) (lf 127555697967112) (lf 16108036324) (lf 16108036324)) (node (lf 9329115176) (lf 111063828348996) (lf 9329115176) (lf 9329115176))) (node (node (lf 828750302635262088) (lf 116553870131240) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 117111747289283) (lf 8412670166292385923136) (lf 117111747289283) (lf 117111747289283)) (node (lf 15973728446) (lf 84672327663636) (lf 15973728446) (lf 15973728446)) (lf 1026930675263766600)) (node (node (lf 106113677910169) (lf 1080992560946429992) (lf 106113677910169) (lf 106113677910169)) (node (lf 114912724082885) (lf 1080973869785677896) (lf 114912724082885) (lf 114912724082885)) (node (lf 3277119) (lf 7305649328194964455450) (lf 3277119) (lf 3277119)) (lf 7822122132363240767512))) (node (node (node (lf 900803497552822404) (lf 85765531172892) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 95119232770189) (lf 1026926274868150326) (lf 95119232770189) (lf 95119232770189)) (node (lf 745549) (lf 1080983765390327898) (lf 745549) (lf 745549)) (node (lf 83571944243224) (lf 15570616358) (lf 83571944243224) (lf 83571944243224))) (node (node (lf 1812127763) (lf 900805695434719260) (lf 1812127763) (lf 1812127763)) (node (lf 1414164371814629402) (lf 918836585410691130) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1925349) (lf 7453160222693544607756) (lf 1925349) (lf 1925349)) (node (lf 105562176487478) (lf 130855843250256) (lf 105562176487478) (lf 105562176487478))) (node (node (lf 1286173) (lf 102262634922024) (lf 1286173) (lf 1286173)) (node (lf 56630687899719) (lf 8412724209487914467392) (lf 56630687899719) (lf 56630687899719)) (node (lf 3195149) (lf 6051225692985136201750) (lf 3195149) (lf 3195149)) (lf 1053954472319729740)) (node (node (lf 8265006124671624741008) (lf 8043618180232095678508) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 7449731147) (lf 8855419052257054507084) (lf 7449731147) (lf 7449731147)) (node (lf 3318163) (lf 6272631663363885400096) (lf 3318163) (lf 3318163)) (lf 83570937102360)))) (node (node (node (node (lf 1138823) (lf 7527109335172172431384) (lf 1138823) (lf 1138823)) (node (lf 1026915284114751620) (lf 7822338316140471222316) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 123709085573325) (lf 8265123246295321624660) (lf 123709085573325) (lf 123709085573325)) (node (lf 3457393) (lf 1044943975939096608) (lf 3457393) (lf 3457393))) (node (node (lf 112710479093893) (lf 8264916049926136627228) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819226795) (lf 116554004594742) (lf 12819226795) (lf 12819226795)) (node (lf 53332689952801) (lf 1044917586049024008) (lf 53332689952801) (lf 53332689952801)) (node (lf 1008892087766876188) (lf 1044943977012838448) (lf 1008892087766876188) (lf 1008892087766876188))) (node (node (lf 7822122132367603810436) (lf 8855419025868775440412) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 864796144299262110) (lf 8634103149472806371386) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 16040943823) (lf 7453250294686092181516) (lf 16040943823) (lf 16040943823)) (lf 954865384912748602)) (node (node (lf 2214846487) (lf 112157031759912) (lf 2214846487) (lf 2214846487)) (node (lf 128107132035209) (lf 954873077937373256) (lf 128107132035209) (lf 128107132035209)) (node (lf 3244321) (lf 93468555034646) (lf 3244321) (lf 3244321)) (lf 9329115222))) (node (node (node (lf 4630618117) (lf 8855337958876459368472) (lf 4630618117) (lf 4630618117)) (node (lf 1333091880732508196) (lf 1008900880974135340) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 8855446076609772716176) (lf 116556286443604) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3219847) (lf 1044931881579446308) (lf 3219847) (lf 3219847))) (node (node (lf 1695883) (lf 7379535384781250838556) (lf 1695883) (lf 1695883)) (node (lf 106114751766673) (lf 1080987063388209206) (lf 106114751766673) (lf 106114751766673)) (node (lf 15638241477) (lf 1044925282630533128) (lf 15638241477) (lf 15638241477)) (node (lf 116557561364520) (lf 13960151120) (lf 116557561364520) (lf 116557561364520))) (node (node (lf 1261025489527685140) (lf 918828887084204072) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 106115221553312) (lf 7822338327135587500096) (lf 106115221553312) (lf 106115221553312)) (node (lf 132506789224625) (lf 114358605185036) (lf 132506789224625) (lf 132506789224625)) (lf 105562176798784)) (node (node (lf 35736342732825) (lf 1053962166686400552) (lf 35736342732825) (lf 35736342732825)) (node (lf 8043708269824413548682) (lf 1008916274539659336) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3522861) (lf 15570485270) (lf 3522861) (lf 3522861)) (lf 1080989264223535204))) (node (node (node (lf 581639) (lf 981868289704280088) (lf 581639) (lf 581639)) (node (lf 8633913990596238000266) (lf 1080958476085936172) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1540282755446358038) (lf 8412724223781565628506) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 83566507786247) (lf 96768163708966) (lf 83566507786247) (lf 83566507786247))) (node (node (lf 5436219409) (lf 8633941003393546321948) (lf 5436219409) (lf 5436219409)) (node (lf 34638307680279) (lf 7527172404258653405242) (lf 34638307680279) (lf 34638307680279)) (node (lf 131957033566408) (lf 108860778528776) (lf 131957033566408) (lf 131957033566408)) (node (lf 900814492802809900) (lf 15570862148) (lf 900814492802809900) (lf 900814492802809900))) (node (node (lf 102815008792731) (lf 128649974431784) (lf 102815008792731) (lf 102815008792731)) (node (lf 125908377215173) (lf 954868682172563520) (lf 125908377215173) (lf 125908377215173)) (node (lf 3318163) (lf 6272640663966070390804) (lf 3318163) (lf 3318163)) (lf 1080973870792310856)) (node (node (lf 106113677893785) (lf 900814488306368556) (lf 106113677893785) (lf 106113677893785)) (node (lf 13758980237) (lf 954875278034370636) (lf 13758980237) (lf 13758980237)) (node (lf 3440961) (lf 1044926383350136858) (lf 3440961) (lf 3440961)) (lf 702645112806801432))) (node (node (node (lf 221195) (lf 954848888546983964) (lf 221195) (lf 221195)) (node (lf 11879686285) (lf 918844280247222326) (lf 11879686285) (lf 11879686285)) (node (lf 794653) (lf 1026943868396666976) (lf 794653) (lf 794653)) (node (lf 83571944390680) (lf 1044931881982099498) (lf 83571944390680) (lf 83571944390680))) (node (node (lf 1220629) (lf 8412634117704157593628) (lf 1220629) (lf 1220629)) (node (lf 12752216218) (lf 8043735281518988918842) (lf 12752216218) (lf 12752216218)) (node (lf 1974477) (lf 6125012663782550487052) (lf 1974477) (lf 1974477)) (lf 116557292929078)) (node (node (lf 15944730714125) (lf 1008911876090232872) (lf 15944730714125) (lf 15944730714125)) (node (lf 113812943986883) (lf 1026926275002662976) (lf 113812943986883) (lf 113812943986883)) (node (lf 3162383) (lf 7010456384819777716246) (lf 3162383) (lf 3162383)) (lf 981901276328181844)) (node (node (lf 2885984291) (lf 8855274919476792344620) (lf 2885984291) (lf 2885984291)) (node (lf 14027448519) (lf 8634085144969901506636) (lf 14027448519) (lf 14027448519)) (node (lf 3375461) (lf 6494001599448057430048) (lf 3375461) (lf 3375461)) (lf 7527046284777389129752)))) (node (node (node (node (lf 1204363) (lf 7822284261949826400280) (lf 1204363) (lf 1204363)) (node (lf 56628540203047) (lf 918828888829296684) (lf 56628540203047) (lf 56628540203047)) (node (lf 132505178579145) (lf 8855419056655101018196) (lf 132505178579145) (lf 132505178579145)) (node (lf 3391859) (lf 828753601907441700) (lf 3391859) (lf 3391859))) (node (node (lf 7527046280383705464964) (lf 774704905868115996) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959783715651750) (lf 116555078336566) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101313232) (lf 6272586614173472079880) (lf 15101313232) (lf 15101313232)) (node (lf 1080949681536499740) (lf 15570698288) (lf 1080949681536499740) (lf 1080949681536499740))) (node (node (lf 84023517438318590189256710) (lf 8634085118581622439964) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 175926223028256) (lf 1080966172667330618) (lf 175926223028256) (lf 175926223028256)) (node (lf 62129856716849) (lf 7010555458514021908492) (lf 62129856716849) (lf 62129856716849)) (lf 1008908580172857402)) (node (node (lf 6375596055) (lf 981901273039798312) (lf 6375596055) (lf 6375596055)) (node (lf 1044945627757707400) (lf 954873079011115080) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 3162407) (lf 1044931880639922198) (lf 3162407) (lf 3162407)) (lf 1080983766665396314))) (node (node (node (lf 11074084997) (lf 918817894920978456) (lf 11074084997) (lf 11074084997)) (node (lf 90067113590792198824411146) (lf 8412697176895033917484) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1744981) (lf 1008926169741606998) (lf 1744981) (lf 1744981)) (node (lf 85771235328007) (lf 108862657576996) (lf 85771235328007) (lf 85771235328007))) (node (node (lf 1433759) (lf 8264979100320919928860) (lf 1433759) (lf 1433759)) (node (lf 1080969475564880044) (lf 1080989262411497526) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 127558718357668) (lf 1044926382142177288) (lf 127558718357668) (lf 127558718357668)) (node (lf 123154631229480) (lf 127558248497246) (lf 123154631229480) (lf 123154631229480))) (node (node (lf 101715094462613) (lf 1026915279751708712) (lf 101715094462613) (lf 101715094462613)) (node (lf 13624729795) (lf 8412634137495366893632) (lf 13624729795) (lf 13624729795)) (node (lf 3080313) (lf 5903633724897170210836) (lf 3080313) (lf 3080313)) (lf 1080969473014235200)) (node (node (lf 53330676293657) (lf 1053965465221333032) (lf 53330676293657) (lf 53330676293657)) (node (lf 8634058124478159274122) (lf 8634103157169387765832) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 3359031) (lf 6493974574551758274586) (lf 3359031) (lf 3359031)) (lf 9060679782))) (node (node (node (lf 1630343) (lf 8634103130781108699160) (lf 1630343) (lf 1630343)) (node (lf 24741897609229) (lf 1080958476622889004) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232909840411) (lf 1026940568653824090) (lf 52232909840411) (lf 52232909840411)) (node (lf 864774700399067160) (lf 104464745218086) (lf 864774700399067160) (lf 864774700399067160))) (node (node (lf 14026940557) (lf 7822320292945868685340) (lf 14026940557) (lf 14026940557)) (node (lf 1396146124410372118) (lf 8633977048683239768122) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 1630363545429098538) (lf 1044949471886704648) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 981879286095626284) (lf 114362497499206) (lf 981879286095626284) (lf 981879286095626284))) (node (node (lf 120409073885339) (lf 918836583665713192) (lf 120409073885339) (lf 120409073885339)) (node (lf 8412670172896167502018) (lf 105559962075200) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 3547567) (lf 107762072190996) (lf 3547567) (lf 3547567)) (lf 954875280248963148)) (node (node (lf 123708011454621) (lf 1026915279751790636) (lf 123708011454621) (lf 123708011454621)) (node (lf 13758931085) (lf 981896874993303628) (lf 13758931085) (lf 13758931085)) (node (lf 3162439) (lf 7453250302382673575962) (lf 3162439) (lf 3162439)) (lf 864774695634141208))) (node (node (node (lf 1269899) (lf 1026906483658653724) (lf 1269899) (lf 1269899)) (node (lf 3288719399) (lf 1026930672914726966) (lf 3288719399) (lf 3288719399)) (node (lf 1826911) (lf 1080987063925211232) (lf 1826911) (lf 1826911)) (node (lf 774704906874748956) (lf 7453340383171314171946) (lf 774704906874748956) (lf 774704906874748956))) (node (node (lf 10182981044251920580612) (lf 918820093944234012) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 35738356244535) (lf 8634031091878768312378) (lf 35738356244535) (lf 35738356244535)) (node (lf 1679533) (lf 7305604284502109274124) (lf 1679533) (lf 1679533)) (lf 123154362794038)) (node (node (lf 2214830093) (lf 918844280247222312) (lf 2214830093) (lf 2214830093)) (node (lf 113263053914246) (lf 1053947873035337792) (lf 113263053914246) (lf 113263053914246)) (node (lf 3326223) (lf 7305631311597431685142) (lf 3326223) (lf 3326223)) (lf 116557293076564)) (node (node (lf 11476983971) (lf 864785692227010604) (lf 11476983971) (lf 11476983971)) (node (lf 14966972619) (lf 1026932873280389196) (lf 14966972619) (lf 14966972619)) (node (lf 3359079) (lf 6494019613846566944800) (lf 3359079) (lf 3359079)) (lf 8633850929201975492632))))))
set_option maxRecDepth 524288 in
private def p22490 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15bc2ca46379e9a03f2308c25f0c21134628e84d08c6b0fdc1bc460f8a62036c30745cd804e0d8a2c9c5770b2510562bb84148a7b173429e4145828a3d6a316cf4f0385189619d837e8c4700fc7ad45a38b4616aa310c3f706fd187625d83648c33037c1ed809e8c2300d40fb808d1ef609020a0c0e1028200f47ad45af84fe08bc2a8c0cb006a09842a845a38b423c32183c5a30b5e0c1a307c3dd0861154603a8f6680af01d42a8400580ae0012306c1971ec108fe03c823e8b4b065c2d245e780ea179a033c05100cd018e028806280cb0144032422180aa0882048c0750121090603c824082ab01dc0aa437580ae0dd2046c07501190dce02b8372844b0154112422380aa088a08fc053023d04860298120823b014c08e408f80ea023a121c0790485180e31686208bf718b430145f58c5a17ea2d9c6390b65002e312800a8b0718942c145778c6a15da2eec6350c1d176e2ee85da8b9b17742e645b78bba16da2f9c5f50be5181e30c860c8c0b186430245e58c3217922aac63b0aa917fe31d86068be318ec2ff45d38ba617c22f4c5d30bd1166630885988b3b18dc2ce453d8c4614f22aac61d0a79002e2aa800a8383033c02881c09e8701440ca80d1026a08cc016817103813c3602a8f42844f0174113429581020a5221bc081086d3c2627d8f08876f020c1db40a380fa028a04fc07d013d0ee604183b8877b020c1de422980ba08a2115c05d04550946040825084a7020412942558102095212bc08104ad04a602d81288257016c095406b80b201aa038c05900e1027603e809c813701f404d40a180fa0282093c05b024d049602d812480db0164036416780fe059a0b2c07f02c905ae03f816a86f7017c1bd437d80be0df21bcc05f06f1048e09f81229e0b0cfc78645e3807e3c12116c05d045907060e08062827b068c02d813d1ead0a7e28c829e81f7034407d85e29f2703442f14f9189f6085a2f7c07d013a13fc04d45ad89760d8a1bfc05f06fd1446288854e8b2316b42c845d18bde174278ac03f1e293e3e03a80cb04c200d40464f8d804a0d9a7c5c07f03563e127c4c059007e01b27c3c03f1e0d3e1607583f901892f7e2298bde8aa3154404845df8bbe158a7c1c61b0bba176c1924f4385063d0a7b1c081051a03121ddc0830775029e0538f63023d0efe04183be9ed3017414780c4800f0b6400345e78056024220ac5e708293d267a480a68aff15fc05345778aee029a30fc6390c3e14f27aac5370589173e0288231005e018a2ddc5670b75169609980cf046609fc003c0510b9e17bc2d28221000e000c7aa45cf80a215ac2c58f688b5f18442e7457984b20af22a9c00b014e15e42a945818bde16ba091c0f1024515462a880a681f7160407d4f819ef20c920e0cf6d038108fe174823e8c2f017430b4f7f80f208fa11bc2370b4e18ba7bec2a30649171e31c85c68b5b18442d64f7b8b5e17bc2ba455780fa037413985569ef318ac2eb4f7784060b42113c28f044d169e30c85a69eeb0b8c4084069815a02e40344617851e185a315c62d0c5515f62be80a68b8b04241674561863a15842e24f7383be0cd27b8c3371e7f036c79f4f6f8046004410b82d08b03160431b85648247016c0d681228b5318d42d445a18c4a16827b6c5970acf18942b345e380aa08cc2f14f4b8c761712788c03d1e21178e01680628adf18dc2b7459f8a7a3d2c2fb4557808a026a2a8c5770c6a15b2002c59f0b4a15442ab85630bc600122bdc57b014d001600280669ed7273c11e896c9ed3018c000811c9ecf0234156856f0c6e16e2034c03d00d13d967b180a68b1318942c44f638b1218942bd45bd8aae16f2002c00506e93cfe03e81871e7d161631a85849ec3014c01780cf0266018c7a0c0a71e82158a7afc05d044d3d4e7a9859e9ebb18d42cf4f5b80b201a22efc6350bbd15e631b85788b27164c0e14f499e9215f20b4c07f02d13d6605682bc9eaf03c40914f55823a018c2c28f538c6a158a7a8c1c11e9f03ec2ca8f4d8c6e16027a5c63b0c393d160408f449e17020c7854f4984423d1e2ab85a48c1318e43044f45852e09527a1c1f904413d0631a85769e7f010c04d4f3d80ba0a6c30bc1fb044d01be02c806e8ab7156c30b439380820e4a0b6c07f02d9170e1a984468abf157c2e14f3b8236086c6c84f27821205222eacf270b89156631585590bae0c7222ac36f08a915862b085d49e7307f402282169e6f044c2244f358baa16fe31d85be9e67042c2244f3185c63cbe08782ce9e5b046c16e46218c4214f2795c48b1e49163e07483368abb15742c74f2980c23252793c63b0c4d17b631d85ec9e4b0aec15a80c49e4702540ee818c9e43076c04a818c9e3f046c22b4437852e094214ac29504a510b621680b1086d3c760fe82fa9e370bdc17d8f19810207f414b82529e2f0c3417b4f1580b2038c0344f01867e3c02789c0b1018207a2788c05901c205040354f0f816e02f40144f0d80be0ff41bc4f0b87fe0efa784c4f709fe2942783c0e100b2051c03441f1815602e40f641eb83e202b40f54f0580b2038c0364f0381ce0cb41624f0181060ff41db439380b203941c9806c9dff085410780288a8315042598efd8c5217e631c85f89df7106421480c49df30a9c2924ef785920bfc176422d83fe0a541164ef5854e098a1c5c36f0715) (q (ReplayFast.packedGroup 6 0x1e5c16084f70d1d051600f8189002e05143b687670d2a1e7411e87008edb007c00b8259016a02a4007802109de13b4278821705821d9c3cd879f0ec91d9e041807f090e119a380c08120121c040b981771aa11c06804807d0102339c0b88d028cf301f40408d0902e637ba0a2c7b90152051401082cb016a3d7c03e807f0cf21a1435486fd02a61c0437a808b191a33d2380c6a9016a00847af8259015213ec27884f70e0a0b0438046798f7202a40a282cb0ece1b0c3b6867909da1e7c34786b30eca054c10286ec8f3f01f423786950f3e1aec04582a5040a342a33cc083010201fc380867d0d761acc36481530cf11db63618259059602a40a287b90ece02d403f8327058214cc27687b70d1e1acc3b2876d02a6402a3dbc08301021edc11e87970f12081435d47b780fa01fc34e86c90df21e96045820519e91b0e12c82cb015205143dc8767016a020c04086c3064e0b0427a84ed0ed61e6c3cb87b28d871d9c03e807f066a0bf43d284ef09da1dac34c86c30f361edc0458153054a33ea3d2c07d00fe1e9411e869d0d921dbc37c808b0dda323667b823119191e96164877d9f5a0bb23b3c259016a02a427d84f109ee0b043b387010d3211c43cd47678cfa11c435d47018102081437686f9047a389c65682331c391be6803869c802f01f403f80170d6f077c0c640178152003c1718f5b016a00847af80b70166005c03e807f0ece1d84790818f0f860cb4194811309f61adc23987010d7e324c3d246b7816a00847af86b70df21df4649c20519251d9e03e807f08f211d40c781130ef11d8603e807f0ece11cc0c781130ec1324e04086ed0f120ba47108cb3046638ca3c4ce291b0a0b6470e47878f0e1e241948d448f1334f467281731a7d1e1e6a182e91a791c9e16485bf1e960bbc0a98f2d0f110626393801f03121e1c35281530f421ee6041807f08d11e5e11e83ab1cfe365416c8e4e8f0f01f403f818d031e077c3d8811308e61e1a389c4ab047a0eac27046ed80fa020403f8cf51b9209746e541898f2e1a9438980b500423d7c0c486ed0d9f1f0c03e808100fe09ec196818c83131b3c054800f03121ee41718f5a83131f0c03f8ceb03111f0e03e807f0596063a33cc23d0756377a0c4c25900fa003c040802100fe0b8c33c82cb042e062427783290f8608f46ee4797801e0204010807f193a09643cb8c930596085c27787c3047a3774194900899271e5c64e80b500423d7c17186798d9e02a403e800f010201fc33c8f5b0f7233d46e68d6f1b92326c12e8327065204cc6df47b9810201fc10287b909de1f0c11e8c9f0462374a3cbcc9d0e2602d4054800f0102008403f87971ebe1b3c67582050f720b8c2778f5b0f86324c11e8dd28f2f0b8c3cb4c9d8e260b243768ca105c63272675cdc705b235ba64ec6ed0e2602d4054807d001e0204010807f0cf21e5c13d832d1eb63d7c3678c931b7632740998d7099270b6464982311add1e5e05a80211ebe1c4c03e807f05961e5c1968d4b05b234f46b6817b19d51e5e36780a9001e3d6c33c807f0f2e046c6b88c93046635d2650c0a900fa003c040807f05de17242fa82e30cf2328413d84fd09e6080c3dc90050f853286193832d1aee3d6c6e081331941403e01580629a9701f403f8dbb1a9605ec67b4607847a0bc426f85cb8c0e172a806c2051f99402e10d8dd6a01301f4040807f19f236f40bd8d4c9fbb3f7429f500782a61e72802c4ab0965400e2e385c08abf0b7429f855f0c6540062f183369bcb020403f8de51cf60ba47514fff80fa01fc0c7401f803e02cc0954ffd82ee341a7fdc9a3131e0d1c4c04ff980f209f42be4ff781d610ca7fac1a905e605927f9c0e7034a03127f8ceab07123ada7f7c28d04d23fb60fe82509fd703843114fe9807e01aa7f3c4ab0a813f9625a8fe39dfa14fa7f0cfd7018a3f7e03f82fa8ed33f7c3a183490ed13f7e1a583450e9d3f762918fdb8ab618ba7ecc4eb09e20eda7ebc081052e0312053c053014d0c1e0fb825f1efd089614281f905b20c1c1124fd5834e03d40954f6588060df2090c1971eca048221bc2f3086d3f4e13b82c781ba027a15fc2c7015e0afa7e8c279030e0b4204cc09903213f3e19b8f0d094d3f3625484b29f9703cc0b2436986a6113a1afc35f002a0da27e4c55b0a493f1e06f809e9f8b0b8c1694fc386ae113a7e0c427094d3efe0ef83329f7b0ebc2314fbb82be11927dcc6290a7d3de60d984a08a2b145406241dd8a7e3de418f41cd83ba07340624fb782260b427dac2991f6707f41294fb18a7e3ebe315860a9f5b17247d5c62b0a7d3ea625584e087df01ec1f785769e433c84062807d03193486023809c8bc315bc2f045df81a6031c0688d2086eb0dd42ef80669f4f032c1e4803700ad3e96018838506ea177c0324fa39d2a3e861c28e9085230a441938f549f3f0a4c29783fb0a353e7603f848b090e031400c81669f37069c07a81649f33013410b802702260d9a08ec19d05b204727cbc0f3034206040b24f49819a00dc1e680908b47118c0b4419b8582030c218407780ee0154143819b1e91090e14181f905d20b642d182429ea707d42e78f5304413d560758f549f2b100c1bf4f67835e04927b0c0e3028b00f40a24f5781ce14d42184f4f86160312786c29103623e121b9c33906e518ee078812a8c73) (ReplayFast.packedGroup 6 0xe0c1c3838100b21de4669477d865207ba3bcc35b09ad1dde1c3877380b2338a1d4c38700b20ea46714445803a003427b84f506c50ea61c1838700b2334c1c0801d001a13dc25b836286eb13dc27683b8801310e41d484448007002400183748edf13dc27887c08edb0ae419b476b822607a2382c7050d691c8e11882330e460cb471a433986723e923b2c22f046233223b0c05f00b636d476f82d909863b142a68eee8e4f11cc35a472380b6016438dcd8b196a04cc6fa471780ba016c02c8cbd0e1f36440998dfa8e0b1dfc10d86f68e031bfc3d3821b0d791b3e32786cf0cb11bf602c8ce08df308cc74e46f5817a02ac21a8eea885f02f4055843509ee10ba376c0ab017a14c421a46e3845e332a36fc15f03151b6e16c8e0c8d9f086c33746cb861a0cd2364c05d00b2337c73582311c891b1e337866106de199a353c64f0d72046c35346c3846608c471846bf8466193a054c0bd015602a2002c00504451aee79a831e8afb014c0cf857c8d6f012c1d083628d67036403646a9837e0772352c1e5084a128a350c0e909411a760c6819101e605b234cc6290bf212c2310c39f0c420e8a34bc03d00dd1a561a4868f895612c2343c34709611a160c6818b0086027a33ec10705a119e628284ad09b919ce0088f8c8cd7081415182668c97011c05140b7802e13e405b84fd099d02de05a80211ebe005c27c800f016e1c3c365863f0f7902de00b84f9001e192c27986c7016e02d4364851b0a0a3b02325c01709f2003c05b80b5010602043258e7d1d6a13cc28d87bb09b63b02325c0b5002e13e400780b70c9613cc28d464b816a00847af863f0c963b02329c5f50c29192e28284f30e1518fe10d8e5c810f0d042254017810e005a2f5c357073d154e6cd8e5305b23a1a22ece7d1a5a097474743a98bd617b422b43a783c60cca043c3a7010e0ea43b387a08753007c23886a4874f021c3d887b908d61e82175c205096905160a28cf1078633b20a2c3c5079236a2054c52b086902261608336810f003c0448087028a02a434287b90dfa054c03e808100fe376c67e823d01161c2c27886f481530224043800f028a0bac238800f0112021c0a282eb0f721e6405481e30cd637943dc82fd0e4e189c2a140a9801e02d40548337094e14d416042eb8f721a54007877d0106020403f84f10d3a08f46ed845d1cf10ba60f183368433107425341898a06153a0a2c073003e1de40a287ab09e211e43b04145810208f473d408788ee021c3dc807308d61a52043c08300fe11cc23584690eed003e0c4800f010e022604486810f7211c436f4089803e01cc37184730db5021e0438089054213f436784ff09e605143dc847d08e21d920a2c6990d1e1a7429f84ab0c5218bc2fc855b09620f2c292408989f20cb403e807f09fe06343b9847d0d41021e03e808104f613fc27984fd04061f0c29f86290bf2021c802876b08fa1a62043c0870d39003e0078017802e007c391807308e61c5a039c07d00fe044c0c7401f80fa01fc35b40178d0e005c23b8722802f1a1c23887670e35003e00f801704b2003c0108073065a0ca47838145043208f43ce80890dd9086605a80211ebe020403f8d731ba637646ee8c9f05b20ba20a2c00f1e0e0ca41968017016a00847af8081028a086417583a9074e32e411a8e4a875319f40a987b90d750e9e118822f19810bae05a80211ebe020470e8e270f1232b4174c2330d5108660a2800f1e0e0ca419680b500423d7c12c807d01020b2c10b8f91097213d410c82e91a3601f4040807f02ee022c3c38d5705b21bd2174c0810cfa1a841528e76843301f40408d591ce6393468a8cc302ee08cc33e414586520cb412c807d001e008411e82e9028a1db4044c21709de022434e414584be096c68f4089801e008410b8f9109de021e23e876e80e7007c0c48017028a192c175807304060b2c38086850a860b2431485b30b8e098c17682a105fa0cd2039c64b05d61acc039808702a61ee423b8798810f020433e86970d420a9429f8dff0c5e12647e440738d66192c33982eb016a00847af808300fa01cc04084f709ea1be436186531c4e19e47168d091c3a37bc6c2827f0d0a18fc33e868f074e0ea40438089032e03bc10c85528d67192c17580b500423d7c12c80a901020c9c16084f509ee1b0c32987890cf21a12329c07d01020b8c102867d0d7e194c35981b90116340a361c0b500423d7c38286990d861c02339c259016a02a43c842eb84b202d4054823d05d20bac339879b0f2313b416087908f3708f437c47918f7213b4277879109e21a3c0a987648f2311bc3cf879a8df3020c03f84690df119ce0078021042e0b8c27786730e16157c08d87908c970964054800f004201fc325823d0f4a1e74376821705960b8c2778f5b0ce61a743d581b91ada35240988c988f4b096405a80a900fa003c010807f058213dc27684f50ede1a7436482170f4a1eca325c0b500423d7c12c80a9010601f4040807f19f235cc6e98ddf0c9637241308dd9064e0b0429a8ddd09ee378416c83c50de9192e040807f1b7a0b2c17187011a9a04bc325479d80fa01fc12f825b19f51db6686825d1c65051600f8189002e051423880b500423d7c342876d0d3a13c43bec46f0d1d1db6164823d0eda0bf43be4797840a40123b6c259016a02a40418081066a))) (q (ReplayFast.packedGroup 6 0xf4c23f805d00b60e1c7348db51d360b2c0008e43093e1e92053c38100b60fbc053838507da32846d543ed8072029c1c0805707de0e141f68453070232842178fa087db01746508e62814f017c02e8e6500be016c6d7805707de0e0402f80a719423e8a053c039033e0fbc1c080bd017602ac02f804f003609fc05381331c2a32847728ecb0a62183c3e0843109fe34c476e84f107da094c7d3844584ba3a0a053c27f07de08cc0688039033e015c2b480a708fe001c1c0805f1ac63b0c25081430652197c22285311dc9111605e80ab086213fc64e8674814f0e04376844480030fc4027819f08a61914068823304fe15dc05385630002018a222c05d00b61e7474f8e6f088a36da2b4c3ef00be015c01c805d00b63abc6d08e5b1d1a1116229842f84661ae21f7c05700720e0405e80bb0156017c02d8059001a006c6648cd7192a114c3b98531086213fc27883dd0dba094c6478f911931015e02c80571922015c1f583810f320e146508d5e87d7017c3d087b51ac5015e02c805707c7333402f8eaf07a60e041c28ca11d550f4e02f87791d5e0e1c75b405780ae00e2161c1190ee504861c28ed680af11fc1c0805f00ae12842178121191a14cc772811906d904861c0842f064e0b0c090836d80b601646558cdd192a125c229878a82430fc402e805b009e0e1c70c8e691b6a3b14067813308a6191409042c38702017c3b88ee482330e1c7764057817a02ec05c80ab02860cb40f7849f1eae14d427f82c280730e0405d87b30072015c1c3838502320db47688eb7094e1114781436d87020e14650831b817a02ec0558ed70a6e070e64f8430823300e402b86c70f6604641c28381017a02ec055805d00b6013c00d8ca11daa36ac76b8e631f42127429887c101a209fc70884311d9e065c1e084ff09e20f741f582531a5e324c7404119870a0e1c1c0805d00b6013c00e800d1dda39a47688eb71b6a3a6c25382cb01a208cc0a184b71c860d8c01783c109fe0f7c69b82610232168202bc6c70f6600e40e187b700be3b941c080bb00b6013c00e800d1d5e36bc76f838901a63b2c16584a71c7e050c0178445096e3c0c1b18e9507820f5427f83df04fe3b7469883e300ad070e02f8ee50072016c02f8daf0f661b1c64d849d1c2a04cc067805d1cca3abc37a81c30b9e0db20e1c05b00be36bc24e8e15032e04cc067805d1cca02f405d80b90156013c00e85630ad216640e181c702de0c647aa8e9504fe0c6c761854d090e3e747738de907de05cc76e8d3107a60eda650c0bd01560f642228430993f13fc1604c938056324a64ec2a70ca9326e02f8ee286db0b2c71f40398f661b1c02f805900720db466b405784c2046402b436d8ef201641c080bb00ba016c027801d001a325465e8cdd19c60e0c66982cb196a07d42538143088a12dc781836319920f041ef84ff01ae09fc1178c8f006a09841b681198caa046436e403980b2333401c8c9a8b7316742dc4c9b81560e0405e843100b214c467146fd801a13e47e340398f661b1c37e83d90071168613f81f504c20db602b809106da15c42d0822280730b2c21183c1093a0e0405d80ab00be016c02c804f0036335c64a8cab196a334c0cb803919c61f0427f84f107ba336c1608253191e0fac6648c9b0192326402b4c9b80ba016413f827d1971326612e826119591e4e3c9872f054e1b72649c25d00ad323605d80ab05891f0e3b4875f068e1dea3e0c0bd015614c41e884308f7b10c427d84d68f77007400687ba8f671ecc37a87a706de1e2a3ddc36509f60d822d7c0b90156017c0a181e903de05bc0c383190b5e34c23d9c6f50d8e1edc02f805919ae3abc16587b31c7d1ede02f805d1cc91b1e02f8d631ad61e841c086c70dda1ed61c38d648f6708c435e46c787021e841c38d691aca016c02c849d1a8e35540a481330d8d1ec629f85550c4d1e8602c8c908deb125437a477980b23332371c6e3197d1bd637a87790f370e0421747798752016466e4771817602ac29984d709fa0b0237ac79b0ef21dc41d483810f42151431886330be6176c24d84770596017437a879f0a6216923d5c4a909611696067805d00b636d47348eeb1c8604cc0cb802f03ea018c0e085631eba169418e8287000d1bd606780bd017602ac02e805b0dea10d46da8e691c8604cc0cb802f046207d403181c10ac60c647ae85a5058a3a6a2d2c05d1cd2016c6da827f0b4a1d8411147a18ef21dc41d48381017a02ac02e87a1086a39a41658e4304621b323d2c05d1cd209fc118805b1b6a02e4055812d026638640f481ef02de061c18c85511a6d1e863cd87790ee20ea43d040a99da202a476c47a180ba0b2c366879f8f3e08c411a8e690a6e395a3cfce231c8608cc29b8e348f3b017c772479b87020ea42178eec8ef30ea41c08779085e359a3bcc3a907021bb46b2477187520e042178eb68edf3ab41c28eb08c3b0074006861c8817102c6e181771a09102e0bd817119fd0ea63bc83810822102c1d4805f1dca0e24765879b0ee21dba3cdc05f00ba399400e800d06c612ec71f82310d611dc627d84f50ee11e6602f8d628f2304cc6a3478980be016c6bf81311aa51dbe27b876f0f8a1ed43c3c4ab0d331a642a2412185b20a1c090477987521dde02c805f19ad0ea620883a90eee11cc3c147778eee10441d4840b0ee2) (q (ReplayFast.packedGroup 6 0x78c250458d8b1a167447884751205167623b847d17a5163623c847308f623d22c5c90d08fa2f722c4cb3708fa23322c3c3f5093d161606f809c8b07140c17e854e8b03058c232457d87ea0ee22bcc39900820e822bac1bd036e21622b8c11b0abd0e5e1cb88d28ad73e5c250456985fe07722b2c0010eb5158e00087288a1f00043a944e19f0214fa268c4ad0f61126e7d8867889070c3418d44458bb60c7220ac0d7082910de7f88ccc841308240a6442f9f9a2c3a205c4ad0a790fb61b784c487d7180c30584e087c7107424f43a986923f921cbc1b910410db6000868886d700043a3431b800a153a112c19d04490c160d58f9c83eb101c0fa412182423b9211fc285047d00ce019842e858700ec35942af85220abc04f42bd87760ee40138fbb04ad0abe009801504a6030c1dc40038986000a14ac15f08cd0a4605780b104a6009c1dc428f83be128a143c5f5096509fe147822a83f707ec11442238a4a08867ed8544841304a431d814e800b100414c84e90a35000e001800483ff11b423d847911e503ee07d8ffd1b8907d61c382868233338c08c8ee482ef0d2c1a4897e82e3223c44c834b112104760fe821681ff06ac7e540e781ca0e5c03540a983fe0a52048c0e7011f0af427c82c480eb12a434c400788660e6a000c05b0702001c0008075070a0e1c6d58ca11b6901d602d8059192900e67bf85811ff1000601c80ed0122001c07b838100ba016c02c811d005a0e141c3813100020b0c7348ed1011e05240bb8e9b01a23e4c119827f0ac615942c28f5d1e9a03fc7218f5303ea088c03a87611dd5023e0548007023a0e1c00082c30072024405d84a7011e0fb474d408f80ba39a409886be800300e408e813101ee016c02c80010292199c01c811d0262001c02c80f700b600040a4863d070a0e0402e804f06d6023c731831b1c223e8406781970ad103ee0bd81711a01000604780a9093a00e408e8131000e0e141c0805d1cc63b5418d80011f4102a600380a90702047401c8131070e00b4076809101ee02e4055805d00b6016433b81490f360b0c734820903da05bc3b880fb1d35082602e8e69065a3a6c11986cc81530e041048007023a02a46508120815302f40558381041210d428e8039023a04c40038387070a017429b82211f42398c0548f9304fe0fcc26185630bba143a110c38119420826003811d070e0e14768805d1cd20b0c01c80f707020824229853f0c6218cc22485f30bb6187472182310d7a01747348e430462126c23b85a4841300e408e8131000e0e1c01680ed01ee016c02c878b0cce15140a48631036617cc24d807508e611dc31b858682ef02ec1f6411d80b2001c1c0811d19a60e0c66e836d19c504761c0803901ee11243dd40fd80b63682048c05907c5023e1c08ca080eb067c229811e800f017c757800700be0a4474a838100ea00e43bb802d00be007400680d10b1a04c4076808f0f3a1edc119827f1f2615942b58f4d0b3a16f407f8e3f03ea02441b284af0415024604880ab001a10fc1ad80fd02de026c12c84d1055d0246055801d001a02741b0816f0905023e02f8ee50b1a03b409880d1005a0e0402f87b704663e4c2b185650b0a15bc7a6859d01fe38fc69881f5003a00340478261078208242578362811f017c00d808f012205dc110825904ba04746e784371c5503fe30e843f01fd047602f805b1b1238ec076811c80eb017c77280070eee00e402f830500e90d0e1538324860b0a4402f80f7070202f405d80ab00363e8c22783eb0a6210c427d84ff09e2094c18286e50db20d24765430580be1114698429181760fb43ce42879d9a0e2477040759d960e2476f40078eee00e402f83a91c0a15f4701800704ee017c05d80ab1c2e002e29982c0800f017c07b8789005a34140638007001615c4046825900be016c6bf805d1bf202ec05582bd05c60c9c32c82d91c15002e003805f1a0a031c02d8d7f01da01746fc80f70f1200b41c085670b0616242e780fd023a37cc21f8e0b1c2e18741488e0f0712384a003c05f1a0a031c02d8d7f01da01746fc80f70f1200b405d80b9015600640b7840b02ca0b9c03a8e0b033a0a1c16c811d000e162c11885d11be60c1418c82bd04b209a40058e0080eb006405c816505ce02ec055805f064e3fd470085790017017402f8df903f20a0c06380750702013c00e800d1efe16ac2c08567001615d42e785e71be60f041a18e170b5a383a2bec0390eee0ea402f80f700ba37e4119878900b2016c0a4864e890710fc07e43a989060ea43bb857d007204d4067802d0b1a03b40cb862c8b1b017c02d8dae8907120c02f8ede8afb00e40b7817b00be34c4055800d0bdd15a67c9827f1e81120e02d8777007204d402c80f70702120c0a483eb03221922241c039090605ec02f8d30890705bc055800d07ba0272217c17b0192023a1f7c4b909ad0fb62998f0287d702f405583dd0dfa10c21f3c3810f850f4e7ed852086db02f405585310f7908861308090814f120c2e9858c80af08f477b4039807211fc02e805b00b2015c05383d307d60f9c3bb83f11992337464a8cbd01ae09fc2298645059615f465a8f4703ea08bc11082d919a2127c05c80ab06da050c3be43e787a60fb402f87b708fe016c76f8e951b5e0f9c119827f059638fc24f85af1c2a125c323860c87db) (ReplayFast.packedGroup 6 0x105c06240a98f7a044c1688f1b02ae080c054863703de342462b846f17e6291c63b84f70ff231d45b78fab064118de31b87bd1a122ae231bcd090f7a303405481ef08d6044c5b48a3f0a7e18dc4da4c0d815207bc3de811305a23c6c0af846b18c92aae2368aaa981711bc5fb428782be0bda054c2870152044c168844f04060d047f24ab982260b4478d81570ff128f602683630beb009c10b4287850e1ef408982d11e36057c0ab8203149a31f43fc89c10bea2dd2143c7bd02260b4478d815702be1fe4235828702260b4478d815f04063f9c5208b6b136e150c31bc2a30c6d2116089879a850f044c1688f1b02be055c14387f999b60c340fe82f4850f044c1688f1b02be0a1c2358c6c850f12ac08982d11e36057c101846b08ea2db45228841050e0c8211dc23b0ff1179e2f385f68f7b07bc0548a3d0f7a308c0f788451e2e057c682484583de34145b787a302be0bdc17d82fd062a077423c81b317e6063460680951fad1ef605481ef0f7a3c5c0af88448f7b28f40f780a908e62d3c5158475108a2f540af85430c66176c17b84f705fa1ef46184a3d815207bc61981ef08e631da514ccf51de9213e153855890870d041f0484198de13dc5f846378c560992307c2051fcd08ee084863705a100e613e80388153210c420860f1e2e3f540ab815f061a0bd466d85c5047602a40fe82d103020cd4150884f0a7e18a42d9846d147a26cc1028262909f312455c885b13823cec63c48439082183c54d8c0b14523c5c7ea815702be0c3417a8cdb0b8a07f4421811b134208146c5484188e6183c4278f1702ae057c18681ef0b8a0bd466d812904763304009802703fa0b341688181066a14fc7b086290c4e18242f6884119f6140c67b8c9b183933ee1868cb90a9e02c420183f9058213dc299836702320e8c53c8b97023636da427cf1702be23ca3ccc23b04c5183e68d8d0d1a3e1e6408482d104063f9c30747999a1a1e6468d8cff08da30fc5558cfb109d347e68d8d0d16cd346e3cc8c2b184e34562558a290c16268267dc11b05ca3682675c5ed0c4d1e6623987988f370b9416747999a1a1e6c08482d1040623cc7dc85f9200a1e623cdcd0d1a360bdc17a80a919d633ec68a884111e6150c0df879b0c6212ac2ae854104060b4407b8181026e0b646fd4d1b9a1a0bf46758d1591e61aa44204d0d82be3c6c685c2cd05a204241724d0982be0bdc2a58fba8f671ecc0624d0588da315a2fac2a30bea0992681c99308de26ca04bc0970321340651e846d145133fe7ea812700460a5a67ec203059933ee23986468c8b11cc3224cf78956137a67ad00519e316dc2fe484588e62112676cf830a4917661538ef90bb20c722fac5f5200933ae2358b4a86d3044c1b44a5b8552296a673c4ad0a0a339610d84c68f6b0d4c3da4c0d891e0eb4233484588d630623a6ca9d108a046c60642bd8436395a157c15f1e360b4408482cd1e2e0b92148c47517b507be27d874d02be0bdc17d8f1b05a2042478b854b08ce0af41578291018207ba3a6c4fb0e9917662ad85d899b70c3417a8cc104a532ce17e8cb304c5330e1b78ee48e9b1d342f94cc181860a6465c4cbf8552088a65cc4930a9d32ce11d82f48b8b0b8c2e24cad87fe0eea650c40f193f0a941114c9d822208541684c9b954230444248c99887a120478f4c93854e148a62ec47917f1305e1ff83b88f3b05443ce4bd383fa1eea2f9c5f317a52fa60c5818f01b6027a1b0c013004e0d825e9cbd308ea11ac5e84bd397a611bc60b4be7971211d45cd4b6788e611b462e4b0f85460c722e8c4ad0a0a1742330c0010cc125fe7768e1b092e3bc2479c46b1841008603f8021052d2106235884080ef0b6403b474d91ea0d741ab835106b6044c7ff82d1041e23cc000874308ea1d32488c4ad0a0a137a481c2f5066a037614680dd058123d6089844e85f301fc04082f891e700a40ad829683ab07540c880d9029107be0f7818c9043030c05882c08f870c3419947c188ea11ac54447bd854e0c723ddc28d04a51ede19e83b88f6b042c22747b383b60cd23d2c40506f11e860d882f68b6b2aac2378a8a84cb16d42eb831d064a0bf40d982f5032208ec042826486430a9c2da85d71dea099c11d808505ea064417e81b306411e760d9818a8f3711cc3ccc46b18391e2623b847511f5120e24185ee8efb06040b3477988ea11ac5f6477788ea11ac5f447738ee611bc2358bfa8ee7317423a8bf08ee31dc462e847112451dc6235847712310a5e17d82f7052e094a3b0cab308d62ab23a9c753167a11bc5b3475388d611d459d472997e611bc62b46fd88d621ea37ac6f511fe11d449146f588fa11dc5fd46bf8d7e11d423b88f68ddb1bb459e847d11a11bb623a847711951b1e23e887c8d7f2fcc23e891a8d670134024844c8d13306c2378bd68c8f2a642358a9a8c8b289c2358a288c7b10f4512463b8c7611ac23889028c77305c23b89008ab3156429f463784061502316c43b08723112306c47b0c191876236847917d1183e236847318b5183623684731221182e10285408be711b423c847317cd17be18682f48bcf10e42aa45d186de17420b0c16108c9177623988aa8ba3174429f45d38be2189a2e8c62f0c0a13122e7c4a90a8116f605f81e68b5f108c25145ad8846127a2d2c1b71ef9168602280a28b3b)))) (q (q (ReplayFast.packedGroup 6 0xaa402f8e9509863a82306c34107351156306863a856f0adc15980c4871b3464253838d1522108c5628425082e101c68c870b0e122b1c2a1862f0ab6149415084551a1e0cd222acac70a8618bc2ad8d4314e10e365578aa7071a109c54084550a562b0c1be8cc287a700f4035438d871a2b142038503158e0f4c29f44559a960e366a38ac5080e2b1c29f862f0ab614941508d19071a0cdc6a28a70871b153c22a8aaf025a1c2c384838d0852343c172438d9586101c5638aa708aa14fc31785e515020dbc1c64aaf880e115420c8a81154e2b1c561836f0a7e18bc2f2838d871a01844ab4455958e34f46978a711a9a11fc5538487155e10f422a8ac5080e351222acaa7084e2a04561845519d614fa6a6cd190941352e68c84a108462a446a3c48708de2aba6a2ccbf12ad34be7ba8d3d1022346438587091a5e351c54084191a8a0cca6a4cf9f0a9d351e4088aa7070234646978d3d0e161c24561836f1a8e35141be832f1dca14dc26a4d479a32122c2504d458622343c07282089a5f34f4697841b084e2a9c5408ac306fa0dbc7574d2f958e08845388d3d080e2b1469785249a872b1469fcef909fe278a69ecd19094d34be15489569a3f080c25a4d1b83ca343a68ccd1914e22b1c68d8ac509f2278c0d9853f0c66176c7be89569a372b1c68c8a71158606cc29f86330bb60d0c4f184fd09fe2af4548807506820d2c2238aa09a3334640ef88b11a36121c68f4d1b83be22c40e981e50e161c242a785131a3600142318d1f88e22aba68dc2f508e211ec23e8aaf15422a4423184650a2b0f547cb844c8a27144c28a4d1983be22c40f2870b0e12343c245847108fa2abc54883ad08c5343e188830f018934360f283349a0b121c2514cff9aba33340988da0824304846714cfb85fe0c7206cc0d9013d21064208b3b08f22d2a67bc1df03212f9e5f3847308f22e32678c1a102d9056e014815b05ed33867248ce3046239ba131c23d04c52106236884099b701b40a44b0784b60c72225c35108952bae66d8b0708de2baa66dc46b08ea2ba25fdcbfb185611d45ee4bfb88e611e45fd425d84ba39d4691825f1c69097612e825b04c2346212ecd0f04ba38ba4afc95f08f22582663c47308ea2cda660c28d04a932ee05f8f58834f07f412b40f5834e03d40924c91835205b237ccce10df239b23c8ccb11aaa1e44648411f81da047a658ccb1192a04d46c04cb1825e04c46554c9b9c22398c6698e911abe3d0c6f34c57999a3a341198e5a982f108c7e3415d82ba315c60b846898af118c23283b902ba3c3a0acc15908c9306e00086c30d5d17fe77f8103059d137e2ff84de8d87306c65886c31c3d18660818028808f011c30c4c1b98ae306a63ac0010d5d31ae14e8f5e98af08d41178cba9893044c1694c43999e3a3c1198e5c820b00a40828448983f0764252438b881a0e2a60dce530d86331a608cd9b05b2394a184c3091e9d303e006801d00b2017c1b3839a981b003400e805900be0d9c1cf4bed851a0b025b5c4030741240e7ea81488af30e842bc8f5a8d0f12ac34344dd89ae3aea1dfc0010da9073624f84a70916073216ac33b06f50abe20d842b1fc10a5625584dc80433cdc0104095884e0e82010c021077e0abc01082d50a0202a40ef830d003e0a5478b833505ea0a3455c82c101561a9412980271e1602541a0890300ea11b46334903945e269c421c2051fc90abe01082af077f02a400f81df15720c3417a8335056a14d4129828f00363caa157c2af00420b5428080a903be0c3417a8335051a0b044818253016210943c38027077e210a512c46d08f22a22423c11b1b41008601082d5055e13dc4238a2516b311b423c8bec944b11b427b8a2508f2183c4c84a2594360d2c3c3484789ee0abc13284f7108e2154237860f131d21562378a16908f289c307899e908311bc59b402185aa0abc01085008f03307c2378bda84cb2f642378c1c80430084054855908da31ac5578a4116d6150c15386270c6618ac13282230bda176c0848407068621540d984a3188611fc21c8f1e8c6f0bf40ee45599fce080c685423b887610e45ac4021847630e45a98a2f183a0a9c5178b530f0200840548ab91542150c2ac86270c560bf42f6826505ee042460886371082212211dc23b108e183c4d44847815214fc7f3860f0c5e189c31982030ab617b42ed82d1021225cc1538ef90686148c20381b30a0a128c54f8c0f1836211c420c47f087a3c7a11dc0a9095600845138543047615043138631040617b42ae82d101ee276c36c8ab90642289408d8457026e11fc0d98637108206323fcc34b0ff121061ee84a287db14141f647bd83be129a185ccf104cd0a560af82f706120c2c01080a902be0a5c791801b018a0eb4242829485ab0abc16a861b8c3611b42378bdc8c37308423c8bf085ab2ae4054802105aa077c186833505ea0a34129801b0f790b5630d846d030628cc61d8b57095613dc5528c3705aa30f230dc3c1055e2db46368c21148a3114255843910822ac463482d5854e141429186130c2a186c30f85fb0bb6131c16a831c8b3f167c7e64ab9862a055c17b46378c6e07bc25181d903021e6a3fcc34917291ef60f784a68c7b122c2a7463786260bd414c854e864310ec31e4183887610f460a409583de0f840c180950946122c06241ef884a) (q (ReplayFast.packedGroup 6 0x1a1627c86848967008c008821680df00fc037430b861612ca69ec40f0a4133e60888cf89a5f0bfc69042378a7e0aa411b4d21836e077268fc545026e15743184d19809200fc0a54d1780c2333a67cc21105a133d623d88e299d311e45f54cd7992e0e2466b4cd589f215ea0d8c1b11c0d334e282852098570d0468f41038022040c5f446b3822a1acc16846e38dc611ec23b8c2a96cf13c427f80a891e72d9c4798c2a8efb068416780f30ef902d628284ad01692f7e22f8bde996f0cec1bc457b89fe10c2274c28d09d1147e1f4828b0af50dce1c1837289d309a41604405880a0dfa20ac1ad0255100628f84148533016407180c480cf034c03340058532100427480050772009c27c825281af035c1448233070e000a3dbc3cf0f6d1a1627b8684992f325c66983871da1325e1c1838519b931ae024811698b708d47244c0b880a31ac013837e97db01341b348cd9c7239741188cce917f0bec0d482f483a3074425046db9b061b6c6fe472588e611dc43b43d381ca0f4a2eaca0b08f622322d8c38707063352020c04100d9137e23d847d17ad048e0ec8fc0810708f4040c2a7032501fe2a185d51ded01f611e808300fa020403f808b1a2e33e41d581530e4903ee07d8122862f0dfc1cc40b584c608f426f85b0816702d40598017062d1ece0408fde8f431e8445f847311751e8623b847b15f11de62348d1908c51c065a6847711991b8e48684731245121623b847312090eb61d6848508c51a863bc8c0b18b51a061a5868e8cff3c5419b463981c23fa22ddc0d306710ac62dd82b08b9b13e405445b9856e1eca2d4c1df09410f6e1ed8d208b33092c12782168b2f39746d182d91d4916560d08f168aff33d41314573847a28a22b6c30d0661158623480ff08c51546281852087e7004c2e643938086028a16dc1ab0f410ab610d82da84fb09f43718cb684fb09f411982311c6d09f671282351cb1081e1038e4107d238f2103c3e507e6391a06cc0d104fa07dc017825b046a0ab42dc8206807700ec06c437d808a3f1a183cfe30d290b9e079846480070fcc00141c9833203542bf41c7843613020e2c3f706f9064e77b82ff0ac104fe350849e824733a46a781731aa900ce064817b006618e40e440a585960cda015c449022600aa031c2331b2100ae1c9844900c6048c0d8802b0632125409f82590b2e032401a808d0ada15cc2d48599038a064c0528199032a065c6a38fcb05ce0c1c6cb82f31b4904fe1c98063024606c409f856f035d06c666681331b4104fe09f81b30942129c0e38391092a0c641c9802b0366129c2508063024604fc01a81b104be03ac7e08db702662fb466241b1819219fc340808d1e1a15cc2cc81c50332065c6d2413f8362048c03181b3094e00ac1c98319092a04942a88595035e098409f888d046a0e4464b459583660cdc2b7c2cb0891154606483930892018c091802b063212540cb8133038a15bc66641b183660e4c22480630246129c250802b0aa206c22b7c595059615bc7c781ae8b2f0b2c0d745518702071e1fc86e0836304940d980c90632125419b82cb035e3e3c09f85730b3207140cb8f28835f1c0465a413f81923e3c2a88573014a16640e241259b3a04cc6644123824606cc25084a707f21b842a5833482470c6424a802b019207242cb85670366129c1c9838107220194671406383661124250802b01920e4c18c849500c607242cb8567024603c409f8f668247129c25083f9066e0f646a183810722019466740638366128407881af025a0492015c4491a5e0c340d984a102de03fc69e81b1070203241c981731a5e0fe43708319092a0cdc0918d471af6065c0e385970ace328c01582cb00c5351e65181331af534be0d984a1036634f40d8838107f21b8419a40639946378c6e8823500c51b861ec8d42836334f40b9816f072606cc18c8495089212841fc810f020e06c419a853501d634bc7b386e09a5f06ac7e58d2f05ea02ec13682c083631124083810f072606c26a1c53501d610c20d8c1b3094205cc18c84951a861b8425081b10249350e0d8816f061a3f2a032c02b00c91b860648ca31af600ac0cb81330dc2071a3dbc3f50f6d34f60d984a6923b004448e42ef85920bba697cf6305e934660d5816499d706bc094491d804a0d8a1c9c1b30726129a1fec91d0fa606fc46a406b8252049c056801100d50cfe1fe833f06fd330e2438464955f04fc553c0f1024d1ebe14e822a8f5b06b40944587890a161c231430986120bd47b183308a4b0a8429247a98bb60c8a3d3c427093d1e8e1ff83b68ca710341a385210ca612c23c5c4c31d611cce126824701511c7e0d081648e1713dc27f82be8e0304cc6c5421f843e131a37fc47708ea1a3216dc2c905b51b867b680648d7b0e14769463b8b8e0bb216bc6bd05ae1eba260c2c905fe0b6a16bcfb905ae13e416b85f90f4e1b8480684f50f450b5e3d782d7017a02ec28d87a70a7e18bc30285030e02131c25484ef0f450b5e3d7863b0f5a01743d3853f0c5218bc31386050b7e1bfc380870b0a0a1ea416b82db05921c7c1868e6108a313bc26742d78f5a14143d486ff0f1613cc3d680bb0156017c02e805b05821b841528e551b1a130422882d70c3d1c2e38087a700ba39c426384cf095a13bc3d4463b8f5a1ccc3d380ab01760b14154805d1cae) (ReplayFast.packedGroup 6 0x1a7a34dc41f057b07b43df869b017602ac02e86cd058a0af234dc7c505c20aa4366441f883e11ec34d468d89ee1b6220fc6d503da1a34170805d0dde109c20f82d703e21ac40de86aa8ddf10fc27b84808d1b1b5427b868c8db3109c24046d5878210fc240842706d51aae10d8dfa8903017c02c83a10996303a0f6c1ed0d561a0c240841d0da711f437946ab83da016402d86a383b23c9a34cc05900b6043c0a4436b88e60b5a0f6c1ed05ae016c02c8149021e052a0f6c13702860b5c224814b88e61bda09bc13706d6052c3328447026e052c33b81ed06d619941a083570cda192603a866e8c6f044c16743e788ee19220a5c05900b605340a583e7021e0dac37b8699036618dc1704481893e121c23886fa87cf0dac2b1878486d704dc1b586770296042423d86a286d704dc0f682e108e60dac1f382d70902128c20384270cea32fc3274481890e11b433443e7826e0dac17080b9015606cc0f381dd05fa196417f865d059e060417b436b85c2017402d80590296053408481b303ba368472d82d908f61a0a191c43d08ad04de1b681370f2a04dc07e811b0e2104de05c80ab025a079c1f3818101ee06cc17080bb06d614fc24086310c660b3417b82fb0aba176c17e82711f6604dc19184ed02361e4a240c53f0c62157409b811b0ad21c621b5c1b306d61204170465f84061dfc36c85cf04261dea240c6f70a7e18cc2ed84790de613fc27b86d106861c321f3c05b00b233fa1b5c12d017202ac02d805906da079c0898cfe83db07b41b5436d80b601640d8436b80b6016432f41ed89020d042b282e1017202ac0f681e711ea06cc000836b0a8618cc2ed836d077e0d0c3ab847909ee1d0a1b6c4fd09fe0f9a0f6c56306d607b40ec847b06d907b605c80ab03da1986084814a8ac7043c0a544818002016c02c85630e9e120432fc14d03621982240c56500021bc417081b300b60174240853f1b42396c31982d90f51120615080010d5e120415182130da9158e00084af0ac60dac3a486f101fa046c32f469980b618fc6d0465f9e5e198231fcea300ba0b6472d4563803a003421f83651d55120602e805918350f9e3b483e70e8d0b8639b87410902158c267873d0d5602ec05582c505c2017c02e80590d86084c36982a51d12394c2618fdc8ac7120417080bb0156017402c86ab058a310a293c05d00b21b0a240c73709020b8416644818406158c24084cb0e6a173c3a0448185c2120402f805d19e5120637782e100ba1aac293863e85c31d04355856305c21cf439b853f0c5217e424084cb0e6a403427c86d28903158c170873d09020b5c02c8d6f083e33ba240c56305c21cf439b8059084e35bc265873509521d0402f839b06821a62170c2e10d550f8e2038cd285c30f8c05d851d01560b14170805d00b21be21f1c3e3090e1cc4236872d08920b941f184870e6211b4087872c87c70b5c23a872b0ac6170c68342e18e821cdc23f853f0c4e16fc66f848105ae140c377854f05fa1cbc02f805b07c6197c08d82e1098636ba1f1c56307c61cac39d84790e591cee22481430941120666f85050e7611fc39784810e623ef4677c4750e55337e3978cdf0a7e18bc2ad847f1afe33bc16b4d7f8a3a02ec05e851b08fe34f4240872b1f7a1cc2683c4730e59337e397805f00b6337a677c53f0c5e156c2908407093d337e77384531b71336611a8cbc8d7b043c22441f583ea337c35e8ee08b6326ec237899a829701640a541f583ea16c466c4cd788ea2bb20a5c05b029516de2db826297f313bc2cc4bdf9dae3b941c18eec9697367474a8e911d3a3a6474d8de307862f7a52fc3c705460aa452f48f1819a035468346c785520a9c4364177887a2d2a0a2c14502ee33bc1e68db28cf307fc47843c793a6251c153897c834b129c0d2849e850717e4304868f078e19e2120c4750d8d07e60fc82830481029e22980a68bc3335c47e847717f109ae13585e11e9110d605680c1086935ee29f8faf122135de23e847911bd35d65c7847d11cd33ce760878b1cb9162e2c5847b08f223fa65dc08b19e510061f48400835b06b40d18333197535c607584349a370cc468d833686170a8c102830a838f234480181c681c303847c44d6f80be0e842b140c7818e403a6b6c13f03ce128266bc47508fa2482654c5c705e1234617f82ee8e031c0423d847311a1247648e844c86e71f2c46481bf11c90576011815c804312bc010426b87ca0dca06ec26b01b909be1378f3880cb031c032409d830e0272322c18119510f6e06f83da82bb00440ae4161892a191208fc49102c1029e053811e992f325c66b8eca9a3f0bfc6b446258236347a1d1c3a30c4a0e826b4c2c91e59359e7e78fbe8a4b149419b47b7888e1edc2314cd799ae3b7a6b2c13f0862127a6b1c0c5091e118a6afc21b02360b7a6aec4071a0935661548e8e9aaf04240a7461f8592187a6aac6150bf633926a9cf7d12d135467928334838304cc0cb81c082ef05146d340db81b605dc4ca4d4f8026008c08b45bd815e16f26a6c02706c213ec1b241779ff6036c1a2898681b705dc7fd40a181b602826a5c2e305990ede1fa83b69a8f08f44884d4381e6059a2c2c0430b0932a607981a102cd027606d80430139329e0618293051a3f62652cca5194e32a41188df6994f08d41178ca6994b37c465282331bd9))) (q (ReplayFast.packedGroup 6 0x17c02c84b70735002e003801b0015007623e867a80370004362807500be0164306400d801a1c9a00cc36b0d6900361a083570d82150c31485f90f561b12005c0010d99001e63a8001800e15940008007017a02ac02e8059001613e427e84f309fe007466a874f09ae143c3a1878709561504101827d0d9209dc1e183cd1a69002e00080070de20efc00587570a8618bc302800d09de143c6738750801b02ec05582c1000e017402c800d0036085c26b827c8017000427a84ed0e9e183c28740078016111c00380190016158c04a80b90156016c02c834100c606c43b58cfe80c719b43248676803313d400384fd017602ac02e80590582149c25c8c42800f002c04a80bd0156017c02c801900c60d5c27d800680c7018c26780198032002c04a84f705ae3edc37f401980160064165844e8033018c00583570032133a031c00b012a02f4055805f00ba01641cf83a106ae0d4c21980190a6a09f200cc00d003613e410b400b8156025405c8063003207a402782e3012a02ac05e805d00b2003400d800b01fa310c25c821709f2023a07ec0bb015609d40f882c080170254055804f017a017402c8527119a002c27e82b9011f13fc34d400b817602ac0054019812a018c16b805b00b20064006808f022e1e441f3408f809e016c02c82e30299007605e801d09e613fc1dc4063809e023c0eb809505ae03f419684730dee19943ba811b00c503f61b582590ded023e027808f05c61982047c09505ae023c2398664811f02541b680fd057a023a07ec14b05ad027e27680a8812b03f427c80fd084e02ec055805f00b2003400d84f709da13d404f8253042e0254299839b0682097437586e50f0e1b9a07ec0fd024a1a0c02781df00b6016411b82350362196211bc04f01fa1c44092868303be08e41288237059609e467b423781fa1c3438881250d0608e402781df04a2017402c82370542133c13e423789e608dc38442518e1a1c0c02780bb0156017402d8059001a006c16086d1042e0cdc1528205194a361c65782e30266196211cc70d09fa13bc3688709054a08de0328706824b03f409284ff0da5049605d80ab058200340b7809b01fa1c3438886d1054a0494379808b1a45049636884f109f61c24307870281fb013c07e82e3024a08e402780bd017602ac00e801b0cea19dc2a1862f0c4e18142df8267090e19a416285030cde339c33882371fb213cc1608251066a3c5c0ef8304846f013c17e830d046d0b162378fdd0cc60a9427f865484cf01743678e6c847311fc09b86770cce150c31786270c0a16fc11c85030cde1b3c67284c90a76114c16f4239809e153c17e830d0cde08de156865c835f045c168412584ce08dc07e805f00b20af4047849d07420e6c1a084b70f2a1e342a18efd0471023e02e805b00b21e441658ca5024a023c0d742bd809e016c02c832d064e1c5c3c882cb0e46325416c8cd084cf03f4027805d00b601641334237846e03f2031c05b00b2018c64a4237809e16a402e805b00b208dc133c11b192a36440318723065a0b2c3c84237893e1a4c20e847d0ec503e607c8d4081fb08dc07e82350cea150c317855b04b2013c25384070a490966027805d00b6016462b8da1065618fa07ec237046a013c05d80ab00be017402d80590032003467f81b101fa077c08b85430c5217e412c835709fa0e7c16084b90d8509663c686a304731a3c175878f09e61b7211bc2350cee1e5407ec11b01f908d6027805b00b2078c0a641f189ee13d42408531181904de02780b900b2078c171820880c7017402d80631b39013e02782e5026d07b60a888d08393141464941bb88f21ad204ac05f00b20252066c2ff160e3bda047c05d00b208d41178cbc809f00040dd875b017602ac047800103761abc02786f105c203341df82a301a60b8402e805b0a7e39646cf863305b21112069c4f509a5033627c804e80cb14147ee404f80ca06ec00087570de20b8409680bb0156017402c86af058a150c15486290c5e18cc2d985a70ab6176c066804f09aa09f2066c0010eae1abc02f805d00b20074006836509ae3a4c74b8e591996088c1f2821b0b7501960dd80010eae1bc409682e1017602ac02f805d00b201943a786af09ae0b14154827d1d2e3964665822304060f9410d80d306723f92032c1bb00021d5c00081bb0de204b43578543021e18a431786330b66169c2ad85db05a2013e17082a9000219040278203042608e41df826719263be458780cd00ca0c0c2b3851e837704dc20f81bb040607b40e482cb09ea3f0c17086b50f061c1411b41c983da107c15e84cb03921e120f6c1bb083e04dc16581ed08921e120f6c1bb026e0b2c224800d003606ec10b8259083e197a0e4c05f00b217aa0ddc68d03e21a7c20f81ed00020b8405d80ab00ba0164027869907820b1435e86430f061a4435a8785055232942a18fdd037a06ec319822307d2176c209831d0bd20c040e446a38682111a34cc68d0d3e107c34c869108fa1d7a346c137028611240f8841f05c21e0c0d986b505520c942eb862b0a861e120f8c2e10d3e107c35e86910f0a017402c86b50d1a0b5c0f881bd194a0a84270469f82120b4234dc433181d107e20f805b00b21a8c1b5441f8d3607b42a186330bb61a7c20f8c8d05c2017402d8e571b3a0b6418e469f883e0b8423d867b0552) (q (ReplayFast.packedGroup 6 0x23a2241c487176502e65e18bc111ce20cc0db80b909c11206450847714f91116222846705920bfc2ec8bcf174e15c441b4467914211c453d4445916e11c456d4443888611f423b8b8c8887239423a88dc883f27a44fd888d142a275c69787f4882f23242388b2c8827068c094401b9d6234b475f8eb91b46006c75643ed816203040f343e787ce0fb41e283c31a490fb675383cd1a4d0f9e6948eb307923aa2059c0b307210f962438d0507a2118a1e7c48d031f146c2a7404f809e063a185c10b03b206442538047089d0c167db8203010f021c25a4301a00635a2134c2ff037e1aec6b441cd9e6e002a05ec0c10a3502ae24681cf1a1a0dca005c0ab001602f418081cd11be064c00580bd04d20c0605e800b020202ac5cb80ab105a002c05e830d09ae0bdc53c811b01ea36da15dc48f0a9d0ad66a782d0839f0aec0e7426980b2073418682f709f209640e9848d066a1294297854e84b3059c6a18f6e839b07340f0c4ed0b99073618682f903be0cd415a81cc839f0b841b9863c815702ac005825916ce0772080c30d05f217bc17b82e31a963f542b687c3059e09a468c81fd051a073c0f081010c8a00a412983b5079d08fe0f284a6839b16a40e6848d060102ae00580bd00b20c342f782f7047e02aa02cc48700b108fe0ef85a90d96129c14683048443022c18540bd8016088405e8b9d09ee08fc6bb8b888003000468d43cf8002358a1e0c0011acd0efe0008d50874f00042dc42b780020ada1c8c0011a1d0c26000830886e70004289415b8002056a1b6c0010bfd0416000810483df00040f742af80020aba1b5c0011fe50ce60008fe086570004786430580023e2a180c0011f090b860008f2485af000477f40c58002031211cc0011df500a60008028817b088400584f7017a08e411fc4f909da008205ec22109ee02f2110c23f05ae2e6c110800b17362d9c23a8b8885af08fc5d182d716562e9446f847d171213c427f8ba114160a9c0328b9e85af08fc5ce800b04be2e2423781bb17310b1615482bd836e0c92150c4d703d60dcc70d423f847e077411f8be716ce002a11fc23f04b211ec05588ef11da232429f862f0c66156c2ed84ff0baa09ae1a18ef904cf06cc6ae4263890e3ef212cc239047f08fc005825f04b1073600081cc84bf13fc278802084b3002c684846d08f22e2a11fc23f08f6239a11fc00b08da34245d5419388ee2e6a047cbc509f24034508408d8546098a005c00b09ee002c047808d03262e246bb823f174a2cac2768ba109f229e4505825185920bfc29f823d04a1064e0c9823884a318ec3144193811a002c0c9823f97ce00042438767051e14d4215841b1a1e3dca11cc47b08f2237211bc4071df1077623d847311c90626254859e8297168c233413788f22ca2005c08f011a052c0ee800b174a04dc11b8487031108de5d2818900022a14164875d0d4a2f2411a84a9082e343c2bd854f142a140c6618fbd02a2181c5e6418988e62ef209bcba5166a2a1417f84ff142a13c45e6813708722ea209bc4ab047a04da005c08d00162e8c11c818900162e8c0ee814b011e023411b800115060b243ac86a5178e08d425484171a1e15ec2a78a1319863ef428181510c0e2f2a11cc487046d0626047800b174602340c4823788e62eea0c4cb331506150c31485c711a20544661400b83ba052c0478189001613fc2788a0b174208f46bd8b9e801711cc53e800b176d088623b88de83e30aa44c24189811a0774243876703e208d41108188846b121c24f418980021a9420384170a42343c0c441f1811a121c04781f1165612840d9856914f107c604681dd090e127c25084cd1986118c7cb83cf1ad6110c76b41dd811a2f9c0ddc4870b0e35920c9cbe7011a023c0c984791729064e2438479165229dc17f8f7903b9052e0468b9d032606ec5ce848708f6052a0ddc473176906c6084809883272cc40d88bc1011e13fc50782a709e22efc11e819314fd06c605e8b9c829716a447340bd88f22e3a047cae315ba023c27f84f113d202f456f40bb83663412047cad908f22b5a046c08f09ee0232055c46d19e9023e04680bb01562e6456c8b9d09fe282c04782fd08d611c45cd88df09e22e8411e814a811f29e404784f11741023e16484ab047a0bb42e4808f087a2e5a0a5cf731982135c7424137859214f4176412589fe28342788baf0c1e260a07ec48b051d02f6307895c817702340558ad917462e7459584f1174213fc505823d145208144c040ab811a02ac2368bab17662ebc25584ff141a182c4c140b98552261a055c4f1011902568068205054616dc2fe408f8592180a046c08d171611b45c4408d88de11e45cc4063849e0bd202fcba50ff22f0a02ec08b1055016e243813f0b0e111c231849f0f6e0f3c276843080b30c342a782f508c6120c27b8004809f33c40c84035869e111a00ec03504be07dc0468f7b047d006e229826a803300040888618801b12b41f6400b895214fc31485f90c3e11043d54009890e1282003c2e3074d00060008c75000e0004366800b00120b5c02f8059001a0e7a004c391088e0062003c00100160024003841d07221ac422381ba801331d435c8137083a1ac402f8059073e0d0400e864f009e016c02c81df0b521e44658847f0d4e044c00486b48017017c02c80070742001c000800b0d82) (ReplayFast.packedGroup 6 0x11f42388bee8a4b320c55f8a51163209445bd452185a20b3408782e48a3f11f42388a888a2b28045bc823d15a1144e66b8b0c8a1f02a463d8b73156e292c1288b12899b11ec23c88fc89972a642378a86899311ec239887c896311ec2ee449b88da2ab2244c47908de289a241c03b032105860b08d00862f3d6c07280b1062d1206022804903210eb61d6847f97ea11e4612429188fe0a44614447f88e63172233c47917dd116e7b5894488af0bf4587432b8666128419584a6888b263c23e8876882f11e443a43ff815e030c21943eb9fee163c21943e58912128a1e0c47911f10eb6239847517ad0e960138015042d0c8e23e8bd4860311941ff856085f311e461142ef88da11e44c8429d88e611e44c9429588de2402131c6b70739096e0838448847f04640024107822a041a020c041029108de11c823f018907c6079816a820f041c01441dd88f611b448941cd88ea11cc4ca87b51345064e23a847317a9059e242847b123502e607981168143338c6708c5b044e3a7a047c1dd11be07740c9405b8846129a005c1df003e0f042d440058172016c14e8005061a002c0b38f17011e285427b8b95013e23bc0458bbd17923cc42f7883901ea2a14116898d09a606e410d86db0142344a05cc08f039a23bc0f880b9011f001402d800b011e13dc0b381e10885059e27b830d05f2016478b8237039e3dcc0b38d43123908de186848d0b2a05a62a785290669023e0478005001613dc79b8442811f05a40e682370016001402d84f709da096c18082c909f213b4131808f047a0a545d6853f0c5217e48068982811f13b429f86290bf2023c4c44295890e330c2318151074a0bc42e58fa884c7283450889d7090e330c2318151074a14fc31485c70c120bbc2c1829484b713e412d8263064611c44704323859210f423888dd11d60eac25582a1847a0faa131c46f14ed096e2378a08846f073445b800509ee11f456b4169800a002c27b8f371ae9016e02d816904c620e205cc00b088a2ecc00284f708de2e5202dc05b02d2002c05c810f0892002a05cc83108ee096a02dc0b9000a002c27c823700b60c2c0e8810f09da0b4412c8f1a846f08dc002816909da20d427c87f50c1e1f8211bc169046d074624681d0846f001427b823708fa2e3a05cc263054202e40b4847710610a860b4826304b50a7627c800484b7096c00540b98172002c35e8169001611c4222882e8173001400584f902d208dc14e8f3301710a76005816904b73cdc3e54237800a002c27c88e7061620ca0f8c477177905a60b4816f03e2001427b844283e305a4002847d03e205a400284f908fa05bc27b84ed1aea0a745048b931652121c2a181b708c618a42708b91074a18242e7825b1f5107c627b8b9482d3001427c81cd11de239c05cc88d09da23ac3078872800b00140e680b911da11dc2388bbb1762121c2ce82a0817307c40e6800b0172110c278816908ee2ef40928bb882d323bc47581258d461e1a05cc00500163cc40b48237017211c40f88125053908de00580051e6205a419181cd0f9623842a1811b0c4e16fc2f683ad11c6016411b88b6875b11bc21e88dd08ae13c422d88eb093623a2191c005039a002c180c481114211f42338a7700b2330c24384630a2a0f92150c837179e2e9c0e688ed03e20014541811b05420c0457082c90646284c4c5853f0c5217e48068bc686472f3c54181f1001613cc5e5898b09563f9c29f86290c4e18c42fc85bf0aba12c416f8341089a08c407b813886032e9c41b80051506046c26b85ef05ee08b44c580f51b26086c5e342a1974e0bf41868ae11ad217042e382ef02a2054c6618bb082d3135c18082a1039a23bc5718323175220e4542811b131a05a42a78bc90f5e086c6eb8f9b1b2505a6246848719d605a46be42a1800a135c5d48839150a046c0e68f1700b20a844c680f504b2285415280bf015a0b046cf4301800a2a145d48839039a23bc17e830d15c60c8c18082ee864705440a98cc317650a8618682f70bde01641368271066a1914168423785920734474887304360b7c08d88e083e300140e6800b11ce11dc2388bb5175602e602c8444800b002c0e68005119211dc2388b2f00b62cb2002c00b0d7a073400282a103d611dc41881b7099a386a002c1cd03e208dc05c8323090607340f880b90646001411bc11f090e35b2002c47d08e207c45d98545000a08da191c8ef11da1f2c47085430c4e17b426481b31142128408d847f090e0c8a0f8c1f1039a232400583ad08ee2cba1d6c445082d07c60f882638d7a002a0f8c1cd04c607c45dd847711d907c613183ad08ee20c40db81f117790eb60e682a084c7002c1318445075a120e2388bb0888b112420fccc3090e15aa1d6c263075a0734131841f036606dc25384a10fea101c2438444883f07341318471083e0a9c1a18ced0bae101c315849f0a8a120a1d6c4ff03760a76238847d1715098e0e688b711de23843e585430c4e16fc68f88a083e307c427042378c5e18cc2ad85db0996098c0d981b7105e1fd411b8d0484c707341a1831f141a0bf424383ad1986098c2a7851b01ea275c26685bd053a1b6a265c82b141206dc1a1400588fa11c427f8b9510562e2c690848708c60bf417a80050a9d0c8e19188e2899323bc2a286330bb618a41a1888d09fe237427988eb0506))))) (q (q (q (ReplayFast.packedGroup 6 0x197c15f82c706da094429f862f0ab60b9401684d51d1e0a9c4a0893509f6334c2068936805b0e0412882c706da197c0d182bf05ca00b2331c11b127500b601682a70cb100b649d802d1281196674784b91a15168e1518a3886db068c2d182c70cbe14fc31485c70cb20afc12882e506da19861518e8c86db1ba451c8a5706da046c10d8027004a08a40938d8e8cb326a44a2805712da11b4685865913710b1e12881a30a7e18bc30282e50cbe0afc330866319ce0b1a332c2a51d1d0b1e5af87391406046c1b682a5058e366a331c25105ca1ab41b6802505ca049c42389748cc30b9439f836d004a0b9409385868cbf13f4128465d85523a322d5c20f1a15121624289768b47094417280728a17135475d407391ea01cc1a8836c84a3142c12881a30a7e18bc30285ab0b4614fc31985db0c5e181432e865f0552339c15e89248cbf14fc31985db10fe06dc23e83430cbe265232ec53f0c66176c4e38929036e11f47be8f0917f9168e29f862f0c0a168a324c87108fa25c2315c8851a5e25b2128c1a30a7e18bc302850b04a216ae43087e919ce2172128c50b0b5614fc31985db0c5e181431586490cba09441548ce7063a0bfc58a425192d2094432fc4ff127d197632485ab0c562114285853f0c66176c1728d0b059e044432e82a9063a0bf417a84ff023919764d1846d136a13fc32cc15f1e351926422850b05ca0b3c3208aa71b4118ae28581a305ca0b3c6258aa7108d177628485070b25174623c88168b57068c29f862f0c0a142c2d1cb7b12f2339c5bb45758fce11cc3f245678a7e18a42aac5f919fa401228acb4908f22ce2286cb5508f22d12242c47312e50e5e2e082cd059e0a5c10a80b8834713d40d142f18592357a10ec7dd04a21f620d1c2e50a1614fc31486330b8e176c10e84f9072e121417881a30a1a230412888988a1b34bc0db8d5313e50bc64698ad10a2a0b24178815102a6330c5b444858a7e18cc2ed82cd059e13dc024811d05ea0bf4242862b161e17721cbc50b043a0b940f5839685f33cf411682f4843b142c29f86290b8e0b9410e84f90c6e143427b85c904a20be423c8a1c8a1b18dc68584f71e36057c2e6421d8a160b9431b821d169d05c6222820502e211ec23e8a168a1714fc31485f9200a0b9467e44c79116081443844c589fe29aa1e9cbd908ea309a1c2c47915e10dc621d861e85572b3411e89fc843f11ec469421d89ee168a0dac2c90aa9068e3fe8057103104d61e98385199d019e53c8a97153e17445514055823601aa01cc47913b100b608d85430c4e16fc68f86310aba18bc2ad8605095a087c1b881c91af614140328cd3098e0aac02a821d00723dfc0da85ab0c4a04ec2b3802d00cd01ae6db8129155e01ac0d18d6b19c604d470d4371895a142c1b884c4843f12b4286821e872f0e5c703400d9166229c00688ae872f19242ba839716dd19565bd800d16b9100621381a481670c34059415d804a0572140c28108010c263d983088c9f004c6a640038512000a1b6c36d0599192646987d1037e246a1c1cead1d620e0c75c46478d421a3c3bb8728860315841dc80c11f960c021b3c04b06cd182e30584468c831d3423c8a8d17c2046c41d450f829e19042874643985623d22aac4ab0f0e11042aa46418152053a31fcb5508f6236231ecc3108f624a2287c50f08e62d545518c3914620944580463b984e11dc484408784060b2c043462b8ffa348444c461d8c3a11ec23688a88c3b2a6423888a48c332a742398ab28b1f163c30c8a4708e628aa30cc53f0c5e156c1288ef908222c32306c88908ee277219cc64708e62aaa18ac31506260ce20bbc177169115b63c4856d08fa2fda305c34d04b5181e3ee894912ca32644b1460383be33dc079818c8bff14bc42345fd8872187c31441cd839a26f22e0c20f05690a7614e89a108ea263a233c46d08cd161e413884716c50b1e012812684e709cc163452f954e112226fc4470b86161c297834d0771105601283b881e305340788414852b22cc496889d11b2015c46241ff83fe0a5423e847117a10f062e084df0781175e2eb85eb921211e447d45d788f611f45ec429583fe0a5433c44cd899a175a2f4cab308ee22b22eec87f08fa26522eccd490669053e0a7890b08ee30a20a7c47308f62482078c14f01e205322ebcbdb08fa242a0abc2f705ea055c39980c4839712b43034169815a0c440e58685035605a22eac4ad07560a822e6c61d17aa11bc60c449b89362a722e4cafb08f22bb22c7cb6f0a9b11cc5a743238b1e0c8a17cca9d185e28ac02b8b4e81571534055419383260be45f94323864624122e0c4df120d06be0138025002a085c0d745bd83523f2c16745bb95da11bc58445b994c211e453145b794da11e453545a7969e168e23c8b3e8b3b167454584791535167e55a84731541167623a8473150d15c62b8847708fa2a2a2c4c58908f611e446544b189622a6c23b88a4848309044c9847710e9163e23d847911ed0f960e983e48b070b347d982f48af70b3416784b318d515c64518475115515b63c4891e8ad715ac543847d114915ae23d847911451116222847b082d121659f847d11a5059e242816718451596264872513410a8616482a08ac7220423e89968a7b11bc23a8c588a770d741a880288a5f158422445278a4e23f423789168a4f) (q (ReplayFast.packedGroup 6 0x2647998fe3058a2d3a15ec1d9021206440c58fd5029213f427d803a82bf07640858fc30316113c7ea835d03aa336a09dc15f01ea04ec5a6847909f62cf209dc15f09f604ea0afc0f5057a057c66342c5966e1a1c59542bd8a7e18a45a68b5b16de11e421c84ab167a187c56784ff0041057e2a684ff08e627f430784848277331c07acf33005903ce1ad88f480cb27f45a780438c1e25ca01cc83b08de2142016c02d0086255c53888110a8a18cc2ed803913c63df40df838d156900e601680431022255c53885450c66176c032802d0086151431485f905ca00e41c6859e807301cc01c8abc80cb22c415e82a909f22b12021c02d05ca14fc31985db008620943f580650ffe0a8c58782fd05fe206c16682f90b060bd417b828d01ea154a05dc47b10910196016804305ca14fc31485f9059a080c109885f1f9a2192021c53f0c66176c016804300ca02ec07982ff02be04ec46185a513e9057e016853f0c66176c0218065017603cc17e82e502be0b3417c82f701ea12e42cb415f85ca0b3416782f500920472079cd21063a220c151889a8177010c01688d7017600b417285ff16c10196021853f0c66176c016806501e604ec27c815f05fe34bc18e82a91259057e46182c5164504ee4b58d2f110503ce0328043005a0b9416682cf042204ec08b80f305ee0bf469084ff0bd504ee172802d00860b3410682130f6613e409d860b000a135c0378d168277220c23e84ff13310196021802d11ae11f403240bb88f62d4a021c53f0c66176c01682e5008602ec09d863702be103412884f50aba0bfc27d838484a30944517440d8a7e18cc2ed84f50a0d057e17280bb0c6e04ec021853f0c66176c01682cd05f23c6c27a80f502be0afc20684c50aba0a8c60844c5934e11b44db440d945e11b452040cd819a25aa09dc0bb008614fc31985db0c5200b41728637081a04ec26285070aba0bfc58b89f50bf2403458e455d961e296c18e45079286273c4b582a719f5131601082cd1e36057c2368c6082770b94016853f0c5218cc2ed8043017613dc31b840d0b6604ec4e28a4f05462c3c17e82ff0a0e2c5a09dc021027611e45108af105fe2c3a206cc2f134e28bc0108251961e0bfc57f40bb805a010c17284f9108a13fc29f86330bb604ec05d8479180a0aa418e82fd05fe2bc4166827105e902ee1288c3917b20aa465f846f09c2101c05d8c1c872f11e4192c47317ed09465ec8c2708de06fc3548c1d0ad20bf41438afe8277269c23c8998808700b4172813b140a010c15f82e5005a25ec1b68b82808713d40218b78827700b417284fd0a7e18a42fc8b7900722d4c23c806589fe2d0a021c53f0c5217e401c8b5308f213dc5a140398c863122016c02d00861f6c03287f10c1e203c01c87c908fa13ec4034039805a010c40287db0a8a18cc2ed80650fe22c3c7be81990c5e156c32d865702de00e44098cbf1926035424c85dc807300b402187db00ca0b9401c4065805a010c40285450c66176c3ed82e509f2204c1548cbf080e01943e48477064a11c440681b31a0a202a032c06509fa203a032c4ab0a82080c62484ff101211e44034043805a010c032840d0a8a18cc2ed83970276131415182bd04a1131644482c513c90e5e016804300ca103417284f50a8a18cc2ed8397098a0a8c30782bd11591316444847d09ee2762032c043005a0b9420684c500720afc33080648a0f0b3417a82030f3101964f282a900ca278201cc4f50c6e00e43078a9d08f213dc546403993b613dc01c44c5827618dc4a7847909ee2532206c043005a0b944a589d5081a29cc15f836c881b252c4ea860f09ea29ba09dc5450c5e156c4ac893303922552021c4fd0276010c01682e509f20e5c2a286330bb6094415e847d055213fc54943978ace254a128c8b305520194457421d929e11ec43741a392a211dc437413b805a0b942a286290bf20b341018213200a29ba021c4fd008600b4172813b09f218dc0d18abf0552019455d41a38a8a18a42fc868f09fe068c54982a900ca2a3a0d1c47915460f2c65f413b85ca254c25585410406312427f8061929e11e44a64043805a010c27e8a6e808712ac1728541040631245368479098900b6172853f0c66176c0d18251005a018432f82bf027608741cb847d081a0aa4192817f02fa34746ad804309f6028a206c4fb0fc50e5e36380650fa508763f68661100104ee29f862f0c0a1f7c4138ce710450186016825103460b9410e80610cbe0afc32e853f0c66176c09d81b708fa0d0c27d893682771b1c16684b91d1d04e643684771279018610e802d04a2068c32f806109f61622030c2bf0a7e18c42ae82e5058e0e5c206836d13f601844ff811b027205f409d440d9116232464f840d09f6232a1cbc64906b6111a163c357088d08760168251034614fc31985db0c52171c172865f043a141c1cb8295036e34bc1634507843a068c32f82bf05ca3a342ff85a3135d0b1e3158f7d13ed087601681a30c7e0b942978586805b09440d182e5005a0b1c32c84fd057e19740b7853f0c66176c317855b0ca2087432687d901520d0c1538c931df2125418e80d50a12141c18185928cb30b1c01681a305ca1f7c32f82bf0fe60db61528e8c858f00b412881a305ca209c3f684fd057e20041518658805b068c17282c706da197c15f865d0346) (ReplayFast.packedGroup 6 0x62a0d8c2e303c603c400341a38d2e01bc168418b925e11ec61d41719aaa34f20afc4670f01054629e8beb08d62fd2085c10b08fa11bc44a410b911e11c450d40f581ea11f423788bc81eb2ba423888b8812f025c59d8471119503564f7846d13d9026e43d846d10ed021e0ee8c1908e22412033c87d08e226ca01dc3c3079a34ca010c03b00420e3401d8021005a22c423b8ab4805b008401d838d004200ec0438a9100ce2b1455a8a71005a14fc317855b0b3e1ed454084111a7d021e01d802100ce2b1455a8a71081e3512033c03b00422ad4016853f0c5217e42cf847502162a44226834106b62af427c89e305d6255a010c067004206d401d84fb0ad5019e0108087057a00b2021c51f114611bc4544021805a00ec35e802100862a7423d88ac808700b401d80870d7a008430e856b090e16b424f841d0f0e00141a48066804300b401d80870d7a0764084819100422a7424d847901aa2a32010c02d0212021c0ec81910316026c021802101aa0f7460f848d1ede05b206ac3dd1a09026e016808703b200ec35e8009011b28942654087811a13ec043408d8076021c27f808d0c32026c23989dd0c1e254204dc9db0c1e253a046c03b0a8a18a404384ff011a17a4306860f034502362d985f901523edc101900514de254c4ef808d14cd021e01d802d0b3a3ccc2b840858f8216d201dc08509f6021c042803b005a026c29f86290b8e03540ec810901ea07b40c540f583b2057c06686df01e72bc423c8afe819b2d64132409b968611f423c88d71e662d4a043c0850076021c27d856c810f00ec042809b0152021c29f862f0c66156c2ed84f50a0e157417f89f516222c8c7be84991df1021e5b8847308ea2d4c0798b42810b00ec0168085010e249c23d86bd185d021e04d803b010a06c407a853f0c66176c31485c70bf200b40438151019a175c0e4846d08f62454461848705fe0c7c18e81b3054e16bc14a40cd821e113c1a084b505d60332043c53f0c66176c31485b30bf205440438171161e0a8c1028cb282e3220c23d89a682a3226c23d86bd145d02160d880f50a7e18cc2ed86290b8e026c01d802d03b204240c8818b02a223440428a4f162e0b444e2826f03a9021607a853f0c52171c0168109036207640c5815111a2064404285b3013600ec0108170836303d429f86330bb6026c01d802d036209444938a4f18e606f47be89c484a314fc31485f9010e08ee31d847b08e6247a043c10f1e5e021c16841b181ea14fc31985db0c52171c04d803b005a042405481b1043e2c5a0d8c09b007603d4054802d021214fc31985db0c52171c0d881c908e62c4410fc2ff11a21e7418f41c98a7e18cc2ed8251134d06c6084853f0c5217e4182417193ea19ac4b54149872e0f4a07ac03b16f2026c502802d01ea2d4c0a4847b11ad052601d802d0136281407a8b5300422b4c5b084390a7e18a430f84a916fd03d6087844f12f60d04421409b89fe026c01d802d01ab1af42eb409b89fe00b40e6809b00760c9423c809b807603d41e9409788fa11bc467404383b206c2020c1d90212064410f818a807700ec27d804309ea00ee04b803b01aa06d4020853f0c5205c40a4809b039211ec29f86330bb618bc2ad863d03ba09ac44c41c9805a3f9c1838203000a1554168841d0286129a04dc149008206d401d809702e20354016809b0a7e18bc2ad8a2b0c7a0724616409b9fce080c16882cd021a050c11d84a7083a109426b809b1c3605fc69c417189ee052601d81b5012e0c8c3c381711fcd025e27c84ff008700ec06a81b5008500ee01d84fb01aa00b40ec8109031600ec27b80970132010429f86290b8e054446881b50c5e156c0a485590a4a27cc0e48b148293042429f86330bb6008436f82d1023a0bd417e814908da28fc58789b4829328ac58789a28077035401681d90212062c7ea8191050600ec0a44283805a03540e6c1d90212064413c8d0a81ab06d406a81cd09f613fc0b38283099211ec239860f112d0a0e11d84771a2908ee43b860f1121073606a84fb005a01040da80d509fe02a429f86330bb613dc28785590b1e00140e68cbf0552138418e849905fe2c3206ac1b501aa163209bc2f51f6a153a06ac137036a010429f86330bb600b4096816f047602a414e84f505220aa465f8fdd09c20c7424c83e901aa142418182ff0e3a1c842c9423b89fa04de0da858d008214fc31485c7005a042411d81370a2623443ce8568826f042409b423b836a34242f9421f8076240a0eac45705e904de7bb8fe6808714fc317855b099a07fc243849f07c60f02020c041008606d429f862f0c0a04dc23d8b5516a2339c4b9404389ea010c0da8b4f0082087a021c4ab036a01042a081d5008611ec26341d5836a010427f858882ef08ec0bb41b58d7a00b209dc20d05a104de43888d919ce2352032c2fb117e350a020c02d02760af402081b50a7e18a431785f90c0a019427b80050d2a04da0dac02d0276076410c8041027600b40ec853f0c4e042421f884108f21b7c59f81b5159504de32a8b7680cb10fc2d38695026d010609d802d03b204240c581511faa01941628041169e008429f8acd055618a41648ca88083076422781d5008101960ec81911f820524141803b0b860192021c04313f90a0e04c8449169e2cdc5aa85430c520a0c5a842c583b2))) (q (ReplayFast.packedGroup 6 0x4406c813105aa04641148f310cfa049c09e8341069e10b4141827d03da14fc31785e50c5217e40a287ab0ac505164e189c7132a0e2c4d5413d81b200340088351001e096a098c00f09ae12ec1a8810705a1017609880048023003479881b100ba13b475d801100bb0174166407d87c204f203cc14511fe2bd45118bf1047a054c6b9405d80ba066403e800d01b201e427b8a3c83530f9c603407d80ba003406c819900f2017403e80d9147a135c1ec8265000906663d9801682fb08f46bd40c384a6095c05780bf01860c220a6c5571ee101f603e82cc827b0f9c54a41319dae338c1c48eec80fb01f427b805d01b213d451e40d9888e003203ec00d00ba135422382d509ba083c27d8351085a043408c87b90f6601f203cc20f06a2043202ec4f900b901b66fd8d911cca399c7368dd5092e114c22f8c3e801b00340d18079001b003427683190262053415a806d19c60284724817d1c3604f4194832d1d8e3a7c06c8e85045a39bc10e82d9082636da0bec14d00da04c47248ce3005e0ad4050831902660b4c6b580cf02fa1f1a099caa71b6e04cc0cc81c0829b0b8c09e40cf819e338a098c06d027a0b8c0a6832d0596338c74f8d6b026206a411981fb1cdd06a63e3819988f61f920a6c06d001a04f417182cb09de080c0028ce31c3635ac098814d02f634e402284f109e6028a0a6c7d10fae0ea43e7413d9d7601b6006801189de135a006c01100da003434b82d081f724cc33187d8801b00340368011056a08a427a801101f60034670808f1dae13dc06d40fb81a60032071c0e30eca32d41198e3481c7395c66c8e22811f13dc1af406b8bfa14fa008c06d00de01b4006801100d6023c07d832d01c614e427a81af0f4a08fa071c00d09ea01b4035808f001a038c09e8121000904f631a84f5035d03ee75d806b802201b4006808f027a13d427b81af06be01ac1bc81d31e25023e27c800c80d7325c002401180da0034008806b09f203ec27a8539035e1e942538119011d03ee006806b066a13e407d842b083602ca07dc00d002213e40e2808f0242038e02684f500a101ae008806b002a013410a80c7800a02ee1bd812080d7003415c801109ea02ea008c0c7066a0c3400680c7066a01b40718f3d0f5a1e4418c806b002200540268045042a00142988c971e0a0de41f080c102ca03ea035c00d00da038c06383351e7a1eb43c884f9063201ac27b80a301f606a40b284f5096504f6298800c81c7003403682cb0eda13d42bd40e185c60b3a05dc051060901b61718ebb05c602ec070806c81770b8c05d82cc818f14cc00640bb85c60b3c024800d01760b8c1748331066e3cf427c806b1e7e023c171812d063210dc62b851d0a56031a05dc2e3059e003415c82e3017604f40d640bb81760b8c0a681e3011d01f63aa87450e2a1b5c345807d0e9502ee00685370572012403582e3086d01ae25d8050801b003403581a280f30b8c14a806c80d70b8c006807900d900360068319052602ec15a80e319c63aec0d980a10fd6255c4d6806b026604c431240e389ae003427d85d68177003414983ef19c63aec1658d6b026202ec3ea40cf826235aa03cc3ef01c5017627e84dc80a317d41b240338c2e3cf4198400d8526068c006829309aa338c18c82eb095e1704019805d1c920b3427e82b100a2095c74280d91d3e0cb41138e1b19c21f84099806a80a30b346718e49005e014418c82b104ae3a1403c80d903ee3a7c193832d044e3b1c70d8ce103320a14067820b08b6166c11184090aed017601984bd05d500ce14982eb0b82135401984fb04523384222403385d60a4c26a8ce3063208541098303092a13ec0e180a31a7200cc75d82cb1ad604c43fa805d0f950c0e26a82c5011d04c6098806a822f136c77940339dae338c09083891e0a3bb4774863507ee0f240128431022e03a46b58e1b0f2200ca175c4d505d6001418184d505890c16162800486070d7c1ec826485d7003426a8005058a0d042a286290bf21a3c0b342c599c63b5c0908389038a3bb215ec025002a045a158c2d1052e012c05c42ab89f6163207dc0fb19361f2c3e783450f990a9e05780bf03d10a5617180e081e303c4199429385c6142a0d6c0f1035a0cba071c2e31d7501b6169803d1e2201b40718336841307a405f82c0835b05340d6820881c303848004289809601341694283865a1b841fc84a084cb127c08c8403196d094625b84d6801f1ecc00741ed8fde26c44ad81ed023636c20f6c9b106de27320cdc0eb0335074e201849e83631a5c03782d28113030c0588f130111043608382ce801b043400681b0838704a43d68ceb017e02b406081d3066a070c25241dd823626c202ac11b15810036371850b09aa00342e084fb045206ec02a81dd1cde01ac0f68aa918a2086c4d841ed823611ec45a41dd88da215a006c4d500aa0774035800d08f6243a006c11b001a2b020eec47b0fad01564268c1500aa2a92006c6950bee11ec2f8800c836323bc23d8ba4821b1b8c17182e90362178c07182d3021a01b20eac23d1465034623d846d1231031e75e8ccd1d1a396c695828901a20ac406341b383662e120e4c47118d906ce0d989d110d2314c563811b125e322c23d8c3b0a5e322410d8d911b6e09fc2678d9d09fa0a9452e41bd8526146a0dac8651586046c62741b39e62) (q (ReplayFast.packedGroup 6 0x350c06082db031d020e522808318d902065818aa516ae28cc61e80df0101015e5be80570b96045a0eecb0303ba2d5a0f3cb7d163632046198ac100ae321431682c9081507765198c33187a15cc61d41d5918e11ec58140238592054c01141359d623ab409a838282cf059c50341c9839224ba0d0c487001235b40d0846483a72dac1d141cb925611f460140d985f6070c17a405f81b2017a0c4c2c90311045e6428c871902244408b8c8480af2b046428b1b00ae294a0bbca0714ea2e045a38ad502ee2db42ea8b8483870bcc2a484ea83830bd40dfc2af0945059e4f38167149904a620a871e817b04a42a780bf0179015602a8c4c837330cc2368c64813b02742c284a6836f139c10041b1964e21ac5c38ac918aa09a463f41ab992205b40d5854e835f2d1c23c8b5682b3227c2388a4480c712440ac40039d42332474a80631cae177c00140d79a76348c6478d371a62035c68841ad876e128a0d2c53f0c5217e47f38fcd180211e461a4107834a021a04cc099020d069629f8fe70c5217e47e68c6708da30d20cac68908da33a20a7c1a508f611c451340ef81de065203fc53f0c52189c2df84550b8e116401084d90f421c04258807f029d05d6089856080ff15a4468817500fd06560aa85c90c8206b40ca85a6835b2a7423c8a8c832b0b2417f855e82ab13c401040ef835a03bc0ca853f0c5e18cc2ad85db02aa2b2c23c8acc832b2bcc23c8b0082ab055457289ed08de3be41a1826715ed0556236847913d609ac57440ef81de21042db84870a7e18a431786270ab616fc286851502aa2cdc40f8b511ad201d417e83cb0aa2153a0aac4790872066c5a040ef80421364077853f0c4e16fc0aa84791546304c68f884a82ab2a4c41e8d1f17c503be0b785450c5218bc31386330b8e156c2df85db01de05544ed8a871df22a7c1e5807482ab0bfc03f884f10a903be2e3816f08da11e403f8a2504d6276203fc569059201fc17f88d10982157c427819501de05542c881f8835b1624266856b0a8a18a42e381ad035e22ec23e8ae4835f11ec23c88b8835b15a417f88d1109e05d44488479111d0696448846d1129068e2398b0c833712a430f419988761ec20b3c9f9100609a451d40d381a6059c0df89228233109c08c4187852e05146a141679052034c46d4145817e094c45f41338b9e0542067c0cf10d504c66688ec91cbe000c76141218852129a08cc1a503ce129a08bcb1b047a294a07ec4e505e903ae0da8a2d047a2bf206fcc3b03aa2c0a06dc0e50865036606c80db186503460688c2108e2243206dc34506922ffa06cc34706922f72069c1b9036e2dd2067cac902363152063c8ff017711c45f840a5872208e407e40a190ae11bc41f4099876a1582047cc3d08da31ba03cc07907ce046c5f24071876e3c041cc4051925611ec61b4047981211e461e403182ce3f9c11d402f9cde3a146db8deb04863b1a011c5050395007677481171d09004e6518cd119ba323c6628cb5195623c40b9801c80231c6c118870e801b03247a8400b8016003400881090d2d0046008800b001a0b4c2f1833703ae18e2008c00b001a0b8c34b80710586076c0c8400b802213ec0058023009a0034008802f0c6e0d9419d801303320012017c0230596004400584ff09f6013422480508047004427d800b00460a240068fb7002600441b2800506760662011c00d00623edc00580130c9e004401780a103be1ef401181910132011a017c00d00623edc00580130c9e00440508023019e15d2011cce31c9200bc18c8aaf0266386c196818709fe03ea008c00d0016023c25e80131d76003400580110b521ef4141854b1ee50046006800b1e6e004c1b08011085a0b5408c80a10045023e79b835e80c7332474d83871d29017603180a88017004c75d800b09f600340058013097e0b2c01882c5002201743de814480bb10b42d483f90862037c67b82cb097d00c617181d71aad004e00884d48017003447a80110632171405284ff0026077c00f800b0b521ef41fc8ceb07ba109426b8cf7031a338c76b8e1b059606ac018813301f63da46704013811e017405d808f014a13fc00940bb802210d4052800d0b8a0f7404784ff000a04a409083f71ae203ea052c00d11ea004405d81df0b521ef41fc843109ae037c0758ce31dae33dc0528e9f18b6036a05dc011085a0174047c4d70023003479b84f5011e0042011c98508e62602008c0d309ea004427c8013874a031a008c00d01a63edc27a8005024213dc0e28ed701b6004429c827f19c100466058ce0801b003479881a30026004416584490019004e0068f31002219f409380d90046004c00784f70176112427a84f9020e192c19d823f0a6a03ea05dc4f709ea0fca051c7ef03ba256a011c0d3002704c405d81ad09aa036405d800d1e62004409880050046049c00984fd06b6028c07d832d0336129c22141ad841e001205dc00d002215bc05d419987b2046205dc131017606b40cc83d907e5066605d81ad07b6066400681311e62008c09384fd06b6066c07dcd391d3e39246718db704c2316c07d41ad8176066416a81188333094405dc131004e135405d413d87221762098c00d00220364098856f0279051621680cf1dda20dc415840f106104f60068011001e19f429d800482630034008856f001a0044007825b001a) (ReplayFast.packedGroup 6 0x19e078830f0622208414c40518022002c00b8003059a083c3058200802313ec0068011021e13bc010858a802313ec001800d09de13d4008403b9d1634741d5808a80230e4c0d0800f857e008406380970a4e08c40ac82a91a3a11bc0454003801a0b2c094800300a2352c00784f70b1a004427b84ed02ea0c0419e844680271fec5248a3713ba0bc44f8401189ee0144033800b059613b43b88011013200f4043853301c5004604c839303e22abc04381330a7e18a435f820500da0cb41938f610a6e3304296854f002632b43cf8011013600ec3fb406d81c605040738f5b071e0e5403480b10776124c5a5822f00da39a204cc53f0c52182409c86bf013211dc37e4099937e264c4b387131365003e0068003025201441658d4b00ce133c0078565010f39bc7248ce1045e3d8474f400f801e0034001805100b7170c005400f8252133c006800300a20b2c6a580670016003c02d8087057a0d9c310803d062d021e0ba8501036e026202dc00300b61632033c27f04560a6c113405b801a07c408a81290726133c165800300a2352c55780670d7e392402d8d391bd608140a08f5b00d2386c05880e5092605cc4bf889680cf019c03bc46b08ea2642028c2e5021e16340aa86e2806f13b40104003825200341658051001e002c6a5808709ee00dc0ff8051001e002c01b81f109ee0e4c213838105962abc08a860b0f4e10047e0804309da009c0f9848b01561e8c7ca82e106520e6c1a08003014208c403b80cb13ce27e444f8a5d1446291408d8153075635e2045c91901162fc2001c00300ee026c7dc40cb912611c451a409b8bf2026c34787ab14a9026e50e846f147d01de071822d04b9000e085825d045a000c06b80cb04c204c47118d8b1ba2081c03b4087801a0b2c09480511a96002c18c8aaf099e04840f880ed09e2170c6a7822904ae021c0dc81b3019e05ac25581830136041c4f38a5913f2187c3008ce6820f060c102821c8137028c4a3896f047a3662043c107029e026c10280868137026c238847b133d03b6006812900a2003c09082cb1a962abc07681fe8243121c173816481db0e4c267800b01ee19f408a860b02ca009c0f880430c4203b402d80fb8146266c4a38cbb110d03b6015805b99c209fc07d4043828204847ad402b9bd634e40bc802b00861f1c312887880a30b940a1810f0012014402d84ed004205dc0f3823101da05ea028c10f00a207fa094c129025e0aaa07fcfcb01fe063a097c12d025d052e15285050a46184c30a86090bf6351c6738a6881eb149c08580f50ada05f40a8412f82520034172810f014f13bc0534129801a0b2c27d81291a9604b427782bd060207fa096c2c7001504a600684fb05ca050c087800903fd003600682ce816b04a4503407f80fe1b8a04ac0b513a5003604a84f7001904a653a8b8116ca2b5416484a90bce403202bc12914990036006812f00ae1af42c64129832e31f2053c0210dc50256006812f00ae025422486e2812b0b8c224807e8103008437a405f938211dc443405788b20b8c0968495090e112402b84ed004208d42118cc31faa13d421381c506be017c2698ecd1ac23b6c6d683f1033e029a02bc44905c604a40a5805189e20084040805108f6236a028c02100ae02040e3805103aa062c23d8095113d052e26784490376121c00481d1028e052c661833f0e3e19cc1cf412989de13ec24381bb0012074424f814b083204a4661419798f2025463b40ed832e03b42558205054615fc1108af4846326ec238888681db03b459241f7923211bc47f40ed81da2b1a0e3c47b110d065e48c88ff118e24ac45a892f03061752076cc6d01da32220bdc17b128d06265b68b7d12fa281c53a8b8116ca2b5421e8188825f065c0974189840a06220cbc00d05c60084278821482f7279c52c89f9113e03b452240b593a227344a3896f078e02d2097c44901a103b60a981c6801b00341674023854a3f72006c02305ca002c1688449001a13d41d284ed09ee2fb4076833f0afa0ee40fb839a81db13d42598778806f121c21384a307ca079419483730a9d00967f68fef061e089a006c02305ca0b44224820300160c6401284b3074a133c09381651b6e35ac00684f100621b8a006c0ed0b422fb469c86211dae00dc7c38e1b025e065c0bd800c82cb08c40fc8165198508c63bc848709c6153c232831102c9036e1cc839f07ea036a012c02305ca0b442248025055505c641f886b0fde219c40a885b0a0a12b40b841bd880a06f405883fb0af106f628d8549037a089e153833481f30b0419a402589f6002c2438cc308c612e425e84ef067e07e40b280250afa34147f5839c8047112407c80228417080c099416b93762ac46348b0b148a31b410d823d1ca103e627b81fe8047112416782e506320b440fd8203041612cc267812702d6085427881070366008c067cb2718de24c406781531af9008e01180f9030608762368b03154a30dc0c48c32842b11240ff420b8892080627d81fe80471f5c433881d102a215c011880283f302fc0608311079d03e661089bb156231a462289190436046c07c40bd8f5a33ac05e418f817e0304188818e83ef02c431141338dea04cc35f411788960e92037c2e5000a134c037837b199e13dc51e876e811f10741db40838102023c2368ab11616020c5b640df85ee)))) (q (q (ReplayFast.packedGroup 6 0x3eda01cc4b30cf9003e0898f31001e13cc22683410a7e18a42fc8646801f003c29f86290c4e17e42df85ed00c201bc01c801313ca290c4008c99147101be4fb8b19201a2c7a007c53f0c52189c2fc85bf0bda003c03080390026021423a8a1b143232643fb403982a2021410d900d05920b7c01c87770236311a030c0771a05003e29f86270bda18a42fc802300e60184037800e80e727c423a89ea80df0184650800d201a2bba030cb0d040a10ba011c60712cd00560008f37002a008c27c815e80470004016806b1e6e0054011800b003e077c0308123084e05a4276828f09160efc17e853f0c52189c2fc85bf00de01cc2368075071a2ab43408a8880eb0b2415682dd10a6046c62040738b8e17e403a807313b501d603a838d0f2e2a7203ac2c9055a0b7407582ec80df01bc23689b713221a044da406180023cdc00a815e8047057c27680f30a7e18a42fc80230b761e5c06a402392c211b44b24015805a000400f81df0016147400a84f303f21a7404982771ee60c3c052401580d600b40008f37002a023401185430c5217e403080730912287c50e8a1b09520dc2039ca2b144e28b4190819a80c3065480685cc8047018429f8629032a173425480750c3e110403740158a3a257c280801513d611e44f640158a3a0a9401182230a06101c14780730916152c7b980dd1fa600547ec407383be180c0d5818c80df263c237899e80db27b45728b0119422be2035c00109de13f427a8f37032a02340af806b00760332035c95f05de263c4d38939129e267c4ce84ad075610f4150402d80da13e4000806d09ee01bc0168773000201b427b804100d501be276806d80da01ac037807300f21af44794079899e000408481d90432064400283df07ba0b0c2518f6503e901ce27d806f80da1dcc000806b021207640c8804104f20b42036c02109e201b403580010ea6042429f86290c66171c2ed8aeb043e0212036c021000201ac27884f3008101ae0358001005a0b94036863709ee186a036c007000201ac01682e500e613f4041406b89da01aa012c02503620b9415f836d02cd01ae0008f3700d613c42f94007899e001a035c2e5000213c427784f30c6e133c15f80ef0312297c7474067934206644d9405f86ce2fb41684051882e21da012c0250fdd010e0fb847d017500de3dc860a804b27044ad896f136209a44be4001800213e4012402b934e27144b589cb135a255c254806a804b0094015800109fe162a012c0370056009400084ff0ad6175c1e084cd0077150c2e98ce6806f000427f802b088900ce4d3899f134a267421e84d08063107c167402b800213e40188001005613fc37a402b800213f40128033016e00aa019c00109fe13f42678031004a00cc35e8037116a11f454a403785ca00dc72e821b039500de0fd82cc806727444e689c913a6266c255850508de194c4dd84df000900c60008025004213f405b802b09fe1afc092856c805713fc798800b09f2112404e81f9099e04543058043004e0834008802b04f6091411c803a80570acc1968239094d00962798000802f1af41724011859a0834086400f88d62992006cb09160a326440c400785ca3aea001c3d5067e0f441cc4001800e13dc00182cd001a001c27a83a5000213b4180820a800f000c1668001000e003c00886e3040613c4018401189f6003e00780078006001c1668017001600040068f31011200cc00884fb06a60e94267802b06fe10841ce4011801a000c00382cd1e6200cc000808900160fac00883a5099e0dfc13140118022001c00080031e6202241f5800d059a00cc0128aa7029a002c1ab84ef01fe00dc0ba833f09720e7201bc3bb014206a403c807c8067050433f402b81120e44198820906650046003800300023cc4044800d059a080c00b8011074a04cc0ba830109c600ac19883330a9e0a9c1b5402b8a9616f42324011800e00040018f3101120fac166800d00160d5c27780f501fe05d4232833f0972152c1ce81410665001e000800700560042017cb7d12fa02d45ab402b89ee1632008c007000201fa003c0070002000c0068011005613dc37a402b801a000c0008007006e004608782bf0022133c01581b102ce199402f402b821e0afc0f5817500420ebc1c986ed1d1e34b470485e102fe1b1a008c4ef004213ec37a4007800e000427b84ed0101003e000858c800f000c00384cf1d75001e27d800d00060e4c277800e8003000c008802f00160b342598001090e1e9c0b24001800600bc00b800b000e1e9c200848b05c20002003c02f002e0044001802b0af6078c003806705d100ae00884cf001a07c4001802f059a01241d2814d0066005c00580f71e62170c55380430a0218840288c43005603ea028c32b194e0794160402b9e6200aa017c00d083e0034017810f03fe0554068403b83a6127a017c0110006003402883a5005e13dc276839300420ef403780c702b2025c11881191f82072415180af012200ea017c00d00a2000c008857b009204741d281fb154e07c415f84cf00da170c0218501188600bc275833f011e0e82017c4d9099e1524017406d8022133c15f800d00a2000c1d281fb00922a9c002869706f6310c0f6802109e20d8c09a405180060b32008c003001a00440058017059a0124107860b00da02e4661805080db078c00382e909ea) (q (ReplayFast.packedGroup 6 0x4002801b002e1b8c08f87b3090e04dc18981ef093d005e00180070036005c0098021059a0b44004c14300121b8a00dc005000e0004001811f0a421acc259811d02560bd42a584f708c61c2c26783d107aa0f5c19f844d0596117400d400580260084002858a802f0b942bd40058002000c08f8007000a0e9400980210d66005c08e8f2f05ea0c4c2a584630a020dd41f681c10de9004e27984f1003a004c2c6401d800213b400282f9057e00740008003023e1ecc11a82390375004e27680010006001c00285a105f21acc2cc80d905ea133c1d984e3067e0c5400980171e5e07ac7608e5d1a5a38243c5817f07f9004e0018001000e1acc10b8f1d08c204fa003c4fb09de02042778007042600043d980031e36058c16b848709ea118c1d8801300330bd409f831480273c6418d400785a20b3417280030286002429080a6800b0b4416682e50006050c00485210b19000e00184ff000613cc00980210ee5000e00980070002000c68587b3074a02a404f801f0032009478e805d1f32133c0e180710009007e00080130006007c012c4f10151007e0098001059e0b9400180071a1602a41d28f3300be133c002801f00020bd417d83a500e2070a00fc3a5023a00fc26786210009004e00380010006342c55c801309f213b478d801f0222060408e82f50a960c4c0df401f8002000c6858007002613e416782e503b206442408c1704de307c2a582f48027000400180071a162ae400984ff04be13c438584b3004204ac5298c8713923194152801f02120b2c43180551b35007e00084ff04be13c401082cf05ca0c2c00f40138006001c685801304f213cc13a8021004a044c16585b1099e06bc6ac8046804b1e6c0ec81908027000400180071a161ecc1d285010026044400c811d1e3a0bd406c81810a9606b2009c0130005001e27d8006803b0c4c126829e800f000c003811309de008430d400780021ecc0018d0b0b56327410980070be6000c685821300270b3c02082e4800f045c0824003800613fc0098001000e019400184f1004200340fe852101a1001e00184f7000613fc0034005800a0dec1828bdf01ca3e22003c00105a2004c00384cf074a0474026803f0c420c12009c4fb0005003614b814504b1000e0018215021e07fa003c2fb117e0962001c00105ca0b3c032800304960084021400380020b9416682cf00ca07f40c3804917f1000600384ff0002000c08480e10002000c009800709ee0034101801d00f23cdc0108033012a0774017847300ad007627d8006801b342c00040038026001c27b800d004a02f400e81a703f613dc27d84cf074a002c18c80031d0a39bc6db84631f2a152c2a38ee51d8e3bcc2618224803b001c27b8025001613ec26780030002001c27b800d004a13ec267801305a23924231802b1d0a05bc2a5854708d23b1c779801d030206141458e1b1a720324308402b84aa3d1414683351f2e11a2012c013000e13dc006802105ca00c4012401389e2001e0008007008a00b40158039002600040038045039900e60008007008a13cc016c02d007200840158bfa80730004003802d09da00ac27784cf057e042414e8e9f1a1607ec7378ebb0466338c0a38482805b00040038109001a0764682819106fa342a011c5190a2e0312009c02117f5001e0168001001a004c279815d024e008c27c84cf000e002c05b80391b6e014c005838109f2018c01d84631dd2152c247854700f63b1c15b83a71de6067474f833507fe3f447768d39078a0a0201dc33f01b60cf402f4039822611341ac834d027600a2016c00d0ece121c00984f3000200b400581df051e10a420c813c805b008c000800d002613e426784f302ba049c17280211a16211413a8da31d1e06bc02382a90145008e27e8013802600040118f3717f500560b888688027008c016801509da00ac14e80390a7e189c2df86290bf2004c0c981a5040a11d42398a16807314fc31485f901e600e43cb868f13d60d2c4f6403983462bea015cf370001005601680010046133c0158f371b6e0a7401c81930a7e18a414e86270b7e17e400983ad08ea11cc8068a168027004c00a900d08fd00e62dc806d0ba2046c23c8ae6802b0054559402d8002008c79b84ef09ea0a742ce83ad029200ec1484023801a00042438023001e002a011c00d05ca00c2006c00d000200b40118061007223ca019c96f006627e201cc001004600e40164033964e2c840a58b2480573f540818126804700040068f370c35007e2368c32801f007c0ef828f0852109c20c813d01663dcc2a785190581003601680010b8a00b4000800f00160034035833900020184016400d800200b400784fb09ee133c030804f001a13c427f80bd1b6e151431486270bf217b401181610f2e40340da40238056008c25582c9006611cc033406186d2002a027c02d0002003c01cc06b001500360168001001e13ec005800d00d61d82006c02d0002003c27884fb09ee13fc005806b0072151431486270c1216fc2f6804f001a11ac0308c6280d7077c10c4061947e317c6a38c60808b04240eb82e31f8a0cdc0c8804504e500e62a189bd0fd2189c2f68038809f003400ac2c9188e31c46af8858801b0034586400f802a003c2f94039936a32644d5400f802a01ac01680010226003c27c81690072013c0b68be9008a) (ReplayFast.packedGroup 4 0x92c18680de800b000400185ef000a07f400380490596047427780c2800f001400180010bde040400580071e2a2f4c00884ed10423fdc22883a28023000400185ef000a001c5e9830d0f66004428882db039d00462f7828d00161ecc2748821015a08da003c001059e001400185ef03fa0c340058101066a16547c380071e260a9c0f4825301d213b41d184b9099d002643e847b1341001e2ca8f17001601640f28259000e127425c81d2800f0c343d981370046153a002c0010006001c27a830d00160b4400285ef045a1ecc004811f00220cd40a080e304810046170852905750026186800b020213b478b87b31a86191400680ad01820b6c0348335004e0dfc2a7813d0a5a0e82003c0010006002c08082d1000a0c3478b85ef000e02e415a82bd007a012c31084cf09de094c3dd8226800f001c280812d0005001e00082d10006002c78b830d0bde093412780371a86191405680f8800b0c3478b80591a86191405f80ad05b60cd43d382c0800700040018d09002e004c01086e3000a002400087b3000e15bc01a8010800f001427c80170026008400380191e5e07ac2678e0901a6005200cc56f0011005e00087b3000a00241088003041a121c2c0846304e200a41d8801880130b3417282d10006004c01085210011001600980210006))) (q (ReplayFast.packedGroup 3 0xc002830d050e2ae400380a909da0024365882101fa32e2004c30d050e2ae478b80a909da002c3d981db03021df40ab802305a213bc2a78f87099e0fe40e940078002000c002830d157217bc00587b3001e3dcc245828d046d00160008003000a13fc27b81011e2e002c02d800705a202e415e8355007a188427d84ce800f0c3408085ef03fa001c2788fb317a6089a003c4fb09e2016400640058002000c2f7800504e2001427c800105a2000c2f780050492092c78b822d0202002c3d9800700b2047c01b80b9057a00f427e8011091e0adc0044011861a153c26781bc80130164071805108ee0022003c5ef048e) (q (ReplayFast.packedGroup 1 0x1ecc001800b0bde0c340028ab9000e33e41238249074e056c0588377001200340f08101001613f42678578801b0fec1fc854e801309b47b940078002) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22490 : (runProg 6 (evenMask 217) (s22490,get4 s22490 0) p22490).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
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
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h44 h46 h52 h54 h64 h84 h90 h94 h108 h123 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u59 := (R u123 Z3018 123)
  have u124 := (R u127 (R u123 (R u121 Z3045 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3055 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3056 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3057 121) 123) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u118 := (R (R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126) u128 128)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s22490 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4781,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z859 u89 89) u113 113),Z5241,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R u71 Z2019 71),(R Z5743 u115 115),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3786,Z7427,Z3786,Z3786⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4916 u84 84) u115 115),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5450 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2402,(R (R Z5855 u115 115) u124 124),Z2402,Z2402⟩,⟨Z4056,(R (R Z7663 u44 44) u108 108),Z4056,Z4056⟩⟩,⟨⟨(R u90 Z469 90),Z5013,(R u90 Z469 90),(R u90 Z469 90)⟩,⟨Z1558,Z5548,Z1558,Z1558⟩,⟨(R u118 Z2821 118),(R (R Z6928 u44 44) u108 108),(R u118 Z2821 118),(R u118 Z2821 118)⟩,(R Z4344 u91 91)⟩,⟨⟨Z679,(R Z5128 u84 84),Z679,Z679⟩,⟨Z1818,(R (R Z5645 u115 115) u124 124),Z1818,Z1818⟩,⟨Z3413,(R (R Z7198 u44 44) u108 108),Z3413,Z3413⟩,Z4574⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4832,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z938,Z5264,Z938,Z938⟩,⟨Z2069,(R Z5766 u124 124),Z2069,Z2069⟩,⟨Z3837,Z7492,Z3837,Z3837⟩⟩,⟨⟨Z297,(R Z4954 u91 91),Z297,Z297⟩,⟨Z1182,(R Z5469 u91 91),Z1182,Z1182⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z6770,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,⟨Z4112,(R (R Z7729 u44 44) u108 108),Z4112,Z4112⟩⟩,⟨⟨Z518,Z5039,Z518,Z518⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5579 u115 115) u124 124),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6987,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,Z4395⟩,⟨⟨(R u71 Z733 71),(R Z5150 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1869 u108 108),Z5668,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z3501,(R (R (R Z7253 u28 28) u44 44) u108 108),Z3501,Z3501⟩,(R Z4644 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4860,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1046,Z5288,Z1046,Z1046⟩,⟨(R u46 Z2141 46),(R (R Z5791 u107 107) u115 115),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3927,Z7551,Z3927,Z3927⟩⟩,⟨⟨(R u71 Z331 71),Z4973,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1231 u84 84),(R (R Z5497 u91 91) u124 124),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2625,Z6818,Z2625,Z2625⟩,⟨(R Z4166 u84 84),(R (R Z7768 u28 28) u52 52),(R Z4166 u84 84),(R Z4166 u84 84)⟩⟩,⟨⟨Z583,(R (R Z5068 u84 84) u115 115),Z583,Z583⟩,⟨Z1712,(R Z5603 u115 115),Z1712,Z1712⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),Z7040,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,(R Z4462 u124 124)⟩,⟨⟨Z779,(R (R Z5176 u84 84) u124 124),Z779,Z779⟩,⟨Z1924,Z5695,Z1924,Z1924⟩,⟨Z3574,Z7298,Z3574,Z3574⟩,Z4710⟩⟩,⟨⟨⟨Z161,Z4891,Z161,Z161⟩,⟨Z1088,(R Z5420 u91 91),Z1088,Z1088⟩,⟨Z2336,Z5824,Z2336,Z2336⟩,⟨Z4002,(R Z7603 u52 52),Z4002,Z4002⟩⟩,⟨⟨(R u71 Z365 71),(R Z4993 u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1366 u28 28) u59 59),Z5529,(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6878 u44 44) u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z4226,(R Z7825 u52 52),Z4226,Z4226⟩⟩,⟨⟨Z641,(R Z5105 u84 84),Z641,Z641⟩,⟨Z1760,(R Z5621 u107 107),Z1760,Z1760⟩,⟨Z3341,(R Z7150 u52 52),Z3341,Z3341⟩,Z4516⟩,⟨⟨Z801,(R (R Z5217 u91 91) u115 115),Z801,Z801⟩,⟨(R Z1972 u110 110),(R Z5719 u107 107),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3644,Z7338,Z3644,Z3644⟩,(R Z4756 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4803 u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z887,Z5247,Z887,Z887⟩,⟨Z2036,(R Z5750 u124 124),Z2036,Z2036⟩,⟨Z3803,(R (R Z7451 u28 28) u52 52),Z3803,Z3803⟩⟩,⟨⟨Z266,(R Z4922 u91 91),Z266,Z266⟩,⟨(R u7 Z1148 7),(R Z5456 u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2431,(R (R Z5864 u115 115) u124 124),Z2431,Z2431⟩,⟨Z4074,(R Z7690 u28 28),Z4074,Z4074⟩⟩,⟨⟨(R u90 Z478 90),Z5017,(R u90 Z478 90),(R u90 Z478 90)⟩,⟨Z1581,Z5560,Z1581,Z1581⟩,⟨Z2829,Z6947,Z2829,Z2829⟩,(R Z4354 u91 91)⟩,⟨⟨(R Z699 u94 94),(R Z5134 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1831,Z5653,Z1831,Z1831⟩,⟨Z3425,Z7208,Z3425,Z3425⟩,(R Z4592 u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4836 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z967 u84 84) u91 91) u115 115),Z5270,(R (R (R Z967 u84 84) u91 91) u115 115),(R (R (R Z967 u84 84) u91 91) u115 115)⟩,⟨Z2074,Z5771,Z2074,Z2074⟩,⟨Z3859,Z7503,Z3859,Z3859⟩⟩,⟨⟨(R u71 Z318 71),(R Z4958 u91 91),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1200,(R (R (R Z5479 u91 91) u107 107) u124 124),Z1200,Z1200⟩,⟨(R u57 Z2509 57),Z6782,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨(R (R Z4132 u84 84) u91 91),(R Z7743 u28 28),(R (R Z4132 u84 84) u91 91),(R (R Z4132 u84 84) u91 91)⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),Z5044,(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨Z1638,Z5587,Z1638,Z1638⟩,⟨(R u118 Z2908 118),(R Z6996 u28 28),(R u118 Z2908 118),(R u118 Z2908 118)⟩,Z4422⟩,⟨⟨(R u71 Z745 71),(R Z5154 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1877,(R (R Z5678 u107 107) u124 124),Z1877,Z1877⟩,⟨Z3517,Z7267,Z3517,Z3517⟩,Z4658⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4864,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1054,(R Z5293 u115 115),Z1054,Z1054⟩,⟨(R (R (R (R Z2185 u105 105) u108 108) u110 110) u122 122),(R (R Z5800 u107 107) u124 124),(R (R (R (R Z2185 u105 105) u108 108) u110 110) u122 122),(R (R (R (R Z2185 u105 105) u108 108) u110 110) u122 122)⟩,⟨Z3974,(R (R (R Z7562 u44 44) u52 52) u108 108),Z3974,Z3974⟩⟩,⟨⟨(R u7 Z336 7),Z4979,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1248 57),(R (R Z5506 u91 91) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2638 u52 52) u59 59),(R (R Z6835 u44 44) u108 108),(R (R Z2638 u52 52) u59 59),(R (R Z2638 u52 52) u59 59)⟩,⟨(R Z4176 u84 84),(R (R Z7793 u44 44) u108 108),(R Z4176 u84 84),(R Z4176 u84 84)⟩⟩,⟨⟨(R Z594 u108 108),(R (R Z5088 u84 84) u91 91),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1726,(R Z5608 u107 107),Z1726,Z1726⟩,⟨(R u127 (R u123 Z3255 123) 127),Z7053,(R u127 (R u123 Z3255 123) 127),(R u127 (R u123 Z3255 123) 127)⟩,(R Z4478 u107 107)⟩,⟨⟨Z784,(R (R Z5181 u84 84) u124 124),Z784,Z784⟩,⟨Z1931,(R (R Z5700 u115 115) u124 124),Z1931,Z1931⟩,⟨Z3593,Z7308,Z3593,Z3593⟩,(R Z4736 u91 91)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4899 u124 124),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1103,(R (R Z5429 u91 91) u124 124),Z1103,Z1103⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R Z5830 u115 115) u124 124),(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩,⟨Z4018,(R (R Z7623 u44 44) u108 108),Z4018,Z4018⟩⟩,⟨⟨(R u71 Z369 71),(R Z4997 u115 115),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1461,Z5534,Z1461,Z1461⟩,⟨Z2761,(R (R Z6897 u44 44) u108 108),Z2761,Z2761⟩,⟨Z4244,(R (R (R Z7838 u44 44) u52 52) u108 108),Z4244,Z4244⟩⟩,⟨⟨Z649,(R Z5109 u84 84),Z649,Z649⟩,⟨Z1764,Z5626,Z1764,Z1764⟩,⟨Z3355,(R (R Z7167 u44 44) u108 108),Z3355,Z3355⟩,Z4530⟩,⟨⟨Z806,Z5223,Z806,Z806⟩,⟨(R u7 Z1987 7),Z5726,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3696,(R (R Z7379 u44 44) u108 108),Z3696,Z3696⟩,(R Z4762 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4809 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 Z907 90),Z5254,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z2047,(R Z5757 u107 107),Z2047,Z2047⟩,⟨Z3823,(R (R Z7464 u44 44) u108 108),Z3823,Z3823⟩⟩,⟨⟨Z270,Z4927,Z270,Z270⟩,⟨(R u71 Z1163 71),(R Z5460 u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u127 Z2443 127),(R (R Z6744 u44 44) u108 108),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z4082,(R (R Z7708 u44 44) u108 108),Z4082,Z4082⟩⟩,⟨⟨(R u90 Z483 90),Z5029,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u127 Z1589 127),Z5568,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u127 Z2853 127),(R (R Z6967 u44 44) u108 108),(R u127 Z2853 127),(R u127 Z2853 127)⟩,(R (R Z4362 u91 91) u124 124)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5140 u84 84),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1856,(R Z5658 u115 115),Z1856,Z1856⟩,⟨Z3446,(R (R Z7223 u44 44) u108 108),Z3446,Z3446⟩,(R Z4608 u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4842,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z973,Z5274,Z973,Z973⟩,⟨Z2079,Z5776,Z2079,Z2079⟩,⟨Z3863,(R Z7512 u28 28),Z3863,Z3863⟩⟩,⟨⟨(R u71 Z322 71),(R Z4962 u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1207,(R (R Z5486 u91 91) u124 124),Z1207,Z1207⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6796 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨(R Z4146 u84 84),(R (R Z7752 u28 28) u52 52),(R Z4146 u84 84),(R Z4146 u84 84)⟩⟩,⟨⟨Z548,(R Z5054 u124 124),Z548,Z548⟩,⟨(R (R Z1654 u94 94) u128 128),Z5592,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u118 Z2916 118),(R (R Z7018 u44 44) u108 108),(R u118 Z2916 118),(R u118 Z2916 118)⟩,Z4438⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5163 u84 84) u107 107) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1908,Z5684,Z1908,Z1908⟩,⟨Z3527,(R Z7276 u52 52),Z3527,Z3527⟩,(R Z4668 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4877,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1070,Z5300,Z1070,Z1070⟩,⟨Z2204,(R (R (R Z5809 u107 107) u115 115) u124 124),Z2204,Z2204⟩,⟨(R Z3979 u84 84),(R Z7576 u52 52),(R Z3979 u84 84),(R Z3979 u84 84)⟩⟩,⟨⟨(R u7 Z340 7),Z4984,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),Z5515,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨(R (R Z2715 u84 84) u115 115),(R (R Z6852 u44 44) u108 108),(R (R Z2715 u84 84) u115 115),(R (R Z2715 u84 84) u115 115)⟩,⟨(R Z4194 u91 91),(R (R Z7808 u44 44) u108 108),(R Z4194 u91 91),(R Z4194 u91 91)⟩⟩,⟨⟨Z599,(R (R Z5095 u84 84) u91 91),Z599,Z599⟩,⟨Z1746,(R Z5612 u115 115),Z1746,Z1746⟩,⟨Z3318,Z7070,Z3318,Z3318⟩,(R Z4494 u115 115)⟩,⟨⟨Z791,(R (R Z5188 u84 84) u124 124),Z791,Z791⟩,⟨(R u118 Z1953 118),Z5709,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z3611,(R (R Z7316 u44 44) u108 108),Z3611,Z3611⟩,Z4745⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z4908 u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u118 Z1109 118),(R Z5439 u91 91),(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5838 u115 115),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z4034,(R Z7632 u52 52),Z4034,Z4034⟩⟩,⟨⟨(R u65 Z415 65),Z5002,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5538,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 (R u118 Z2806 118) 126),Z6912,(R u126 (R u118 Z2806 118) 126),(R u126 (R u118 Z2806 118) 126)⟩,⟨(R Z4322 u91 91),(R (R (R Z7849 u44 44) u52 52) u108 108),(R Z4322 u91 91),(R Z4322 u91 91)⟩⟩,⟨⟨Z653,(R Z5116 u84 84),Z653,Z653⟩,⟨Z1782,Z5634,Z1782,Z1782⟩,⟨Z3375,Z7175,Z3375,Z3375⟩,Z4542⟩,⟨⟨Z810,Z5228,Z810,Z810⟩,⟨(R u7 Z1995 7),(R Z5730 u124 124),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3757,Z7400,Z3757,Z3757⟩,(R Z4769 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4820,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z919,(R Z5259 u107 107),Z919,Z919⟩,⟨Z2061,Z5762,Z2061,Z2061⟩,⟨Z3830,(R (R Z7479 u44 44) u108 108),Z3830,Z3830⟩⟩,⟨⟨Z293,Z4931,Z293,Z293⟩,⟨(R u71 Z1171 71),(R Z5465 u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u46 Z2469 46),Z6764,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z4100,(R (R Z7719 u44 44) u108 108),Z4100,Z4100⟩⟩,⟨⟨Z500,(R Z5034 u124 124),Z500,Z500⟩,⟨Z1606,Z5574,Z1606,Z1606⟩,⟨(R u127 Z2866 127),(R (R Z6978 u44 44) u108 108),(R u127 Z2866 127),(R u127 Z2866 127)⟩,(R Z4386 u107 107)⟩,⟨⟨(R u7 Z713 7),(R Z5144 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1865 u108 108),Z5664,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z3472,(R Z7236 u52 52),Z3472,Z3472⟩,Z4624⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4847 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5282 u107 107),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u57 Z2086 57),Z5783,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3875,(R (R Z7529 u28 28) u52 52),Z3875,Z3875⟩⟩,⟨⟨(R u71 Z327 71),Z4968,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1223,(R (R Z5492 u91 91) u124 124),Z1223,Z1223⟩,⟨(R u118 Z2599 118),Z6806,(R u118 Z2599 118),(R u118 Z2599 118)⟩,⟨(R (R Z4154 u84 84) u107 107),(R (R Z7761 u28 28) u52 52),(R (R Z4154 u84 84) u107 107),(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z5063 u84 84),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u1 Z1663 1),(R Z5599 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2929 u128 128),(R (R (R Z7032 u44 44) u52 52) u108 108),(R Z2929 u128 128),(R Z2929 u128 128)⟩,(R Z4452 u115 115)⟩,⟨⟨Z771,(R Z5169 u84 84),Z771,Z771⟩,⟨Z1920,Z5689,Z1920,Z1920⟩,⟨Z3546,(R (R Z7289 u44 44) u108 108),Z3546,Z3546⟩,(R Z4688 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4883,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1076,(R (R Z5305 u115 115) u124 124),Z1076,Z1076⟩,⟨Z2295,(R Z5818 u115 115),Z2295,Z2295⟩,⟨(R Z3990 u91 91),(R Z7586 u52 52),(R Z3990 u91 91),(R Z3990 u91 91)⟩⟩,⟨⟨(R u71 Z361 71),Z4988,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1358,Z5522,Z1358,Z1358⟩,⟨Z2719,(R Z6867 u52 52),Z2719,Z2719⟩,⟨Z4214,(R (R Z7814 u44 44) u108 108),Z4214,Z4214⟩⟩,⟨⟨Z629,(R (R Z5099 u84 84) u91 91),Z629,Z629⟩,⟨Z1753,(R Z5617 u107 107),Z1753,Z1753⟩,⟨Z3333,Z7109,Z3333,Z3333⟩,Z4504⟩,⟨⟨Z797,(R Z5211 u91 91),Z797,Z797⟩,⟨(R u118 Z1962 118),Z5713,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z3617,Z7332,Z3617,Z3617⟩,(R Z4751 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4912 u84 84) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u118 Z1121 118),(R Z5444 u91 91),(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R (R Z5845 u115 115) u124 124),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨(R Z4044 u124 124),(R Z7646 u28 28),(R Z4044 u124 124),(R Z4044 u124 124)⟩⟩,⟨⟨Z453,(R Z5007 u115 115),Z453,Z453⟩,⟨(R (R Z1497 u94 94) u125 125),Z5544,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u126 (R u118 Z2813 118) 126),Z6920,(R u126 (R u118 Z2813 118) 126),(R u126 (R u118 Z2813 118) 126)⟩,(R Z4332 u91 91)⟩,⟨⟨(R u46 Z661 46),(R Z5121 u84 84),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R Z1813 u107 107),Z5639,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z3384,Z7182,Z3384,Z3384⟩,Z4564⟩,⟨⟨(R u1 Z823 1),(R Z5233 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2012 71),Z5735,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3776,Z7416,Z3776,Z3776⟩,Z4774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4782 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z864,(R Z5242 u115 115),Z864,Z864⟩,⟨(R u71 Z2021 71),(R (R Z5745 u115 115) u124 124),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3787,Z7437,Z3787,Z3787⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4917 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5451 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2423,Z5857,Z2423,Z2423⟩,⟨(R Z4062 u91 91),(R (R Z7669 u44 44) u108 108),(R Z4062 u91 91),(R Z4062 u91 91)⟩⟩,⟨⟨(R u90 Z472 90),Z5014,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1559,(R Z5549 u124 124),Z1559,Z1559⟩,⟨Z2825,Z6934,Z2825,Z2825⟩,(R Z4346 u91 91)⟩,⟨⟨Z680,(R Z5130 u84 84),Z680,Z680⟩,⟨Z1819,Z5647,Z1819,Z1819⟩,⟨Z3415,(R Z7200 u52 52),Z3415,Z3415⟩,Z4578⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4833 u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z940,(R Z5266 u124 124),Z940,Z940⟩,⟨Z2070,Z5768,Z2070,Z2070⟩,⟨Z3841,(R (R Z7497 u44 44) u108 108),Z3841,Z3841⟩⟩,⟨⟨Z298,(R Z4955 u91 91),Z298,Z298⟩,⟨Z1193,(R Z5470 u91 91),Z1193,Z1193⟩,⟨(R (R Z2504 u110 110) u128 128),(R (R Z6775 u44 44) u108 108),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨(R Z4114 u124 124),(R (R (R Z7737 u28 28) u44 44) u108 108),(R Z4114 u124 124),(R Z4114 u124 124)⟩⟩,⟨⟨(R Z540 u91 91),(R Z5040 u124 124),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5581,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z6988 u44 44) u108 108),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z4396⟩,⟨⟨(R u71 Z736 71),(R Z5151 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1870 u108 108),Z5669,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z3503,(R (R Z7255 u28 28) u52 52),Z3503,Z3503⟩,Z4650⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4861,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1049,Z5289,Z1049,Z1049⟩,⟨(R u46 Z2154 46),(R Z5792 u107 107),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3935,(R (R Z7557 u44 44) u108 108),Z3935,Z3935⟩⟩,⟨⟨(R u71 Z332 71),Z4975,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1232,(R (R Z5499 u91 91) u115 115),Z1232,Z1232⟩,⟨Z2632,Z6820,Z2632,Z2632⟩,⟨(R Z4168 u84 84),(R (R Z7778 u44 44) u108 108),(R Z4168 u84 84),(R Z4168 u84 84)⟩⟩,⟨⟨Z584,(R Z5069 u84 84),Z584,Z584⟩,⟨Z1713,Z5604,Z1713,Z1713⟩,⟨(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),Z7041,(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,Z4470⟩,⟨⟨Z780,(R (R Z5178 u84 84) u115 115),Z780,Z780⟩,⟨Z1925,(R Z5696 u124 124),Z1925,Z1925⟩,⟨Z3579,Z7300,Z3579,Z3579⟩,(R Z4716 u124 124)⟩⟩,⟨⟨⟨Z162,(R Z4892 u124 124),Z162,Z162⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5421 u91 91),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R (R Z2342 u105 105) u110 110) u125 125),Z5825,(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R (R Z2342 u105 105) u110 110) u125 125)⟩,⟨Z4006,(R (R Z7608 u44 44) u108 108),Z4006,Z4006⟩⟩,⟨⟨(R u71 Z366 71),Z4994,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u90 Z1432 90),(R Z5530 u124 124),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u118 Z2748 118),(R (R (R Z6879 u44 44) u52 52) u108 108),(R u118 Z2748 118),(R u118 Z2748 118)⟩,⟨Z4228,(R (R Z7827 u44 44) u108 108),Z4228,Z4228⟩⟩,⟨⟨Z644,(R (R Z5106 u84 84) u107 107),Z644,Z644⟩,⟨Z1761,(R Z5622 u107 107),Z1761,Z1761⟩,⟨Z3351,(R (R Z7154 u44 44) u108 108),Z3351,Z3351⟩,(R Z4518 u107 107)⟩,⟨⟨Z803,(R Z5218 u91 91),Z803,Z803⟩,⟨(R u7 Z1981 7),(R Z5722 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3649,(R (R Z7349 u44 44) u108 108),Z3649,Z3649⟩,(R Z4757 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4805 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z888 u26 26),Z5248,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2041,(R Z5754 u107 107),Z2041,Z2041⟩,⟨Z3805,Z7454,Z3805,Z3805⟩⟩,⟨⟨Z267,Z4924,Z267,Z267⟩,⟨(R u7 Z1149 7),(R Z5457 u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u127 Z2435 127),(R Z5869 u124 124),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z4076,(R Z7691 u28 28),Z4076,Z4076⟩⟩,⟨⟨Z479,Z5018,Z479,Z479⟩,⟨Z1582,(R Z5564 u124 124),Z1582,Z1582⟩,⟨Z2837,Z6948,Z2837,Z2837⟩,(R Z4356 u91 91)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5135 u84 84),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5655,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z3428,(R (R Z7211 u44 44) u108 108),Z3428,Z3428⟩,(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4838,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z968 u84 84) u91 91) u115 115),Z5271,(R (R (R Z968 u84 84) u91 91) u115 115),(R (R (R Z968 u84 84) u91 91) u115 115)⟩,⟨Z2076,(R Z5772 u124 124),Z2076,Z2076⟩,⟨Z3860,Z7505,Z3860,Z3860⟩⟩,⟨⟨(R u71 Z319 71),(R Z4959 u91 91),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1202,(R Z5481 u91 91),Z1202,Z1202⟩,⟨(R u57 Z2512 57),(R (R Z6789 u44 44) u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨(R Z4138 u84 84),(R (R (R Z7744 u28 28) u44 44) u108 108),(R Z4138 u84 84),(R Z4138 u84 84)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z5049 u115 115) u124 124),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1640,Z5588,Z1640,Z1640⟩,⟨Z2910,(R (R (R Z6997 u28 28) u44 44) u108 108),Z2910,Z2910⟩,Z4426⟩,⟨⟨(R u71 Z746 71),(R (R Z5159 u84 84) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1879,Z5681,Z1879,Z1879⟩,⟨Z3521,(R (R Z7268 u44 44) u108 108),Z3521,Z3521⟩,Z4660⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4865,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1058,Z5295,Z1058,Z1058⟩,⟨(R (R (R Z2186 u105 105) u108 108) u122 122),(R Z5804 u107 107),(R (R (R Z2186 u105 105) u108 108) u122 122),(R (R (R Z2186 u105 105) u108 108) u122 122)⟩,⟨Z3976,Z7567,Z3976,Z3976⟩⟩,⟨⟨(R u7 Z337 7),Z4980,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u90 Z1328 90),Z5510,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2704,(R Z6837 u52 52),Z2704,Z2704⟩,⟨(R Z4180 u84 84),(R (R Z7799 u44 44) u108 108),(R Z4180 u84 84),(R Z4180 u84 84)⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z5089 u84 84) u91 91),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1729,Z5609,Z1729,Z1729⟩,⟨(R u127 (R u123 Z3256 123) 127),Z7055,(R u127 (R u123 Z3256 123) 127),(R u127 (R u123 Z3256 123) 127)⟩,Z4484⟩,⟨⟨Z787,(R (R Z5183 u84 84) u115 115),Z787,Z787⟩,⟨(R u46 Z1935 46),Z5702,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z3594,Z7309,Z3594,Z3594⟩,Z4739⟩⟩,⟨⟨⟨Z189,(R Z4901 u124 124),Z189,Z189⟩,⟨Z1105,(R Z5432 u91 91),Z1105,Z1105⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5832,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z4020,(R Z7625 u52 52),Z4020,Z4020⟩⟩,⟨⟨(R u71 Z370 71),Z4998,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1464,Z5535,Z1464,Z1464⟩,⟨(R (R Z2771 u113 113) u125 125),Z6901,(R (R Z2771 u113 113) u125 125),(R (R Z2771 u113 113) u125 125)⟩,⟨(R Z4246 u124 124),(R (R Z7843 u44 44) u108 108),(R Z4246 u124 124),(R Z4246 u124 124)⟩⟩,⟨⟨Z650,(R Z5111 u84 84),Z650,Z650⟩,⟨Z1770,Z5628,Z1770,Z1770⟩,⟨Z3357,(R (R (R Z7168 u44 44) u52 52) u108 108),Z3357,Z3357⟩,Z4532⟩,⟨⟨Z807,Z5224,Z807,Z807⟩,⟨(R u7 Z1990 7),(R Z5727 u115 115),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3707,(R (R (R Z7393 u44 44) u52 52) u108 108),Z3707,Z3707⟩,(R Z4764 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4810 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 Z908 90),Z5255,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z2052,(R Z5758 u107 107),Z2052,Z2052⟩,⟨Z3827,Z7469,Z3827,Z3827⟩⟩,⟨⟨Z287,(R Z4928 u107 107),Z287,Z287⟩,⟨(R u71 Z1165 71),(R Z5461 u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2449 u107 107),Z6748,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨(R Z4086 u107 107),(R Z7710 u52 52),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩,⟨⟨(R u90 Z485 90),Z5030,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u127 Z1594 127),Z5569,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u127 Z2859 127),(R Z6969 u52 52),(R u127 Z2859 127),(R u127 Z2859 127)⟩,(R (R Z4364 u91 91) u124 124)⟩,⟨⟨Z705,(R Z5141 u84 84),Z705,Z705⟩,⟨Z1857,Z5659,Z1857,Z1857⟩,⟨Z3469,(R Z7225 u52 52),Z3469,Z3469⟩,(R Z4610 u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4843,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z976,(R Z5275 u124 124),Z976,Z976⟩,⟨Z2080,(R Z5777 u124 124),Z2080,Z2080⟩,⟨Z3864,Z7513,Z3864,Z3864⟩⟩,⟨⟨(R u71 Z324 71),(R Z4963 u91 91),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1210,(R Z5488 u91 91),Z1210,Z1210⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6797,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨(R Z4148 u84 84),(R Z7754 u28 28),(R Z4148 u84 84),(R Z4148 u84 84)⟩⟩,⟨⟨Z551,(R (R Z5058 u84 84) u91 91),Z551,Z551⟩,⟨(R (R Z1655 u94 94) u128 128),Z5595,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u118 Z2917 118),(R (R Z7023 u44 44) u108 108),(R u118 Z2917 118),(R u118 Z2917 118)⟩,Z4442⟩,⟨⟨Z758,(R Z5165 u84 84),Z758,Z758⟩,⟨Z1911,(R Z5685 u124 124),Z1911,Z1911⟩,⟨Z3528,Z7278,Z3528,Z3528⟩,Z4680⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4878 u115 115),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1072,(R Z5301 u124 124),Z1072,Z1072⟩,⟨Z2207,(R (R Z5812 u107 107) u124 124),Z2207,Z2207⟩,⟨(R Z3980 u84 84),(R Z7578 u28 28),(R Z3980 u84 84),(R Z3980 u84 84)⟩⟩,⟨⟨(R u7 Z341 7),Z4985,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5517,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R (R (R Z2716 u84 84) u115 115) u124 124),(R (R Z6859 u44 44) u108 108),(R (R (R Z2716 u84 84) u115 115) u124 124),(R (R (R Z2716 u84 84) u115 115) u124 124)⟩,⟨Z4202,(R Z7810 u52 52),Z4202,Z4202⟩⟩,⟨⟨Z609,(R (R Z5096 u84 84) u91 91),Z609,Z609⟩,⟨Z1749,Z5613,Z1749,Z1749⟩,⟨Z3319,Z7075,Z3319,Z3319⟩,Z4498⟩,⟨⟨Z794,(R (R Z5190 u84 84) u124 124),Z794,Z794⟩,⟨Z1954,Z5710,Z1954,Z1954⟩,⟨Z3613,Z7320,Z3613,Z3613⟩,(R Z4746 u115 115)⟩⟩,⟨⟨⟨Z194,(R Z4909 u84 84),Z194,Z194⟩,⟨Z1114,(R Z5440 u91 91),Z1114,Z1114⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5839,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z4036,Z7634,Z4036,Z4036⟩⟩,⟨⟨(R u65 Z418 65),Z5004,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1487,Z5539,Z1487,Z1487⟩,⟨(R u126 (R u118 Z2807 118) 126),(R Z6915 u52 52),(R u126 (R u118 Z2807 118) 126),(R u126 (R u118 Z2807 118) 126)⟩,⟨(R Z4326 u91 91),(R (R (R Z7851 u44 44) u52 52) u108 108),(R Z4326 u91 91),(R Z4326 u91 91)⟩⟩,⟨⟨Z654,(R Z5117 u84 84),Z654,Z654⟩,⟨Z1787,Z5635,Z1787,Z1787⟩,⟨Z3376,Z7176,Z3376,Z3376⟩,Z4544⟩,⟨⟨Z811,Z5229,Z811,Z811⟩,⟨(R u7 Z1996 7),Z5732,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3762,Z7404,Z3762,Z3762⟩,Z4771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4822,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z926,Z5260,Z926,Z926⟩,⟨Z2064,(R Z5763 u115 115),Z2064,Z2064⟩,⟨Z3832,(R (R (R Z7484 u44 44) u52 52) u108 108),Z3832,Z3832⟩⟩,⟨⟨Z294,Z4933,Z294,Z294⟩,⟨(R u71 Z1172 71),(R Z5466 u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6765,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨(R Z4102 u115 115),(R (R Z7723 u44 44) u108 108),(R Z4102 u115 115),(R Z4102 u115 115)⟩⟩,⟨⟨Z503,Z5036,Z503,Z503⟩,⟨Z1614,(R Z5575 u124 124),Z1614,Z1614⟩,⟨(R Z2874 u115 115),(R Z6980 u52 52),(R Z2874 u115 115),(R Z2874 u115 115)⟩,Z4392⟩,⟨⟨(R u7 Z719 7),(R (R Z5146 u84 84) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1866 u108 108),Z5665,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z3488,(R Z7238 u28 28),Z3488,Z3488⟩,Z4628⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4853,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,(R (R Z5283 u107 107) u124 124),Z1023,Z1023⟩,⟨(R u57 Z2089 57),(R Z5784 u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3881,Z7532,Z3881,Z3881⟩⟩,⟨⟨(R u71 Z328 71),Z4969,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1228,(R (R Z5494 u91 91) u115 115),Z1228,Z1228⟩,⟨Z2602,(R Z6808 u28 28),Z2602,Z2602⟩,⟨(R Z4160 u84 84),(R (R (R (R Z7764 u28 28) u44 44) u52 52) u108 108),(R Z4160 u84 84),(R Z4160 u84 84)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z5064 u84 84) u107 107),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u65 Z1689 65),Z5600,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2946 57),(R (R Z7033 u44 44) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4454⟩,⟨⟨Z772,(R (R Z5170 u84 84) u124 124),Z772,Z772⟩,⟨Z1921,Z5690,Z1921,Z1921⟩,⟨Z3547,Z7294,Z3547,Z3547⟩,(R Z4696 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4887 u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1077,Z5307,Z1077,Z1077⟩,⟨(R u46 Z2297 46),Z5819,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨(R Z3991 u91 91),(R (R (R Z7593 u28 28) u44 44) u108 108),(R Z3991 u91 91),(R Z3991 u91 91)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4989 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1363 u28 28) u59 59),Z5524,(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,⟨Z2735,(R (R Z6870 u44 44) u108 108),Z2735,Z2735⟩,⟨Z4216,(R Z7815 u52 52),Z4216,Z4216⟩⟩,⟨⟨Z631,(R (R (R Z5100 u84 84) u91 91) u124 124),Z631,Z631⟩,⟨Z1755,(R Z5618 u107 107),Z1755,Z1755⟩,⟨Z3335,(R Z7118 u28 28),Z3335,Z3335⟩,(R Z4506 u124 124)⟩,⟨⟨Z798,(R Z5212 u91 91),Z798,Z798⟩,⟨Z1963,Z5714,Z1963,Z1963⟩,⟨Z3619,(R Z7333 u28 28),Z3619,Z3619⟩,(R (R Z4753 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4913 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1123 u94 94),(R Z5446 u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5847,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨(R Z4050 u84 84),(R (R (R Z7648 u28 28) u44 44) u108 108),(R Z4050 u84 84),(R Z4050 u84 84)⟩⟩,⟨⟨(R Z461 u26 26),Z5008,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z5545,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨(R u126 (R u118 Z2815 118) 126),Z6921,(R u126 (R u118 Z2815 118) 126),(R u126 (R u118 Z2815 118) 126)⟩,(R Z4338 u91 91)⟩,⟨⟨Z663,(R Z5123 u84 84),Z663,Z663⟩,⟨(R (R Z1815 u107 107) u115 115),Z5640,(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,⟨Z3385,(R (R Z7184 u44 44) u108 108),Z3385,Z3385⟩,Z4566⟩,⟨⟨(R u65 Z840 65),Z5235,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2013 71),(R Z5736 u124 124),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3778,(R (R Z7419 u44 44) u108 108),Z3778,Z3778⟩,Z4777⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4800 u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z877,Z5243,Z877,Z877⟩,⟨(R u71 Z2022 71),Z5747,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3789,(R Z7446 u28 28),Z3789,Z3789⟩⟩,⟨⟨Z247,(R Z4918 u84 84),Z247,Z247⟩,⟨(R u7 Z1143 7),(R (R Z5452 u91 91) u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2429,(R Z5858 u124 124),Z2429,Z2429⟩,⟨(R Z4064 u91 91),(R (R (R Z7683 u44 44) u52 52) u108 108),(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩,⟨⟨Z473,Z5015,Z473,Z473⟩,⟨Z1574,(R Z5553 u107 107),Z1574,Z1574⟩,⟨Z2826,Z6939,Z2826,Z2826⟩,(R Z4348 u91 91)⟩,⟨⟨Z683,(R Z5131 u84 84),Z683,Z683⟩,⟨Z1822,(R Z5648 u124 124),Z1822,Z1822⟩,⟨Z3422,Z7203,Z3422,Z3422⟩,(R Z4582 u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4834,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z943,(R Z5268 u107 107),Z943,Z943⟩,⟨Z2071,(R Z5769 u115 115),Z2071,Z2071⟩,⟨Z3854,(R Z7499 u52 52),Z3854,Z3854⟩⟩,⟨⟨(R u7 Z314 7),(R Z4956 u91 91),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1195,(R (R Z5471 u91 91) u124 124),Z1195,Z1195⟩,⟨(R (R Z2505 u108 108) u128 128),Z6779,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨(R Z4116 u124 124),(R (R Z7739 u28 28) u52 52),(R Z4116 u124 124),(R Z4116 u124 124)⟩⟩,⟨⟨(R Z541 u107 107),(R Z5042 u115 115),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5582 u124 124),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6993 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z4408⟩,⟨⟨(R u71 Z740 71),(R (R Z5152 u84 84) u115 115),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1871,(R Z5670 u124 124),Z1871,Z1871⟩,⟨Z3505,(R (R Z7261 u44 44) u108 108),Z3505,Z3505⟩,Z4652⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4862,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1050,(R Z5290 u124 124),Z1050,Z1050⟩,⟨(R (R Z2160 u44 44) u58 58),(R (R Z5794 u107 107) u124 124),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R Z3939 u107 107),(R Z7559 u52 52),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩,⟨⟨(R u71 Z333 71),Z4976,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1233 u84 84),(R Z5503 u91 91),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R (R Z2634 u52 52) u59 59),(R (R Z6825 u44 44) u108 108),(R (R Z2634 u52 52) u59 59),(R (R Z2634 u52 52) u59 59)⟩,⟨(R (R Z4170 u84 84) u115 115),(R (R Z7787 u44 44) u108 108),(R (R Z4170 u84 84) u115 115),(R (R Z4170 u84 84) u115 115)⟩⟩,⟨⟨Z586,(R Z5070 u84 84),Z586,Z586⟩,⟨Z1723,Z5605,Z1723,Z1723⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z7044,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,Z4472⟩,⟨⟨Z782,(R Z5179 u84 84),Z782,Z782⟩,⟨Z1928,(R Z5698 u115 115),Z1928,Z1928⟩,⟨Z3589,(R (R Z7303 u44 44) u108 108),Z3589,Z3589⟩,(R Z4722 u124 124)⟩⟩,⟨⟨⟨Z163,(R Z4894 u115 115),Z163,Z163⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5423 u91 91),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R (R Z2344 u105 105) u110 110) u125 125),(R Z5826 u124 124),(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R (R Z2344 u105 105) u110 110) u125 125)⟩,⟨Z4010,(R (R Z7614 u44 44) u108 108),Z4010,Z4010⟩⟩,⟨⟨(R u71 Z367 71),Z4995,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1445 u84 84) u91 91) u124 124),Z5532,(R (R (R Z1445 u84 84) u91 91) u124 124),(R (R (R Z1445 u84 84) u91 91) u124 124)⟩,⟨(R u118 Z2749 118),Z6884,(R u118 Z2749 118),(R u118 Z2749 118)⟩,⟨Z4230,(R (R (R Z7828 u44 44) u52 52) u108 108),Z4230,Z4230⟩⟩,⟨⟨Z646,(R Z5107 u84 84),Z646,Z646⟩,⟨Z1762,(R (R Z5623 u107 107) u124 124),Z1762,Z1762⟩,⟨Z3352,(R (R Z7163 u44 44) u108 108),Z3352,Z3352⟩,Z4524⟩,⟨⟨Z804,(R Z5219 u91 91),Z804,Z804⟩,⟨(R u7 Z1984 7),(R (R Z5723 u107 107) u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3656,(R (R (R Z7358 u28 28) u44 44) u108 108),Z3656,Z3656⟩,(R Z4758 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4806 u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u90 Z895 90),Z5250,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z2042,(R Z5755 u107 107),Z2042,Z2042⟩,⟨Z3806,(R Z7459 u52 52),Z3806,Z3806⟩⟩,⟨⟨Z268,Z4925,Z268,Z268⟩,⟨(R u71 Z1158 71),(R Z5458 u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u127 Z2437 127),Z6715,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z4078,(R (R (R Z7693 u28 28) u44 44) u108 108),Z4078,Z4078⟩⟩,⟨⟨(R u90 Z480 90),(R Z5019 u124 124),(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R u127 Z1583 127),Z5566,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2838,Z6950,Z2838,Z2838⟩,(R Z4358 u91 91)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5136 u84 84) u124 124),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1843 u44 44) u52 52),Z5656,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z3430,Z7216,Z3430,Z3430⟩,(R Z4598 u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4839,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z969 u91 91) u115 115),(R Z5272 u115 115),(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨Z2077,(R Z5774 u115 115),Z2077,Z2077⟩,⟨Z3861,Z7506,Z3861,Z3861⟩⟩,⟨⟨(R u71 Z320 71),(R Z4960 u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1203,(R Z5482 u91 91),Z1203,Z1203⟩,⟨(R u57 Z2518 57),Z6794,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨(R Z4140 u84 84),(R (R Z7746 u28 28) u52 52),(R Z4140 u84 84),(R Z4140 u84 84)⟩⟩,⟨⟨Z546,Z5051,Z546,Z546⟩,⟨Z1649,Z5590,Z1649,Z1649⟩,⟨Z2911,(R (R Z6999 u28 28) u52 52),Z2911,Z2911⟩,Z4430⟩,⟨⟨(R u71 Z748 71),(R (R Z5161 u84 84) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1899,(R Z5682 u115 115),Z1899,Z1899⟩,⟨Z3522,(R Z7270 u52 52),Z3522,Z3522⟩,Z4662⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4866 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1064,(R Z5296 u124 124),Z1064,Z1064⟩,⟨(R (R (R Z2187 u105 105) u110 110) u122 122),(R (R Z5805 u107 107) u124 124),(R (R (R Z2187 u105 105) u110 110) u122 122),(R (R (R Z2187 u105 105) u110 110) u122 122)⟩,⟨(R Z3977 u84 84),Z7569,(R Z3977 u84 84),(R Z3977 u84 84)⟩⟩,⟨⟨(R u7 Z338 7),Z4981,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z5511,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨(R (R Z2713 u115 115) u124 124),(R (R (R Z6844 u28 28) u44 44) u108 108),(R (R Z2713 u115 115) u124 124),(R (R Z2713 u115 115) u124 124)⟩,⟨(R (R Z4182 u84 84) u124 124),(R Z7801 u52 52),(R (R Z4182 u84 84) u124 124),(R (R Z4182 u84 84) u124 124)⟩⟩,⟨⟨(R Z597 u108 108),(R (R Z5091 u84 84) u91 91),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1740,Z5610,Z1740,Z1740⟩,⟨(R u127 Z3257 127),Z7056,(R u127 Z3257 127),(R u127 Z3257 127)⟩,Z4486⟩,⟨⟨Z788,(R (R (R Z5185 u84 84) u115 115) u124 124),Z788,Z788⟩,⟨Z1937,(R Z5703 u124 124),Z1937,Z1937⟩,⟨Z3596,Z7311,Z3596,Z3596⟩,Z4740⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4904 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u118 Z1106 118),(R Z5433 u91 91),(R u118 Z1106 118),(R u118 Z1106 118)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z5833 u124 124),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z4026,(R (R Z7627 u44 44) u108 108),Z4026,Z4026⟩⟩,⟨⟨(R u1 Z389 1),Z4999,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5536,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 (R u118 Z2800 118) 126),Z6909,(R u126 (R u118 Z2800 118) 126),(R u126 (R u118 Z2800 118) 126)⟩,⟨(R Z4248 u124 124),(R (R (R Z7844 u44 44) u52 52) u108 108),(R Z4248 u124 124),(R Z4248 u124 124)⟩⟩,⟨⟨Z651,(R Z5112 u84 84),Z651,Z651⟩,⟨Z1771,(R Z5630 u124 124),Z1771,Z1771⟩,⟨Z3372,Z7173,Z3372,Z3372⟩,(R Z4536 u115 115)⟩,⟨⟨Z808,Z5225,Z808,Z808⟩,⟨(R u7 Z1992 7),Z5728,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3716,Z7398,Z3716,Z3716⟩,(R Z4765 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4811 u91 91) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 Z910 90),(R Z5256 u124 124),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2053,(R (R Z5759 u107 107) u124 124),Z2053,Z2053⟩,⟨Z3828,(R (R Z7470 u44 44) u108 108),Z3828,Z3828⟩⟩,⟨⟨Z288,Z4929,Z288,Z288⟩,⟨(R u71 Z1167 71),(R (R Z5462 u91 91) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2454,(R (R Z6760 u44 44) u108 108),Z2454,Z2454⟩,⟨Z4092,(R (R Z7714 u44 44) u108 108),Z4092,Z4092⟩⟩,⟨⟨(R u90 Z486 90),Z5032,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u127 Z1595 127),(R Z5572 u115 115),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u127 Z2860 127),Z6973,(R u127 Z2860 127),(R u127 Z2860 127)⟩,Z4376⟩,⟨⟨(R u7 Z707 7),(R Z5142 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1860,(R Z5661 u124 124),Z1860,Z1860⟩,⟨Z3470,Z7232,Z3470,Z3470⟩,(R (R Z4614 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4845,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z982,(R Z5277 u107 107),Z982,Z982⟩,⟨Z2081,(R Z5779 u115 115),Z2081,Z2081⟩,⟨Z3866,(R (R Z7518 u44 44) u108 108),Z3866,Z3866⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4964 u91 91) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1217,(R Z5490 u91 91),Z1217,Z1217⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z6802 u44 44) u108 108),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨(R Z4150 u84 84),(R (R Z7757 u28 28) u52 52),(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩,⟨⟨Z557,(R Z5061 u84 84),Z557,Z557⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5596 u124 124),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u118 Z2920 118),(R Z7025 u52 52),(R u118 Z2920 118),(R u118 Z2920 118)⟩,Z4446⟩,⟨⟨Z764,(R Z5166 u84 84),Z764,Z764⟩,⟨Z1914,Z5687,Z1914,Z1914⟩,⟨Z3530,(R (R Z7283 u44 44) u108 108),Z3530,Z3530⟩,Z4682⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4879,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1073,(R Z5303 u115 115),Z1073,Z1073⟩,⟨(R (R Z2210 u44 44) u59 59),(R (R Z5814 u107 107) u124 124),(R (R Z2210 u44 44) u59 59),(R (R Z2210 u44 44) u59 59)⟩,⟨Z3982,Z7581,Z3982,Z3982⟩⟩,⟨⟨(R u7 Z343 7),(R Z4986 u115 115),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1352,(R Z5519 u124 124),Z1352,Z1352⟩,⟨(R (R (R Z2717 u84 84) u115 115) u124 124),(R Z6861 u52 52),(R (R (R Z2717 u84 84) u115 115) u124 124),(R (R (R Z2717 u84 84) u115 115) u124 124)⟩,⟨Z4206,(R (R Z7812 u44 44) u108 108),Z4206,Z4206⟩⟩,⟨⟨Z621,(R (R (R Z5097 u84 84) u91 91) u115 115),Z621,Z621⟩,⟨Z1751,Z5614,Z1751,Z1751⟩,⟨Z3321,(R (R Z7078 u44 44) u108 108),Z3321,Z3321⟩,Z4500⟩,⟨⟨Z795,(R Z5209 u91 91),Z795,Z795⟩,⟨(R u118 Z1956 118),Z5711,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z3614,(R (R Z7328 u44 44) u108 108),Z3614,Z3614⟩,Z4747⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4910 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u118 Z1115 118),(R (R Z5441 u91 91) u124 124),(R u118 Z1115 118),(R u118 Z1115 118)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5840,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z4038,(R (R Z7639 u44 44) u108 108),Z4038,Z4038⟩⟩,⟨⟨(R u65 Z424 65),Z5005,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),(R Z5540 u124 124),(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨(R u126 (R u118 Z2809 118) 126),Z6918,(R u126 (R u118 Z2809 118) 126),(R u126 (R u118 Z2809 118) 126)⟩,(R Z4328 u91 91)⟩,⟨⟨(R u46 Z656 46),(R (R Z5118 u84 84) u107 107),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1788,(R Z5636 u124 124),Z1788,Z1788⟩,⟨Z3378,Z7177,Z3378,Z3378⟩,(R Z4554 u107 107)⟩,⟨⟨(R u1 Z814 1),Z5231,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2007 71),(R Z5733 u115 115),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3763,(R (R Z7407 u44 44) u108 108),Z3763,Z3763⟩,Z4772⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4824 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z932,Z5262,Z932,Z932⟩,⟨Z2067,Z5764,Z2067,Z2067⟩,⟨Z3833,Z7489,Z3833,Z3833⟩⟩,⟨⟨Z295,Z4934,Z295,Z295⟩,⟨(R u71 Z1174 71),(R Z5467 u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2489,Z6766,Z2489,Z2489⟩,⟨Z4108,(R (R Z7727 u44 44) u108 108),Z4108,Z4108⟩⟩,⟨⟨Z514,(R Z5037 u115 115),Z514,Z514⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5577 u115 115),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2878,(R Z6982 u28 28),Z2878,Z2878⟩,Z4393⟩,⟨⟨(R u7 Z722 7),(R (R Z5148 u84 84) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1867,Z5666,Z1867,Z1867⟩,⟨Z3489,(R (R Z7244 u44 44) u108 108),Z3489,Z3489⟩,Z4636⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4856,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1032,Z5285,Z1032,Z1032⟩,⟨(R u57 Z2095 57),(R Z5786 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3895,Z7547,Z3895,Z3895⟩⟩,⟨⟨(R u71 Z329 71),Z4971,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1229 u84 84),(R Z5495 u91 91),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u118 Z2605 118),(R (R Z6814 u44 44) u108 108),(R u118 Z2605 118),(R u118 Z2605 118)⟩,⟨(R Z4162 u84 84),(R (R (R Z7765 u28 28) u44 44) u108 108),(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩,⟨⟨Z573,(R Z5066 u84 84),Z573,Z573⟩,⟨(R u65 Z1692 65),Z5601,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),Z7037,(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61)⟩,Z4458⟩,⟨⟨Z774,(R Z5172 u84 84),Z774,Z774⟩,⟨Z1922,(R Z5691 u124 124),Z1922,Z1922⟩,⟨Z3550,Z7295,Z3550,Z3550⟩,(R Z4700 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4889 u115 115),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,(R Z5308 u124 124),Z1079,Z1079⟩,⟨(R u46 Z2304 46),(R Z5821 u124 124),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3994,(R (R Z7595 u28 28) u52 52),Z3994,Z3994⟩⟩,⟨⟨(R u71 Z363 71),Z4991,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1364 u28 28) u59 59),Z5526,(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z6874 u44 44) u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z4218 u107 107),(R (R Z7819 u44 44) u108 108),(R Z4218 u107 107),(R Z4218 u107 107)⟩⟩,⟨⟨Z632,(R Z5103 u84 84),Z632,Z632⟩,⟨Z1758,(R Z5619 u107 107),Z1758,Z1758⟩,⟨Z3337,(R (R (R Z7133 u28 28) u44 44) u108 108),Z3337,Z3337⟩,(R Z4508 u124 124)⟩,⟨⟨Z799,(R Z5215 u91 91),Z799,Z799⟩,⟨(R u118 Z1966 118),(R Z5715 u124 124),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z3620,Z7334,Z3620,Z3620⟩,(R Z4754 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4914 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5447 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5848 u124 124),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨(R Z4052 u84 84),(R (R Z7650 u28 28) u52 52),(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩,⟨⟨Z462,Z5009,Z462,Z462⟩,⟨Z1553,(R Z5546 u115 115),Z1553,Z1553⟩,⟨(R u126 (R u118 Z2816 118) 126),(R Z6922 u28 28),(R u126 (R u118 Z2816 118) 126),(R u126 (R u118 Z2816 118) 126)⟩,(R Z4340 u91 91)⟩,⟨⟨(R u46 Z665 46),(R (R Z5125 u84 84) u124 124),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R (R Z1816 u107 107) u115 115),(R Z5641 u124 124),(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,⟨Z3388,(R Z7186 u52 52),Z3388,Z3388⟩,Z4568⟩,⟨⟨(R u65 Z843 65),Z5237,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2016 71),Z5740,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3783,(R Z7421 u52 52),Z3783,Z3783⟩,Z4778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4802 u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z885 u26 26),(R Z5245 u124 124),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2030,(R Z5748 u124 124),Z2030,Z2030⟩,⟨Z3801,(R (R (R Z7449 u28 28) u44 44) u108 108),Z3801,Z3801⟩⟩,⟨⟨Z263,(R (R Z4919 u84 84) u124 124),Z263,Z263⟩,⟨(R u7 Z1146 7),(R Z5454 u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u127 Z2430 127),(R Z5860 u124 124),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z4068,(R Z7688 u28 28),Z4068,Z4068⟩⟩,⟨⟨(R u90 Z476 90),(R Z5016 u115 115),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1578 u63 63),Z5559,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2828,(R (R Z6942 u44 44) u108 108),Z2828,Z2828⟩,(R (R Z4350 u91 91) u115 115)⟩,⟨⟨Z689,(R Z5132 u84 84),Z689,Z689⟩,⟨Z1825,(R Z5650 u124 124),Z1825,Z1825⟩,⟨Z3424,Z7204,Z3424,Z3424⟩,(R Z4584 u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4835,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z964 u84 84) u91 91),Z5269,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z2073,Z5770,Z2073,Z2073⟩,⟨Z3858,Z7501,Z3858,Z3858⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4957 u91 91) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1197,(R (R Z5477 u91 91) u107 107),Z1197,Z1197⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),Z6780,(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,⟨(R (R Z4130 u84 84) u91 91),(R Z7742 u28 28),(R (R Z4130 u84 84) u91 91),(R (R Z4130 u84 84) u91 91)⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),Z5043,(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨Z1637,(R Z5584 u124 124),Z1637,Z1637⟩,⟨(R u118 Z2905 118),(R Z6995 u28 28),(R u118 Z2905 118),(R u118 Z2905 118)⟩,(R Z4416 u124 124)⟩,⟨⟨(R u71 Z742 71),(R Z5153 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1874,(R Z5677 u107 107),Z1874,Z1874⟩,⟨Z3512,Z7266,Z3512,Z3512⟩,(R Z4654 u115 115)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4863 u115 115),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1051,Z5292,Z1051,Z1051⟩,⟨(R (R (R (R Z2183 u105 105) u108 108) u110 110) u122 122),(R Z5796 u107 107),(R (R (R (R Z2183 u105 105) u108 108) u110 110) u122 122),(R (R (R (R Z2183 u105 105) u108 108) u110 110) u122 122)⟩,⟨Z3947,Z7560,Z3947,Z3947⟩⟩,⟨⟨(R u7 Z335 7),(R Z4977 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1234 u84 84),(R (R Z5504 u91 91) u124 124),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R (R Z2635 u52 52) u59 59),(R Z6829 u28 28),(R (R Z2635 u52 52) u59 59),(R (R Z2635 u52 52) u59 59)⟩,⟨(R (R Z4172 u84 84) u115 115),(R (R (R Z7792 u44 44) u52 52) u108 108),(R (R Z4172 u84 84) u115 115),(R (R Z4172 u84 84) u115 115)⟩⟩,⟨⟨Z589,(R (R Z5071 u84 84) u124 124),Z589,Z589⟩,⟨Z1724,(R Z5606 u124 124),Z1724,Z1724⟩,⟨(R u127 (R u123 Z3254 123) 127),(R (R Z7049 u44 44) u108 108),(R u127 (R u123 Z3254 123) 127),(R u127 (R u123 Z3254 123) 127)⟩,Z4474⟩,⟨⟨Z783,(R Z5180 u84 84),Z783,Z783⟩,⟨(R u46 Z1929 46),(R Z5699 u115 115),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z3591,Z7307,Z3591,Z3591⟩,(R Z4733 u84 84)⟩⟩,⟨⟨⟨Z164,(R (R Z4896 u115 115) u124 124),Z164,Z164⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5425 u91 91),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5828 u115 115),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨(R Z4014 u107 107),(R (R Z7619 u44 44) u108 108),(R Z4014 u107 107),(R Z4014 u107 107)⟩⟩,⟨⟨(R u71 Z368 71),Z4996,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1447,(R Z5533 u107 107),Z1447,Z1447⟩,⟨(R u118 Z2755 118),Z6889,(R u118 Z2755 118),(R u118 Z2755 118)⟩,⟨Z4238,(R (R Z7829 u44 44) u108 108),Z4238,Z4238⟩⟩,⟨⟨Z647,(R Z5108 u84 84),Z647,Z647⟩,⟨Z1763,Z5625,Z1763,Z1763⟩,⟨Z3353,(R Z7165 u52 52),Z3353,Z3353⟩,Z4528⟩,⟨⟨Z805,(R (R Z5220 u91 91) u124 124),Z805,Z805⟩,⟨(R u7 Z1986 7),Z5725,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3689,(R (R Z7373 u44 44) u108 108),Z3689,Z3689⟩,(R Z4761 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4807 u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u90 Z899 90),Z5252,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z2044,(R (R Z5756 u107 107) u115 115),Z2044,Z2044⟩,⟨Z3818,Z7461,Z3818,Z3818⟩⟩,⟨⟨Z269,Z4926,Z269,Z269⟩,⟨(R u71 Z1161 71),(R (R Z5459 u91 91) u115 115),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u127 Z2441 127),(R (R Z6727 u44 44) u108 108),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z4080,(R (R Z7695 u28 28) u52 52),Z4080,Z4080⟩⟩,⟨⟨(R u90 Z482 90),(R (R Z5027 u107 107) u124 124),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨(R u127 Z1588 127),(R Z5567 u115 115),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2850 u63 63),(R (R Z6955 u44 44) u108 108),(R Z2850 u63 63),(R Z2850 u63 63)⟩,(R Z4360 u91 91)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5138 u84 84),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1854,Z5657,Z1854,Z1854⟩,⟨Z3437,(R Z7217 u28 28),Z3437,Z3437⟩,(R Z4606 u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4841,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z971,Z5273,Z971,Z971⟩,⟨Z2078,Z5775,Z2078,Z2078⟩,⟨Z3862,(R (R Z7508 u44 44) u108 108),Z3862,Z3862⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4961 u91 91) u115 115),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1205,(R Z5484 u91 91),Z1205,Z1205⟩,⟨Z2560,Z6795,Z2560,Z2560⟩,⟨(R Z4142 u84 84),(R (R (R Z7750 u28 28) u44 44) u108 108),(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩,⟨⟨Z547,(R Z5052 u124 124),Z547,Z547⟩,⟨(R Z1653 u94 94),Z5591,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2914,(R (R Z7012 u44 44) u108 108),Z2914,Z2914⟩,(R Z4434 u107 107)⟩,⟨⟨(R u71 Z749 71),(R (R Z5162 u84 84) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1905,Z5683,Z1905,Z1905⟩,⟨Z3524,(R (R Z7274 u44 44) u108 108),Z3524,Z3524⟩,(R Z4666 u124 124)⟩⟩,⟨⟨⟨Z88,Z4876,Z88,Z88⟩,⟨Z1067,Z5299,Z1067,Z1067⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R Z5807 u107 107) u115 115),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨(R Z3978 u84 84),Z7572,(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩,⟨⟨(R u7 Z339 7),Z4983,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z5514,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R (R (R Z2714 u84 84) u115 115) u124 124),(R (R Z6846 u28 28) u52 52),(R (R (R Z2714 u84 84) u115 115) u124 124),(R (R (R Z2714 u84 84) u115 115) u124 124)⟩,⟨(R (R Z4184 u84 84) u124 124),(R (R Z7804 u44 44) u108 108),(R (R Z4184 u84 84) u124 124),(R (R Z4184 u84 84) u124 124)⟩⟩,⟨⟨(R Z598 u108 108),(R (R Z5092 u84 84) u91 91),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1743,Z5611,Z1743,Z1743⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R Z7064 u44 44) u108 108),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,Z4490⟩,⟨⟨Z790,(R Z5187 u84 84),Z790,Z790⟩,⟨Z1951,(R Z5705 u124 124),Z1951,Z1951⟩,⟨Z3610,Z7313,Z3610,Z3610⟩,Z4741⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z4906 u84 84) u91 91),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1108,(R Z5437 u91 91),Z1108,Z1108⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5835 u124 124),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨(R Z4030 u115 115),(R (R (R Z7628 u44 44) u52 52) u108 108),(R Z4030 u115 115),(R Z4030 u115 115)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5000 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5537 u115 115),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 (R u118 Z2803 118) 126),Z6911,(R u126 (R u118 Z2803 118) 126),(R u126 (R u118 Z2803 118) 126)⟩,⟨(R Z4318 u91 91),(R (R Z7845 u44 44) u108 108),(R Z4318 u91 91),(R Z4318 u91 91)⟩⟩,⟨⟨Z652,(R (R Z5113 u84 84) u124 124),Z652,Z652⟩,⟨Z1773,Z5632,Z1773,Z1773⟩,⟨Z3373,Z7174,Z3373,Z3373⟩,Z4540⟩,⟨⟨Z809,Z5227,Z809,Z809⟩,⟨(R u7 Z1993 7),Z5729,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3756,Z7399,Z3756,Z3756⟩,(R (R Z4766 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4815,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z913 u84 84),Z5258,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2058,Z5761,Z2058,Z2058⟩,⟨Z3829,(R Z7472 u52 52),Z3829,Z3829⟩⟩,⟨⟨Z291,Z4930,Z291,Z291⟩,⟨(R u71 Z1169 71),(R (R Z5464 u91 91) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2463,(R Z6762 u52 52),Z2463,Z2463⟩,⟨Z4096,(R Z7716 u52 52),Z4096,Z4096⟩⟩,⟨⟨Z488,Z5033,Z488,Z488⟩,⟨(R Z1600 u91 91),Z5573,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u127 Z2865 127),Z6976,(R u127 Z2865 127),(R u127 Z2865 127)⟩,Z4384⟩,⟨⟨(R u7 Z710 7),(R (R Z5143 u84 84) u115 115),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1863,(R Z5663 u107 107),Z1863,Z1863⟩,⟨Z3471,(R (R Z7234 u44 44) u108 108),Z3471,Z3471⟩,(R (R Z4616 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4846,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5278 u107 107),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2082,(R (R Z5781 u115 115) u124 124),Z2082,Z2082⟩,⟨Z3868,(R Z7520 u52 52),Z3868,Z3868⟩⟩,⟨⟨(R u71 Z326 71),Z4967,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1222,(R Z5491 u91 91),Z1222,Z1222⟩,⟨(R u118 Z2598 118),(R Z6804 u52 52),(R u118 Z2598 118),(R u118 Z2598 118)⟩,⟨(R Z4152 u84 84),(R (R (R Z7759 u28 28) u44 44) u108 108),(R Z4152 u84 84),(R Z4152 u84 84)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z5062 u84 84),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5598,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2923,(R (R Z7027 u44 44) u108 108),Z2923,Z2923⟩,(R Z4450 u115 115)⟩,⟨⟨Z770,(R Z5168 u84 84),Z770,Z770⟩,⟨Z1919,(R Z5688 u115 115),Z1919,Z1919⟩,⟨Z3534,(R (R (R Z7288 u44 44) u52 52) u108 108),Z3534,Z3534⟩,Z4684⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4881 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1074,(R Z5304 u115 115),Z1074,Z1074⟩,⟨(R (R Z2212 u44 44) u59 59),Z5817,(R (R Z2212 u44 44) u59 59),(R (R Z2212 u44 44) u59 59)⟩,⟨(R Z3989 u91 91),(R (R Z7584 u44 44) u108 108),(R Z3989 u91 91),(R Z3989 u91 91)⟩⟩,⟨⟨(R u7 Z344 7),Z4987,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1353,Z5521,Z1353,Z1353⟩,⟨(R (R Z2718 u84 84) u124 124),(R (R Z6865 u44 44) u108 108),(R (R Z2718 u84 84) u124 124),(R (R Z2718 u84 84) u124 124)⟩,⟨Z4208,(R (R (R Z7813 u44 44) u52 52) u108 108),Z4208,Z4208⟩⟩,⟨⟨Z628,(R (R Z5098 u84 84) u91 91),Z628,Z628⟩,⟨Z1752,(R Z5615 u124 124),Z1752,Z1752⟩,⟨Z3326,Z7095,Z3326,Z3326⟩,Z4502⟩,⟨⟨Z796,(R Z5210 u91 91),Z796,Z796⟩,⟨(R u118 Z1960 118),(R Z5712 u115 115),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z3616,(R Z7330 u52 52),Z3616,Z3616⟩,(R Z4749 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4911 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u118 Z1118 118),(R Z5443 u91 91),(R u118 Z1118 118),(R u118 Z1118 118)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5841 u124 124),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨(R Z4042 u124 124),(R Z7641 u52 52),(R Z4042 u124 124),(R Z4042 u124 124)⟩⟩,⟨⟨Z440,Z5006,Z440,Z440⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z5543,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨(R u126 (R u118 Z2812 118) 126),Z6919,(R u126 (R u118 Z2812 118) 126),(R u126 (R u118 Z2812 118) 126)⟩,(R Z4330 u91 91)⟩,⟨⟨Z657,(R Z5120 u84 84),Z657,Z657⟩,⟨Z1792,(R Z5638 u115 115),Z1792,Z1792⟩,⟨Z3382,Z7179,Z3382,Z3382⟩,Z4560⟩,⟨⟨(R u1 Z817 1),Z5232,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2010 71),Z5734,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3775,Z7412,Z3775,Z3775⟩,Z4773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4828,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z935,(R Z5263 u115 115),Z935,Z935⟩,⟨Z2068,Z5765,Z2068,Z2068⟩,⟨Z3835,(R Z7491 u28 28),Z3835,Z3835⟩⟩,⟨⟨Z296,(R Z4935 u124 124),Z296,Z296⟩,⟨Z1177,(R (R Z5468 u91 91) u115 115),Z1177,Z1177⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),Z6767,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,⟨Z4110,(R (R (R Z7728 u44 44) u52 52) u108 108),Z4110,Z4110⟩⟩,⟨⟨Z515,Z5038,Z515,Z515⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5578 u115 115),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2888,Z6983,Z2888,Z2888⟩,Z4394⟩,⟨⟨(R u7 Z723 7),(R Z5149 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1868 u108 108),(R Z5667 u115 115),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z3498,(R Z7246 u52 52),Z3498,Z3498⟩,Z4640⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4857 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1044,Z5286,Z1044,Z1044⟩,⟨Z2136,(R Z5789 u107 107),Z2136,Z2136⟩,⟨Z3898,(R (R Z7548 u44 44) u108 108),Z3898,Z3898⟩⟩,⟨⟨(R u71 Z330 71),Z4972,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1230 u84 84),(R Z5496 u91 91),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R (R Z2610 u113 113) u122 122),(R Z6816 u52 52),(R (R Z2610 u113 113) u122 122),(R (R Z2610 u113 113) u122 122)⟩,⟨(R Z4164 u84 84),(R (R Z7766 u28 28) u52 52),(R Z4164 u84 84),(R Z4164 u84 84)⟩⟩,⟨⟨Z575,(R Z5067 u84 84),Z575,Z575⟩,⟨(R u65 Z1698 65),Z5602,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R (R (R Z3092 u44 44) u52 52) u58 58) u59 59) u64 64),Z7038,(R (R (R (R (R Z3092 u44 44) u52 52) u58 58) u59 59) u64 64),(R (R (R (R (R Z3092 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,Z4460⟩,⟨⟨Z777,(R Z5174 u84 84),Z777,Z777⟩,⟨Z1923,Z5694,Z1923,Z1923⟩,⟨Z3572,Z7296,Z3572,Z3572⟩,(R (R Z4702 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4890,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1082,(R Z5310 u124 124),Z1082,Z1082⟩,⟨Z2310,(R Z5823 u115 115),Z2310,Z2310⟩,⟨Z3998,(R (R Z7601 u44 44) u108 108),Z3998,Z3998⟩⟩,⟨⟨(R u71 Z364 71),Z4992,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1365 u28 28) u59 59),Z5528,(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6876 u52 52),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z4224,(R (R Z7823 u44 44) u108 108),Z4224,Z4224⟩⟩,⟨⟨Z635,(R Z5104 u84 84),Z635,Z635⟩,⟨Z1759,(R (R Z5620 u107 107) u115 115),Z1759,Z1759⟩,⟨Z3339,(R (R Z7148 u44 44) u108 108),Z3339,Z3339⟩,Z4514⟩,⟨⟨Z800,(R Z5216 u91 91),Z800,Z800⟩,⟨(R u118 Z1969 118),(R Z5717 u107 107),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z3642,Z7337,Z3642,Z3642⟩,(R Z4755 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4915 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5448 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2401,(R Z5850 u124 124),Z2401,Z2401⟩,⟨Z4054,Z7654,Z4054,Z4054⟩⟩,⟨⟨(R Z464 u26 26),(R Z5010 u124 124),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1554,Z5547,Z1554,Z1554⟩,⟨(R u126 (R u118 Z2818 118) 126),Z6925,(R u126 (R u118 Z2818 118) 126),(R u126 (R u118 Z2818 118) 126)⟩,(R Z4342 u91 91)⟩,⟨⟨(R u46 Z667 46),(R Z5127 u84 84),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R (R Z1817 u107 107) u115 115),(R Z5643 u115 115),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨Z3390,Z7195,Z3390,Z3390⟩,(R Z4570 u115 115)⟩,⟨⟨(R u65 Z849 65),(R Z5238 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2018 71),(R Z5741 u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3784,Z7423,Z3784,Z3784⟩,Z4780⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22490 ok22490)
