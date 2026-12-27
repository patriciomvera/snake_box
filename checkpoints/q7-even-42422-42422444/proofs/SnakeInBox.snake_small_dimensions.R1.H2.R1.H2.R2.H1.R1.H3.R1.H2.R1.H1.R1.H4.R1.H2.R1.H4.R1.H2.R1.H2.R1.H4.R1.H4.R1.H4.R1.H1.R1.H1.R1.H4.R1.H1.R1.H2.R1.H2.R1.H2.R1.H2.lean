import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s22706 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136347495530520) (lf 90117) (lf 90117)) (node (lf 1368201) (lf 9150611986836148224064) (lf 1368201) (lf 1368201)) (node (lf 14295916691) (lf 7674737328758622568468) (lf 14295916691) (lf 14295916691)) (lf 140204310388959)) (node (node (lf 95118293049477) (lf 1026906483658948636) (lf 95118293049477) (lf 95118293049477)) (node (lf 12953460881) (lf 1026940568519524438) (lf 12953460881) (lf 12953460881)) (node (lf 123710025195727) (lf 7305766425083811184672) (lf 123710025195727) (lf 123710025195727)) (lf 3244337)) (node (node (lf 14295408773) (lf 8043735273822407524396) (lf 14295408773) (lf 14295408773)) (node (lf 4362477601) (lf 828743704423596040) (lf 4362477601) (lf 4362477601)) (node (lf 65427854647335) (lf 891820490707484740) (lf 65427854647335) (lf 65427854647335)) (lf 3408241)) (node (node (lf 14966579355) (lf 1026920777310191670) (lf 14966579355) (lf 14966579355)) (node (lf 58829979623499) (lf 972886380290555912) (lf 58829979623499) (lf 58829979623499)) (lf 140203773485263) (lf 1116998268757737479))) (node (node (node (lf 1597579) (lf 1008926169741606936) (lf 1597579) (lf 1597579)) (node (lf 15772016811) (lf 1117009263874179148) (lf 15772016811) (lf 15772016811)) (node (lf 990910679573217476) (lf 972874286601994262) (lf 990910679573217476) (lf 990910679573217476)) (lf 3547567)) (node (node (lf 1302663) (lf 1116978477548617756) (lf 1302663) (lf 1302663)) (node (lf 135802505339063) (lf 1117021358502264918) (lf 135802505339063) (lf 135802505339063)) (node (lf 1585320401457250336) (lf 972881984123027492) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3342663)) (node (node (lf 18143619768341) (lf 8412697176895033917484) (lf 18143619768341) (lf 18143619768341)) (node (lf 13624713411) (lf 8191029983444245594120) (lf 13624713411) (lf 13624713411)) (node (lf 2040037) (lf 972885284402790462) (lf 2040037) (lf 2040037)) (lf 3416479)) (node (node (lf 123705863938193) (lf 8634112154473037873206) (lf 123705863938193) (lf 123705863938193)) (node (lf 1695823) (lf 7305631306099873546252) (lf 1695823) (lf 1695823)) (lf 16175194321) (lf 139647037456470))) (node (node (node (lf 10000375941) (lf 6715389547731715719196) (lf 10000375941) (lf 10000375941)) (node (lf 130304007577741) (lf 1117024657037197388) (lf 130304007577741) (lf 130304007577741)) (node (lf 16644833497) (lf 7674737329858134196246) (lf 16644833497) (lf 16644833497)) (lf 3195157)) (node (node (lf 5436088337) (lf 9372026939125384740892) (lf 5436088337) (lf 5436088337)) (node (lf 1556650) (lf 9150612004428334268512) (lf 1556650) (lf 1556650)) (node (lf 1013430876934635680) (lf 7305793449980110340134) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3408215)) (node (node (lf 18143888236565) (lf 8855491092258906521644) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042086981) (lf 828753600028393480) (lf 55531042086981) (lf 55531042086981)) (node (lf 1071986469458690250) (lf 972888583474593862) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 100064618266648)) (node (node (lf 15235063971) (lf 1080969471202000960) (lf 15235063971) (lf 15235063971)) (node (lf 14966972619) (lf 7674737324360576057356) (lf 14966972619) (lf 14966972619)) (lf 2023543) (lf 1035913683047514136))) (node (node (node (lf 1677795333) (lf 819740899860201500) (lf 1677795333) (lf 1677795333)) (node (lf 12819243183) (lf 8634085149367948017748) (lf 12819243183) (lf 12819243183)) (node (lf 999920078253801626) (lf 972867690203217952) (lf 999920078253801626) (lf 999920078253801626)) (lf 3195173)) (node (node (lf 5570224147) (lf 8265006130714777223212) (lf 5570224147) (lf 5570224147)) (node (lf 12953575607) (lf 9150639029324633423974) (lf 12953575607) (lf 12953575607)) (node (lf 8634112179769926238370) (lf 882806693846089776) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391845)) (node (node (lf 990879889489035404) (lf 100061330112566) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 126457193447558) (lf 936849886690279432) (lf 126457193447558) (lf 126457193447558)) (lf 62129856897071) (lf 1116987274648551468)) (node (node (lf 15369281669) (lf 1080969471202082880) (lf 15369281669) (lf 15369281669)) (node (lf 131956429430990) (lf 7674584206371291693076) (lf 131956429430990) (lf 131956429430990)) (lf 1144050661371723958) (lf 954863182198259736)))) (node (node (node (node (lf 286739) (lf 1026937269984591896) (lf 286739) (lf 286739)) (node (lf 1351817) (lf 9371981922920320254016) (lf 1351817) (lf 1351817)) (node (lf 1744981) (lf 8191291198819703324692) (lf 1744981) (lf 1744981)) (lf 140204243271902)) (node (node (lf 774704907278172292) (lf 1144000075715411996) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8855301943827497320592) (lf 1144034160575987798) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 140202833862815) (lf 972885282389524512) (lf 140202833862815) (lf 140202833862815)) (lf 3522871)) (node (node (lf 30238650343447) (lf 8634031084182186917932) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115288670369) (lf 7453151213295266594824) (lf 106115288670369) (lf 106115288670369)) (node (lf 16040911075) (lf 1071964475802632260) (lf 16040911075) (lf 16040911075)) (lf 3391859)) (node (node (lf 53330676293663) (lf 1144014369366655030) (lf 53330676293663) (lf 53330676293663)) (node (lf 120410416439491) (lf 972888579313844232) (lf 120410416439491) (lf 120410416439491)) (lf 8855513644349823500462) (lf 9060401228))) (node (node (node (lf 7158066364012550996100) (lf 1035951066443415576) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 136347495612492) (lf 26941055131685) (lf 26941055131685)) (node (lf 47834326425623) (lf 936849887629803542) (lf 47834326425623) (lf 47834326425623)) (lf 3260681)) (node (node (lf 1695903) (lf 8634085118581622439964) (lf 1695903) (lf 1695903)) (node (lf 1107986675685179542) (lf 8412724223781565628506) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 123710025212065) (lf 7674737337554715590692) (lf 123710025212065) (lf 123710025212065)) (lf 3342667)) (node (node (lf 1261025489527685140) (lf 9150566939844758159404) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 14161600707) (lf 7674539163777948139528) (lf 14161600707) (lf 14161600707)) (node (lf 61030076604459) (lf 7453376426261984362564) (lf 61030076604459) (lf 61030076604459)) (lf 3441023)) (node (node (lf 1008894837821505680) (lf 9150639002936354357302) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 7449747535) (lf 7305676342096147333132) (lf 7449747535) (lf 7449747535)) (lf 16174948529) (lf 1035951068658057312))) (node (node (node (lf 13221666949) (lf 774704903586414620) (lf 13221666949) (lf 13221666949)) (node (lf 1062944631225090188) (lf 1026937269984608340) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1558297154224275530) (lf 972888580253368342) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3227927)) (node (node (lf 11879456909) (lf 7822239236948668891180) (lf 11879456909) (lf 11879456909)) (node (lf 532525) (lf 9150639026026098540640) (lf 532525) (lf 532525)) (node (lf 6778806307) (lf 8781532975879558823974) (lf 6778806307) (lf 6778806307)) (lf 3391835)) (node (node (lf 2214830093) (lf 9372062976718496792620) (lf 2214830093) (lf 2214830093)) (node (lf 125357547602052) (lf 972868788104249352) (lf 125357547602052) (lf 125357547602052)) (node (lf 1071985919098699946) (lf 8781587036667273412678) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 119855827861528)) (node (node (lf 1351717) (lf 8043735284817523802176) (lf 1351717) (lf 1351717)) (node (lf 16040845519) (lf 828744804740546580) (lf 16040845519) (lf 16040845519)) (lf 8121147447) (lf 1144000075715018776))) (node (node (node (lf 106507) (lf 864776895462899740) (lf 106507) (lf 106507)) (node (lf 12819226791) (lf 8634103163766457532500) (lf 12819226791) (lf 12819226791)) (node (lf 14832853205) (lf 7305676353091263610912) (lf 14832853205) (lf 14832853205)) (lf 3162407)) (node (node (lf 10403111059) (lf 8855301941074556616748) (lf 10403111059) (lf 10403111059)) (node (lf 106115691372703) (lf 9372063010803357253738) (lf 106115691372703) (lf 106115691372703)) (node (lf 1603336999258325028) (lf 7305766433879904206896) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3408231)) (node (node (lf 2080595991) (lf 1080963973643862070) (lf 2080595991) (lf 2080595991)) (node (lf 4765294601) (lf 7231979435594699227144) (lf 4765294601) (lf 4765294601)) (lf 110621361578709332299202606) (lf 981884783385329718)) (node (node (lf 10846928735012479320070) (lf 8412697187890150195264) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1080987069898670224) (lf 972868788909555732) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 25233924214) (lf 105558217064472)))) (node (node (node (node (lf 1138821) (lf 1117009263874179096) (lf 1138821) (lf 1138821)) (node (lf 828759099600830600) (lf 9150666030031676768320) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1531270608053633044) (lf 7231844335302459260950) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3162371)) (node (node (lf 1187979) (lf 8486457122796149047324) (lf 1187979) (lf 1187979)) (node (lf 1343636) (lf 1053967664244621398) (lf 1343636) (lf 1343636)) (node (lf 1144037465621479582) (lf 972886381901168672) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3309887)) (node (node (lf 84023517438318590189256710) (lf 981879282807259180) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106115221553312) (lf 8781316786604770230280) (lf 106115221553312) (lf 106115221553312)) (node (lf 16577781959) (lf 1071965575314260038) (lf 16577781959) (lf 16577781959)) (lf 3408249)) (node (node (lf 53330676293657) (lf 9371927874227233570870) (lf 53330676293657) (lf 53330676293657)) (node (lf 1053955576127045770) (lf 999917873659625480) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 1974385) (lf 1053958868151468039))) (node (node (node (lf 4630585349) (lf 1053967664244621336) (lf 4630585349) (lf 4630585349)) (node (lf 3288703013) (lf 1144037459110920268) (lf 3288703013) (lf 3288703013)) (node (lf 12618104422856248672278) (lf 7231979443291280621590) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3244301)) (node (node (lf 1140957193) (lf 9150611967044938924060) (lf 1140957193) (lf 1140957193)) (node (lf 16711622839) (lf 8634103167064992415834) (lf 16711622839) (lf 16711622839)) (node (lf 123709890961617) (lf 8191291207615796346916) (lf 123709890961617) (lf 123709890961617)) (lf 3342673)) (node (node (lf 10404368998033136959498) (lf 9150593961442522431532) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 8338874188302428700867) (lf 7305631303900850290696) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1630361895557480490) (lf 8781541999571487998020) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 85770966892555)) (node (node (lf 1008911880453062800) (lf 9372062982216054931510) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 6375989319) (lf 855785093665898508) (lf 6375989319) (lf 6375989319)) (lf 811091) (lf 1117018060974129252))) (node (node (node (lf 188423) (lf 8486276978811053899804) (lf 188423) (lf 188423)) (node (lf 4228259887) (lf 1117009263874195540) (lf 4228259887) (lf 4228259887)) (node (lf 122610379350219) (lf 1071975468637208598) (lf 122610379350219) (lf 122610379350219)) (lf 3490073)) (node (node (lf 11879587985) (lf 8412535047308448284716) (lf 11879587985) (lf 11879587985)) (node (lf 1564735) (lf 8634112179761805312100) (lf 1564735) (lf 1564735)) (node (lf 15772459235) (lf 999917875672891430) (lf 15772459235) (lf 15772459235)) (lf 3318163)) (node (node (lf 121506572230805) (lf 8043645207327418089526) (lf 121506572230805) (lf 121506572230805)) (node (lf 5839052867) (lf 828759097586614280) (lf 5839052867) (lf 5839052867)) (node (lf 16175177957) (lf 999917878491463760) (lf 16175177957) (lf 16175177957)) (lf 128651921014808)) (node (node (lf 1351843) (lf 8634031095177303195712) (lf 1351843) (lf 1351843)) (node (lf 6510223437) (lf 972859992816402452) (lf 6510223437) (lf 6510223437)) (lf 7986798679) (lf 94563771711512))) (node (node (node (lf 1155211) (lf 8265006121918684200988) (lf 1155211) (lf 1155211)) (node (lf 62125695672337) (lf 8634112170965712289876) (lf 62125695672337) (lf 62125695672337)) (node (lf 14832803997) (lf 972874287273082912) (lf 14832803997) (lf 14832803997)) (lf 3309863)) (node (node (lf 46731190542357) (lf 94563771973676) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819292319) (lf 7674476113383164837896) (lf 12819292319) (lf 12819292319)) (node (lf 15906676933) (lf 972885283463266352) (lf 15906676933) (lf 15906676933)) (lf 3391851)) (node (node (lf 6375596055) (lf 8265096208204882935862) (lf 6375596055) (lf 6375596055)) (node (lf 180324605132808) (lf 7305793433487435923464) (lf 180324605132808) (lf 180324605132808)) (lf 132507192090831) (lf 1053942377423388726)) (node (node (lf 11745419427) (lf 9371927879724791709760) (lf 11745419427) (lf 11745419427)) (node (lf 6107603027) (lf 936849887495585812) (lf 6107603027) (lf 6107603027)) (lf 136905708208312) (lf 1035933474257109016)))) (node (node (node (node (lf 1204359) (lf 125351037157400) (lf 1204359) (lf 1204359)) (node (lf 10994736874783047434250) (lf 1008922871206674508) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 121510599237829) (lf 7305658333195195957270) (lf 121510599237829) (lf 121510599237829)) (lf 3326211)) (node (node (lf 1695889) (lf 1026906483659030556) (lf 1695889) (lf 1695889)) (node (lf 34638307581975) (lf 1053968763756265558) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843297) (lf 1071975469308297248) (lf 1843297) (lf 1843297)) (lf 3457347)) (node (node (lf 86871553228934) (lf 1053936877918928940) (lf 86871553228934) (lf 86871553228934)) (node (lf 5570617411) (lf 7231799291609604079624) (lf 5570617411) (lf 5570617411)) (node (lf 16712081639) (lf 122060287705182) (lf 16712081639) (lf 16712081639)) (lf 3506553)) (node (node (lf 87046201075363972919820304) (lf 8634103147273783115830) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 42336231399437) (lf 7305586270103599759372) (lf 42336231399437) (lf 42336231399437)) (lf 1657386792661942320) (lf 125353386082390))) (node (node (node (lf 4630814725) (lf 1080992560946429976) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577771) (lf 1053968763756265548) (lf 130304007577771) (lf 130304007577771)) (node (lf 136354476007636) (lf 7674728322658879438870) (lf 136354476007636) (lf 136354476007636)) (lf 3244303)) (node (node (lf 2214731785) (lf 9150620974244193681436) (lf 2214731785) (lf 2214731785)) (node (lf 16711688377) (lf 9150639022727563657306) (lf 16711688377) (lf 16711688377)) (node (lf 1013431976714764496) (lf 882806693175001126) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3473749)) (node (node (lf 14698143899) (lf 8855464070661142249516) (lf 14698143899) (lf 14698143899)) (node (lf 5704884293) (lf 7231862342004387381256) (lf 5704884293) (lf 5704884293)) (node (lf 130307900137643) (lf 8781587035567761784900) (lf 130307900137643) (lf 130307900137643)) (lf 123154362793995)) (node (node (lf 2886000675) (lf 1008911876090331200) (lf 2886000675) (lf 2886000675)) (node (lf 14027448519) (lf 7305766414088694906892) (lf 14027448519) (lf 14027448519)) (lf 2023651) (lf 774704900767711256))) (node (node (node (lf 1237127) (lf 9371720694350722990108) (lf 1237127) (lf 1237127)) (node (lf 4228243495) (lf 8855419056655101018196) (lf 4228243495) (lf 4228243495)) (node (lf 122610245066907) (lf 7674737332057157451802) (lf 122610245066907) (lf 122610245066907)) (lf 3178785)) (node (node (lf 1543675923) (lf 9371765739143089799212) (lf 1543675923) (lf 1543675923)) (node (lf 11732417495893667069982) (lf 9371999957110039068772) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15504007363) (lf 118759605223466) (lf 15504007363) (lf 15504007363)) (lf 3440993)) (node (node (lf 121506572181645) (lf 8855301946572114755638) (lf 121506572181645) (lf 121506572181645)) (node (lf 6912925767) (lf 972874285662470152) (lf 6912925767) (lf 6912925767)) (lf 1957999) (lf 85770967285788)) (node (node (lf 1351813) (lf 981890277923536960) (lf 1351813) (lf 1351813)) (node (lf 7583965201) (lf 7305631310497920057364) (lf 7583965201) (lf 7583965201)) (lf 16712130743) (lf 1053936877918584856))) (node (node (node (lf 1155085) (lf 8855301932278463594524) (lf 1155085) (lf 1155085)) (node (lf 16174686383) (lf 9371999948313946046548) (lf 16174686383) (lf 16174686383)) (node (lf 69825498701915) (lf 936849888300892192) (lf 69825498701915) (lf 69825498701915)) (lf 3244331)) (node (node (lf 10537312403) (lf 1053936877918847020) (lf 10537312403) (lf 10537312403)) (node (lf 9371810785588483047582) (lf 5903624711100845686792) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1892455) (lf 972891880533131312) (lf 1892455) (lf 1892455)) (lf 3285391)) (node (node (lf 12819112095) (lf 8855392018564662329398) (lf 12819112095) (lf 12819112095)) (node (lf 50033081294923) (lf 8191237149027105013768) (lf 50033081294923) (lf 50033081294923)) (lf 140203907735727) (lf 1116992772206690358)) (node (node (lf 11879637157) (lf 9371954901322555981888) (lf 11879637157) (lf 11879637157)) (node (lf 5839151123) (lf 7305793440084505690132) (lf 5839151123) (lf 5839151123)) (lf 69826438225983) (lf 116553870311448))))) (node (node (node (node (node (lf 155653) (lf 116554004594712) (lf 155653) (lf 155653)) (node (lf 11879620745) (lf 9371972915721065496640) (lf 11879620745) (lf 11879620745)) (node (lf 14698569923) (lf 972886381095862292) (lf 14698569923) (lf 14698569923)) (lf 140204310388927)) (node (node (lf 6346382602072256233604) (lf 1035913683047907356) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16174817457) (lf 1053962166686400598) (lf 16174817457) (lf 16174817457)) (node (lf 140202833862875) (lf 972881983854592032) (lf 140202833862875) (lf 140202833862875)) (lf 3260721)) (node (node (lf 954848892909928580) (lf 8265096202707324796972) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1441187619047604256) (lf 7010429355525432049672) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 13208400242012121219142) (lf 936856486981271620) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3457393)) (node (node (lf 12819095703) (lf 1035927976699150390) (lf 12819095703) (lf 12819095703)) (node (lf 58829174300739) (lf 8191246156226359771144) (lf 58829174300739) (lf 58829174300739)) (lf 140203773452495) (lf 1116998269764829248))) (node (node (node (lf 1335443) (lf 1117012562409111576) (lf 1335443) (lf 1335443)) (node (lf 15771984035) (lf 1144030862041055308) (lf 15771984035) (lf 15771984035)) (node (lf 990910679573217428) (lf 855785094336987158) (lf 990910679573217428) (lf 990910679573217428)) (lf 3178761)) (node (node (lf 1433735) (lf 8486484144393913319452) (lf 1433735) (lf 1433735)) (node (lf 855785096552431766) (lf 1144042956669141078) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 193520556703776) (lf 7305793448880598712356) (lf 193520556703776) (lf 193520556703776)) (lf 3408201)) (node (node (lf 13745439023113) (lf 8486484153190006341676) (lf 13745439023113) (lf 13745439023113)) (node (lf 14161584323) (lf 8781325793804024987656) (lf 14161584323) (lf 14161584323)) (node (lf 2040049) (lf 7674737351848366751806) (lf 2040049) (lf 2040049)) (lf 3359103)) (node (node (lf 123708011454621) (lf 9150620988537844842550) (lf 123708011454621) (lf 123708011454621)) (node (lf 5436465227) (lf 972865489837752332) (lf 5436465227) (lf 5436465227)) (lf 16175177937) (lf 1008926172358901850))) (node (node (node (lf 11074117765) (lf 7084324429206577840156) (lf 11074117765) (lf 11074117765)) (node (lf 130303739076749) (lf 1144050653250650188) (lf 130303739076749) (lf 130303739076749)) (node (lf 136354476007636) (lf 972886381230080022) (lf 136354476007636) (lf 136354476007636)) (lf 3293461)) (node (node (lf 5436219409) (lf 9372062967922403770396) (lf 5436219409) (lf 5436219409)) (node (lf 1556634) (lf 9371972933313251541088) (lf 1556634) (lf 1556634)) (node (lf 1859683) (lf 7674728331454972461094) (lf 1859683) (lf 1859683)) (lf 3424599)) (node (node (lf 18143888236557) (lf 9150638997438796218412) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377182403) (lf 7231871349203642138632) (lf 125908377182403) (lf 125908377182403)) (node (lf 1071986469458690218) (lf 8191264204709729747014) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 9060319256)) (node (node (lf 11476983971) (lf 1116998268757835840) (lf 11476983971) (lf 11476983971)) (node (lf 16040714443) (lf 972886380558991372) (lf 16040714443) (lf 16040714443)) (lf 8523817079) (lf 1053928081825431576))) (node (node (node (lf 1677860873) (lf 8412535038512355262492) (lf 1677860873) (lf 1677860873)) (node (lf 11745452199) (lf 9150593983432754987092) (lf 11745452199) (lf 11745452199)) (node (lf 990912328639266970) (lf 7231871362397781671968) (lf 990912328639266970) (lf 990912328639266970)) (lf 3227941)) (node (node (lf 10134659219) (lf 8412580083304722071596) (lf 10134659219) (lf 10134659219)) (node (lf 12953575599) (lf 9150666050922397696102) (lf 12953575599) (lf 12953575599)) (node (lf 1876069) (lf 891813893100847152) (lf 1876069) (lf 1876069)) (lf 3424613)) (node (node (lf 2214846487) (lf 1026920777310109750) (lf 2214846487) (lf 2214846487)) (node (lf 126457663250566) (lf 118759604944904) (lf 126457663250566) (lf 126457663250566)) (lf 69826438324327) (lf 864791193073483830)) (node (node (lf 30239724199971) (lf 1116998268757917760) (lf 30239724199971) (lf 30239724199971)) (node (lf 123159329751184) (lf 7231871355800711905300) (lf 123159329751184) (lf 123159329751184)) (lf 2039929) (lf 1026920777309929496)))) (node (node (node (node (lf 548883) (lf 1035944469373550616) (lf 548883) (lf 548883)) (node (lf 1515697) (lf 8855491103254022799424) (lf 1515697) (lf 1515697)) (node (lf 46734814781461) (lf 8781587009179482718228) (lf 46734814781461) (lf 46734814781461)) (lf 140204243271870)) (node (node (lf 647179) (lf 954848888681562140) (lf 647179) (lf 647179)) (node (lf 12416491669) (lf 1026943867054456918) (lf 12416491669) (lf 12416491669)) (node (lf 140202699612367) (lf 8191237162221244547104) (lf 140202699612367) (lf 140202699612367)) (lf 3277117)) (node (node (lf 47830836387863) (lf 8855392013067104190508) (lf 47830836387863) (lf 47830836387863)) (node (lf 106115624272048) (lf 7674512142180183867400) (lf 106115624272048) (lf 106115624272048)) (node (lf 15504007367) (lf 936857586492899398) (lf 15504007367) (lf 15504007367)) (lf 3473779)) (node (node (lf 35736342732825) (lf 8412697182392592056374) (lf 35736342732825) (lf 35736342732825)) (node (lf 129206509461699) (lf 972891877848776712) (lf 129206509461699) (lf 129206509461699)) (lf 9372026984762365821102) (lf 123154362794060))) (node (node (node (lf 872488965) (lf 1053965465221333016) (lf 872488965) (lf 872488965)) (node (lf 26941055131661) (lf 1035947767908483148) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232641372183) (lf 118759605059606) (lf 52232641372183) (lf 52232641372183)) (lf 3293449)) (node (node (lf 1695919) (lf 9371954881531346681884) (lf 1695919) (lf 1695919)) (node (lf 1107989974220062870) (lf 8634085152666482901082) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123710025179345) (lf 972886382169604132) (lf 123710025179345) (lf 123710025179345)) (lf 3391821)) (node (node (lf 1261021641035644936) (lf 9371927868729675431980) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 15235342531) (lf 972862191034384392) (lf 15235342531) (lf 15235342531)) (node (lf 1630363545429098570) (lf 7674737355146901635140) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3473791)) (node (node (lf 1008911880453079196) (lf 9371999931821271629878) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 5302214727) (lf 828759097855049740) (lf 5302214727) (lf 5302214727)) (lf 1085498367919390896) (lf 1053965467167572064))) (node (node (node (lf 13221798021) (lf 8043555121041219354652) (lf 13221798021) (lf 13221798021)) (node (lf 1062946280693858444) (lf 1035944469373567060) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1558297154224275482) (lf 972891878788300822) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3277079)) (node (node (lf 14026940557) (lf 819749695953223724) (lf 14026940557) (lf 14026940557)) (node (lf 532509) (lf 9371999954911015813216) (lf 532509) (lf 532509)) (node (lf 7181492323) (lf 7674737338654227218470) (lf 7181492323) (lf 7181492323)) (lf 3440987)) (node (node (lf 88521223397525) (lf 864791189114060854) (lf 88521223397525) (lf 88521223397525)) (node (lf 1026937276495052932) (lf 7231889363602151653384) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16175177963) (lf 999917877820375110) (lf 16175177963) (lf 16175177963)) (lf 123154362794008)) (node (node (lf 1315075282931302404) (lf 8265096213702441074752) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1712209) (lf 7231799298206673846292) (lf 1712209) (lf 1712209)) (lf 8523800679) (lf 864785690750451736))) (node (node (node (lf 221195) (lf 7822284264148849655836) (lf 221195) (lf 221195)) (node (lf 16040583343) (lf 8855464092651374805076) (lf 16040583343) (lf 16040583343)) (node (lf 14832853149) (lf 828759099197227040) (lf 14832853149) (lf 14832853149)) (lf 3211559)) (node (node (lf 14161207443) (lf 9150449846254446313516) (lf 14161207443) (lf 14161207443)) (node (lf 140200686117039) (lf 9372063014101892137072) (lf 140200686117039) (lf 140200686117039)) (node (lf 1603336999258325028) (lf 972881984928333872) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3424615)) (node (node (lf 4228112411) (lf 1116992771199696950) (lf 4228112411) (lf 4228112411)) (node (lf 5436399625) (lf 7305766411889671651336) (lf 5436399625) (lf 5436399625)) (lf 110621361574202983892762670) (lf 1008906381149601846)) (node (node (lf 10847144907794593103878) (lf 8634058116775067467840) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 131956429430928) (lf 7231916391796985692180) (lf 131956429430928) (lf 131956429430928)) (lf 3080313) (lf 954868679756480536)))) (node (node (node (node (lf 1204357) (lf 1144030862041055256) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 9372026958916594040896) (lf 1400875) (lf 1400875)) (node (lf 1531270608053633044) (lf 7305631311597431685142) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3195139)) (node (node (lf 1187975) (lf 8634031075386093895708) (lf 1187975) (lf 1187975)) (node (lf 12349374612) (lf 1080989262411497558) (lf 12349374612) (lf 12349374612)) (node (lf 9371954918371161129118) (lf 972888580924456992) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3350935)) (node (node (lf 84023517546408279848181766) (lf 1008900880974135340) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4765294659) (lf 5903633718300100444168) (lf 4765294659) (lf 4765294659)) (node (lf 9076870067985174806694) (lf 118760813297738) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424633)) (node (node (lf 53330676293649) (lf 8412724203990356328502) (lf 53330676293649) (lf 53330676293649)) (node (lf 1053962173398212746) (lf 1071975467697684488) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 62129856716849) (lf 1053958868151468043))) (node (node (node (lf 1409392645) (lf 1117018059967332376) (lf 1409392645) (lf 1409392645)) (node (lf 26941055082509) (lf 1035953265466703948) (lf 26941055082509) (lf 26941055082509)) (node (lf 12618104419007622332438) (lf 7305766419586253045782) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3293453)) (node (node (lf 2214731789) (lf 9371972895929856196636) (lf 2214731789) (lf 2214731789)) (node (lf 12953526455) (lf 8855464095949909688410) (lf 12953526455) (lf 12953526455)) (node (lf 123709890961569) (lf 999917875538673700) (lf 123709890961569) (lf 123709890961569)) (lf 3375445)) (node (node (lf 10671595675) (lf 9371954890327439704108) (lf 10671595675) (lf 10671595675)) (node (lf 1613893) (lf 7674566185375712411656) (lf 1613893) (lf 1613893)) (node (lf 131407546245323) (lf 972888583340376132) (lf 131407546245323) (lf 131407546245323)) (lf 100064618266635)) (node (node (lf 2617548835) (lf 954868679756578880) (lf 2617548835) (lf 2617548835)) (node (lf 7449731143) (lf 891813890684928012) (lf 7449731143) (lf 7449731143)) (lf 811059) (lf 1117019160485757030))) (node (node (node (lf 319495) (lf 8633850931400998748188) (lf 319495) (lf 319495)) (node (lf 7449485359) (lf 8265123246295321624660) (lf 7449485359) (lf 7449485359)) (node (lf 122610379350171) (lf 7305631313796454940698) (lf 122610379350171) (lf 122610379350171)) (lf 3522841)) (node (node (lf 14027071633) (lf 8633895976193365557292) (lf 14027071633) (lf 14027071633)) (node (lf 69823350956087) (lf 9150621013826612281444) (lf 69823350956087) (lf 69823350956087)) (node (lf 15369789635) (lf 7305703380186586021930) (lf 15369789635) (lf 15369789635)) (lf 3342687)) (node (node (lf 88521223348365) (lf 8265006136212335362102) (lf 88521223348365) (lf 88521223348365)) (node (lf 6912794691) (lf 7231916385199915925512) (lf 6912794691) (lf 6912794691)) (node (lf 16175177901) (lf 1071975472529522768) (lf 16175177901) (lf 16175177901)) (lf 131950455947288)) (node (node (lf 15369281699) (lf 8855392024062220468288) (lf 15369281699) (lf 15369281699)) (node (lf 7583965261) (lf 8191029990041315360788) (lf 7583965261) (lf 7583965261)) (lf 7986667575) (lf 981879282806915096))) (node (node (node (lf 1269899) (lf 8412580074508629049372) (lf 1269899) (lf 1269899)) (node (lf 11215908654132681342992) (lf 9150621005030519259220) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1008927827197329564) (lf 855785095008075808) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3326247)) (node (node (lf 10182728842672787832836) (lf 981879282807177260) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 17114325175) (lf 972854494452875272) (lf 17114325175) (lf 17114325175)) (node (lf 15906676901) (lf 8191237171017337569328) (lf 15906676901) (lf 15906676901)) (lf 3441003)) (node (node (lf 6375858207) (lf 8412670160794827784246) (lf 6375858207) (lf 6375858207)) (node (lf 180325276237832) (lf 7453367386077380771848) (lf 180325276237832) (lf 180325276237832)) (lf 132507192090799) (lf 1053942375476805643)) (node (node (lf 15503515811) (lf 8412724209487914467392) (lf 15503515811) (lf 15503515811)) (node (lf 5704933395) (lf 118759605043220) (lf 5704933395) (lf 5704933395)) (lf 1941725) (lf 1053947873035026456)))) (node (node (node (node (lf 1335431) (lf 128649974693912) (lf 1335431) (lf 1335431)) (node (lf 11745468587) (lf 1026937269984591948) (lf 11745468587) (lf 11745468587)) (node (lf 121510599237781) (lf 972868789043773462) (lf 121510599237781) (lf 121510599237781)) (lf 3350935)) (node (node (lf 1302667) (lf 1035913683047989276) (lf 1302667) (lf 1302667)) (node (lf 65424633159703) (lf 1080990361923141718) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332689952801) (lf 972874287541518372) (lf 53332689952801) (lf 53332689952801)) (lf 3162439)) (node (node (lf 100065692762246) (lf 1080958476085805100) (lf 100065692762246) (lf 100065692762246)) (node (lf 6644359235) (lf 7305586267904576503816) (lf 6644359235) (lf 6644359235)) (node (lf 1974503) (lf 130856380727406) (lf 1974503) (lf 1974503)) (lf 3539321)) (node (node (lf 87046201075363972919787536) (lf 8855464076158700388406) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 44535388872717) (lf 972859992279531532) (lf 44535388872717) (lf 44535388872717)) (lf 202317723467824) (lf 126452897726550))) (node (node (node (lf 9463472261) (lf 1117021358502264856) (lf 9463472261) (lf 9463472261)) (node (lf 130303739125925) (lf 1080992560946430028) (lf 130303739125925) (lf 130303739125925)) (node (lf 15034163412) (lf 972885281718435862) (lf 15034163412) (lf 15034163412)) (lf 3260687)) (node (node (lf 3288473609) (lf 8855491083462813499420) (lf 3288473609) (lf 3288473609)) (node (lf 2039993) (lf 9371999951612480929882) (lf 2039993) (lf 2039993)) (node (lf 1013431976714764448) (lf 891813892429758502) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3490133)) (node (node (lf 14698111123) (lf 9150611975841031946284) (lf 14698111123) (lf 14698111123)) (node (lf 6778626117) (lf 7305649318299359805448) (lf 6778626117) (lf 6778626117)) (node (lf 131407411962059) (lf 999917877686157380) (lf 131407411962059) (lf 131407411962059)) (lf 125353386082315)) (node (node (lf 3422871587) (lf 1026926274868248640) (lf 3422871587) (lf 3422871587)) (node (lf 14966989007) (lf 7305793435686459179020) (lf 14966989007) (lf 14966989007)) (lf 2023635) (lf 864776894657298456))) (node (node (node (lf 1368199) (lf 7084369465202851627036) (lf 1368199) (lf 1368199)) (node (lf 7449468967) (lf 9150566961834990714964) (lf 7449468967) (lf 7449468967)) (node (lf 122610245001371) (lf 972891879056736282) (lf 122610245001371) (lf 122610245001371)) (lf 3244321)) (node (node (lf 3422724115) (lf 864785691555921964) (lf 3422724115) (lf 3422724115)) (node (lf 11732696719620923834398) (lf 9150666049822886068324) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15504007331) (lf 7305793452179133595690) (lf 15504007331) (lf 15504007331)) (lf 3490145)) (node (node (lf 990879889489084564) (lf 9150449851752004452406) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 98531217821735768159698950) (lf 855785093397463048) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 62129856929895) (lf 1116978478555529244)) (node (node (lf 1876133) (lf 1026926274868330560) (lf 1876133) (lf 1876133)) (node (lf 101553901350691461298487312) (lf 7674566191972782178324) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 17114783975) (lf 1080958476085461016))) (node (node (node (lf 80999653353768227677749252) (lf 9150449837458353291292) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 132504104607919) (lf 9150666041026793046100) (lf 132504104607919) (lf 132504104607919)) (node (lf 69825498701911) (lf 118759605141536) (lf 69825498701911) (lf 69825498701911)) (lf 3309867)) (node (node (lf 14295408787) (lf 1116987273641558060) (lf 14295408787) (lf 14295408787)) (node (lf 1581121) (lf 6051198663690790535176) (lf 1581121) (lf 1581121)) (node (lf 61029808365607) (lf 1071975470382039088) (lf 61029808365607) (lf 61029808365607)) (lf 3309935)) (node (node (lf 14966595743) (lf 9150539923744552026166) (lf 14966595743) (lf 14966595743)) (node (lf 58829174317131) (lf 8781532959386884407304) (lf 58829174317131) (lf 58829174317131)) (lf 140203773485287) (lf 1144014369970962486)) (node (node (lf 12416508069) (lf 8486529200181396406336) (lf 12416508069) (lf 12416508069)) (node (lf 6107586627) (lf 7674728321559367811092) (lf 6107586627) (lf 6107586627)) (lf 1720444884563640414) (lf 123151745384472))))) (node (node (node (node (node (lf 286725) (lf 981901273039798296) (lf 286725) (lf 286725)) (node (lf 1450149) (lf 8634112159970596012096) (lf 1450149) (lf 1450149)) (node (lf 14698569875) (lf 8191246162823429537812) (lf 14698569875) (lf 14698569875)) (lf 140204310257855)) (node (node (lf 702640716170477700) (lf 1053928081825824796) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16174686353) (lf 1080983764853276758) (lf 16174686353) (lf 16174686353)) (node (lf 123710025195679) (lf 7305793446681575456800) (lf 123710025195679) (lf 123710025195679)) (lf 3309873)) (node (node (lf 30238247673875) (lf 8412670155297269645356) (lf 30238247673875) (lf 30238247673875)) (node (lf 106115691389089) (lf 7231790284410349322248) (lf 106115691389089) (lf 106115691389089)) (node (lf 13208400242012121219110) (lf 118760410644548) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3482023)) (node (node (lf 14966841503) (lf 1053942375477067830) (lf 14966841503) (lf 14966841503)) (node (lf 99739700883462732043010058) (lf 8781541966586139164680) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 9372026984762366017742) (lf 1116998268757737483))) (node (node (node (lf 1597587) (lf 1144034160575987736) (lf 1597587) (lf 1597587)) (node (lf 8633859947400709554314) (lf 128649974693964) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 990909030104334484) (lf 882806692101259286) (lf 990909030104334484) (lf 990909030104334484)) (lf 3211529)) (node (node (lf 1695879) (lf 8412724189696705167388) (lf 1695879) (lf 1695879)) (node (lf 1107989974287311014) (lf 1117024657037197398) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 123710025212121) (lf 7674728330355460833316) (lf 123710025212121) (lf 123710025212121)) (lf 3457353)) (node (node (lf 18143619768329) (lf 8634058105779951190060) (lf 18143619768329) (lf 18143619768329)) (node (lf 15235326147) (lf 7231817306008113594376) (lf 15235326147) (lf 15235326147)) (node (lf 136355549855972) (lf 972886383914434622) (lf 136355549855972) (lf 136355549855972)) (lf 3383707)) (node (node (lf 123708011454609) (lf 9371981917422762115126) (lf 123708011454609) (lf 123708011454609)) (node (lf 5436465223) (lf 7305658327697637818380) (lf 5436465223) (lf 5436465223)) (lf 16175177905) (lf 1026940570868416602))) (node (node (node (lf 13221601413) (lf 774704902915325980) (lf 13221601413) (lf 13221601413)) (node (lf 792728653582860428) (lf 981901273039814740) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1794139) (lf 8191246163922941165590) (lf 1794139) (lf 1794139)) (lf 3162391)) (node (node (lf 9731940489) (lf 7084369473998944649260) (lf 9731940489) (lf 9731940489)) (node (lf 12752076954) (lf 9150621011627589025888) (lf 12752076954) (lf 12752076954)) (node (lf 6913040483) (lf 972885282792177702) (lf 6913040483) (lf 6913040483)) (lf 3473751)) (node (node (lf 15944730714125) (lf 9371999926323713490988) (lf 15944730714125) (lf 15944730714125)) (node (lf 125358554259650) (lf 7305658325498614562824) (lf 125358554259650) (lf 125358554259650)) (node (lf 1071986469458493610) (lf 972891882009526342) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 116557292929048)) (node (node (lf 15235113123) (lf 1144019866924712000) (lf 15235113123) (lf 15235113123)) (node (lf 14966972615) (lf 972891878117212172) (lf 14966972615) (lf 14966972615)) (lf 8121147495) (lf 1080949679992307736))) (node (node (node (lf 9739988966106397196292) (lf 8633895967397272535068) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12819226795) (lf 9371954912317672259668) (lf 12819226795) (lf 12819226795)) (node (lf 999919527894007962) (lf 7305658338692754096160) (lf 999919527894007962) (lf 999919527894007962)) (lf 3260709)) (node (node (lf 10403094675) (lf 8486367059599694495788) (lf 10403094675) (lf 10403094675)) (node (lf 12953575583) (lf 9372063008604333998182) (lf 12953575583) (lf 12953575583)) (node (lf 195719848542276) (lf 936849889374634032) (lf 195719848542276) (lf 195719848542276)) (lf 3457381)) (node (node (lf 4228128799) (lf 1035927976699068470) (lf 4228128799) (lf 4228128799)) (node (lf 1035941177349128326) (lf 999900281473581064) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 61030076833839) (lf 100064618446902)) (node (node (lf 56628540137507) (lf 1144019866924793920) (lf 56628540137507) (lf 56628540137507)) (node (lf 131955422773392) (lf 7305658332095684329492) (lf 131955422773392) (lf 131955422773392)) (lf 25233924214) (lf 1053942375476805656)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1053958868151468056) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1450121) (lf 9150639008433912496192) (lf 1450121) (lf 1450121)) (node (lf 186922681647172) (lf 999917874464931860) (lf 186922681647172) (lf 186922681647172)) (lf 140204243140798)) (node (node (lf 385055) (lf 8265096193911231774748) (lf 385055) (lf 385055)) (node (lf 1507492) (lf 1117015860944044118) (lf 1507492) (lf 1507492)) (node (lf 1144037465621479630) (lf 8781532972581023940640) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3244351)) (node (node (lf 47832447000599) (lf 9150539918246993887276) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115624272032) (lf 972858892499451912) (lf 106115624272032) (lf 106115624272032)) (node (lf 16577847527) (lf 118760544862278) (lf 16577847527) (lf 16577847527)) (lf 3252619)) (node (node (lf 53328528777241) (lf 8634058111277509328950) (lf 53328528777241) (lf 53328528777241)) (node (lf 129207314768067) (lf 8191291192222633558024) (lf 129207314768067) (lf 129207314768067)) (lf 9372026984762097385646) (lf 131950455947340))) (node (node (node (lf 1409359877) (lf 1080987063388209176) (lf 1409359877) (lf 1409359877)) (node (lf 3020251173) (lf 1117012562409111628) (lf 3020251173) (lf 3020251173)) (node (lf 65426780905495) (lf 999900282413105174) (lf 65426780905495) (lf 65426780905495)) (lf 3178765)) (node (node (lf 7600842271574581133446) (lf 8634103132980131954716) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953526455) (lf 9150593986731289870426) (lf 12953526455) (lf 12953526455)) (node (lf 123710025179297) (lf 8191246171619522560036) (lf 123710025179297) (lf 123710025179297)) (lf 3457357)) (node (node (lf 1261025489527668744) (lf 8412724198492798189612) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 14161633475) (lf 828750301493461000) (lf 14161633475) (lf 14161633475)) (node (lf 1630363545429098538) (lf 972886384317087812) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3506559)) (node (node (lf 8265006124671624773776) (lf 9150666024534118629430) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 6375989323) (lf 7305703363693911605260) (lf 6375989323) (lf 6375989323)) (lf 974947) (lf 1080987064931844192))) (node (node (node (lf 1105927) (lf 8264916049926136627228) (lf 1105927) (lf 1105927)) (node (lf 3288719403) (lf 1053958868151484500) (lf 3288719403) (lf 3288719403)) (node (lf 1558297154224209946) (lf 8191291199919214952470) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3293463)) (node (node (lf 10805715081) (lf 8043600165833586163756) (lf 10805715081) (lf 10805715081)) (node (lf 368669) (lf 9150666047623862812768) (lf 368669) (lf 368669)) (node (lf 7181459523) (lf 972886382303821862) (lf 7181459523) (lf 7181459523)) (lf 3473755)) (node (node (lf 88521223397517) (lf 7822284278442500816950) (lf 88521223397517) (lf 88521223397517)) (node (lf 1026937276495052932) (lf 7305676339897124077576) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906726117) (lf 1071975471858434118) (lf 15906726117) (lf 15906726117)) (lf 125353386082328)) (node (node (lf 1315106069726666786) (lf 8412670166292385923136) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 6510223439) (lf 7305586274501646270484) (lf 6510223439) (lf 6510223439)) (lf 8523800663) (lf 94563100622872))) (node (node (node (lf 352267) (lf 864776896133988380) (lf 352267) (lf 352267)) (node (lf 1450033) (lf 9150611997831264501844) (lf 1450033) (lf 1450033)) (node (lf 15101305045) (lf 7231916398394055458848) (lf 15101305045) (lf 15101305045)) (lf 3227943)) (node (node (lf 14161240211) (lf 9371810775139363586092) (lf 14161240211) (lf 14161240211)) (node (lf 140200686117023) (lf 7231754255613330292744) (lf 140200686117023) (lf 140200686117023)) (node (lf 195719848296484) (lf 7305793455477668479024) (lf 195719848296484) (lf 195719848296484)) (lf 3457383)) (node (node (lf 6375596059) (lf 954863182332723254) (lf 6375596059) (lf 6375596059)) (node (lf 5436383241) (lf 7674701293364533772296) (lf 5436383241) (lf 5436383241)) (lf 132507192090855) (lf 1035927978913873974)) (node (node (lf 10847144912193109417990) (lf 8855419045659984740416) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1728595) (lf 7674638249566820237332) (lf 1728595) (lf 1728595)) (lf 16712130777) (lf 1008911876090232856)))) (node (node (node (node (lf 1335429) (lf 119852807929880) (lf 1335429) (lf 1335429)) (node (lf 10994466657705893576714) (lf 9372062987713613070400) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 186922681532436) (lf 972865490508840982) (lf 186922681532436) (lf 186922681532436)) (lf 3227907)) (node (node (lf 1302673) (lf 8855392004271011168284) (lf 1302673) (lf 1302673)) (node (lf 1499191) (lf 1117018059967332438) (lf 1499191) (lf 1499191)) (node (lf 1144037465621381278) (lf 972891879459389472) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3440961)) (node (node (lf 84023517546408279781031942) (lf 1026915279752052780) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 5570601027) (lf 828744803935240200) (lf 5570601027) (lf 5570601027)) (node (lf 16175128805) (lf 118761215950928) (lf 16175128805) (lf 16175128805)) (lf 3449251)) (node (node (lf 87045020344130017658339344) (lf 9150593966940080570422) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 44535388921925) (lf 7231790286609372577804) (lf 44535388921925) (lf 44535388921925)) (lf 202317723713616) (lf 119855827861590))) (node (node (node (lf 2483134469) (lf 1144039658134208536) (lf 2483134469) (lf 2483134469)) (node (lf 3020201997) (lf 1117018059967332428) (lf 3020201997) (lf 3020201997)) (node (lf 12618104422856248573974) (lf 972881983183503382) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3162383)) (node (node (lf 3288473613) (lf 8634112140179386712092) (lf 3288473613) (lf 3288473613)) (node (lf 16711622839) (lf 9150612001129799385178) (lf 16711622839) (lf 16711622839)) (node (lf 123709890896033) (lf 1071975469576732708) (lf 123709890896033) (lf 123709890896033)) (lf 3391829)) (node (node (lf 10537361555) (lf 8486529189186280128556) (lf 10537361555) (lf 10537361555)) (node (lf 5167947843) (lf 972865489569316872) (lf 5167947843) (lf 5167947843)) (node (lf 131407546245291) (lf 972891881875308612) (lf 131407546245291) (lf 131407546245291)) (lf 9060319243)) (node (node (lf 2885984291) (lf 105558888251456) (lf 2885984291) (lf 2885984291)) (node (lf 7449862223) (lf 936849886958714892) (lf 7449862223) (lf 7449862223)) (lf 679987) (lf 1144040758250029158))) (node (node (node (lf 581639) (lf 8855211860285916020764) (lf 581639) (lf 581639)) (node (lf 3154468903) (lf 8412697198885266473044) (lf 3154468903) (lf 3154468903)) (node (lf 121510733373595) (lf 891813891624452122) (lf 121510733373595) (lf 121510733373595)) (lf 3195163)) (node (node (lf 14027202705) (lf 8855256905078282829868) (lf 14027202705) (lf 14027202705)) (node (lf 69823216672815) (lf 9371981942711529554020) (lf 69823216672815) (lf 69823216672815)) (node (lf 15369789603) (lf 882806693443436586) (lf 15369789603) (lf 15369789603)) (lf 3375457)) (node (node (lf 121506840682645) (lf 8412580088802280210486) (lf 121506840682645) (lf 121506840682645)) (node (lf 5839118407) (lf 7305703361494888349704) (lf 5839118407) (lf 5839118407)) (node (lf 15906676909) (lf 1071978771601277022) (lf 15906676909) (lf 15906676909)) (lf 136348502523928)) (node (node (lf 1417381) (lf 9150539929242110165056) (lf 1417381) (lf 1417381)) (node (lf 62128917192781) (lf 828750302298767380) (lf 62128917192781) (lf 62128917192781)) (lf 17114800375) (lf 1008900880973791256))) (node (node (node (lf 1400971) (lf 8486367050803601473564) (lf 1400971) (lf 1400971)) (node (lf 11216124826914795126800) (lf 8855491114249139077204) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1826911) (lf 882806692772347936) (lf 1826911) (lf 1826911)) (lf 3162411)) (node (node (lf 83418980732527781374738436) (lf 1008900880974053420) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 17114325167) (lf 5534689829625983565832) (lf 17114325167) (lf 17114325167)) (node (lf 15369543845) (lf 7674737344151785357360) (lf 15369543845) (lf 15369543845)) (lf 3457387)) (node (node (lf 10805829787) (lf 8486457137089800208438) (lf 10805829787) (lf 10805829787)) (node (lf 180325276221448) (lf 7674728314962298044424) (lf 180325276221448) (lf 180325276221448)) (lf 140203907735783) (lf 1053942377691824182)) (node (node (lf 15503646887) (lf 8634085138372831739968) (lf 15503646887) (lf 15503646887)) (node (lf 6107619411) (lf 7674701299961603538964) (lf 6107619411) (lf 6107619411)) (lf 1933532) (lf 1116998268757737496)))) (node (node (node (node (lf 1597575) (lf 136347495612440) (lf 1597575) (lf 1597575)) (node (lf 11611234467) (lf 1035944469373550668) (lf 11611234467) (lf 11611234467)) (node (lf 119311307415701) (lf 828759098526138390) (lf 119311307415701) (lf 119311307415701)) (lf 3482023)) (node (node (lf 1433739) (lf 1053928081825906716) (lf 1433739) (lf 1433739)) (node (lf 11437512784544503578646) (lf 1144040757645852758) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 193520556818512) (lf 936849888569327652) (lf 193520556818512) (lf 193520556818512)) (lf 3211591)) (node (node (lf 100066162565254) (lf 1116987273641639980) (lf 100066162565254) (lf 100066162565254)) (node (lf 97322144410151951708749891) (lf 7674521149379438624776) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 2040039) (lf 7305793463174249873470) (lf 2040039) (lf 2040039)) (lf 3187075)) (node (node (lf 123705863954589) (lf 9150611981338590085174) (lf 123705863954589) (lf 123705863954589)) (node (lf 1495239061920104516) (lf 7305604284502109274124) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 16175194349) (lf 131950455947350))) (node (node (node (lf 10000343173) (lf 1117024657037197336) (lf 10000343173) (lf 10000343173)) (node (lf 130303739125901) (lf 1117021358502264908) (lf 130303739125901) (lf 130303739125901)) (node (lf 136354476007636) (lf 8191237156723686408214) (lf 136354476007636) (lf 136354476007636)) (lf 3293455)) (node (node (lf 5435957257) (lf 9150638988642703196188) (lf 5435957257) (lf 5435957257)) (node (lf 16711688377) (lf 9372026973210245202010) (lf 16711688377) (lf 16711688377)) (node (lf 1013431976714698912) (lf 936849888703545382) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3539285)) (node (node (lf 8043492070650799079562) (lf 9371972904725949218860) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5167947781) (lf 7674584199774221926408) (lf 5167947781) (lf 5167947781)) (node (lf 131407411962027) (lf 1071975471724216388) (lf 131407411962027) (lf 131407411962027)) (lf 85770966892568)) (node (node (lf 6644097059) (lf 1035933474257207360) (lf 6644097059) (lf 6644097059)) (node (lf 16040730831) (lf 7674728317161321299980) (lf 16040730831) (lf 16040730831)) (lf 1859795) (lf 954848888546885656))) (node (node (node (lf 1630343) (lf 819740899189112860) (lf 1630343) (lf 1630343)) (node (lf 7449600047) (lf 8412724220483030745172) (lf 7449600047) (lf 7449600047)) (node (lf 999920078253867210) (lf 999917874867585050) (lf 999920078253867210) (lf 999920078253867210)) (lf 3277089)) (node (node (lf 1812127763) (lf 7822284272944942678060) (lf 1812127763) (lf 1812127763)) (node (lf 96114251527134608588390430) (lf 9372063007504822370404) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15772442819) (lf 7674728333653995716650) (lf 15772442819) (lf 15772442819)) (lf 3514795)) (node (node (lf 990879889489084556) (lf 9371810780636921724982) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 113263053914246) (lf 882806691161735176) (lf 113263053914246) (lf 113263053914246)) (lf 69826572574827) (lf 1144000076319801372)) (node (node (lf 11611185285) (lf 1035933474257289280) (lf 11611185285) (lf 11611185285)) (node (lf 132506252353743) (lf 972865490374623252) (lf 132506252353743) (lf 132506252353743)) (lf 17114783927) (lf 1116987273641295896))) (node (node (node (lf 81000834017446539126980612) (lf 9371810766343270563868) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879686289) (lf 9372026969911710318676) (lf 11879686289) (lf 11879686289)) (node (lf 69825364451415) (lf 999900283084193824) (lf 69825364451415) (lf 69825364451415)) (lf 3178801)) (node (node (lf 10537312389) (lf 1144008871808434220) (lf 10537312389) (lf 10537312389)) (node (lf 4362592289) (lf 6124985639985762959368) (lf 4362592289) (lf 4362592289)) (node (lf 56631493189671) (lf 891817192172601406) (lf 56631493189671) (lf 56631493189671)) (lf 3342703)) (node (node (lf 10671579287) (lf 9371900852629469298742) (lf 10671579287) (lf 10671579287)) (node (lf 50032947060803) (lf 7453376393276635529224) (lf 50032947060803) (lf 50032947060803)) (lf 131407411994831) (lf 105562176667712)) (node (node (lf 1368229) (lf 8634103152771341254720) (lf 1368229) (lf 1368229)) (node (lf 14698586323) (lf 972885281584218132) (lf 14698586323) (lf 14698586323)) (lf 1720444884563640382) (lf 128649974611992))))) (node (node (node (node (node (lf 286731) (lf 1008922871206674456) (lf 286731) (lf 286731)) (node (lf 1515685) (lf 9150620994035402981440) (lf 1515685) (lf 1515685)) (node (lf 981901281160872082) (lf 972891878654083092) (lf 981901281160872082) (lf 981901281160872082)) (lf 140203773386943)) (node (node (lf 774698310208405636) (lf 1080949679992700956) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 132504104607889) (lf 1117012562409111638) (lf 132504104607889) (lf 132504104607889)) (node (lf 140202833862863) (lf 7674728328156437577760) (lf 140202833862863) (lf 140202833862863)) (lf 3359031)) (node (node (lf 47830433718291) (lf 8486457131592242069548) (lf 47830433718291) (lf 47830433718291)) (node (lf 106115691323553) (lf 7305577260705321746440) (lf 106115691323553) (lf 106115691323553)) (node (lf 13208400238163494748198) (lf 999906881764573252) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3359091)) (node (node (lf 1318945) (lf 1080963973643943990) (lf 1318945) (lf 1318945)) (node (lf 99740291179273090748661770) (lf 7674755336560062316552) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 9372026984762366017710) (lf 1144019867529101376))) (node (node (node (lf 1597603) (lf 1026943867054456856) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 131948912230476) (lf 1417261) (lf 1417261)) (node (lf 990910679573102740) (lf 891813891356016662) (lf 990910679573102740) (lf 990910679573102740)) (lf 3227913)) (node (node (lf 1433759) (lf 8486511165991677591580) (lf 1433759) (lf 1433759)) (node (lf 1107989974287310998) (lf 1144050653250650198) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 123710025212113) (lf 972885282657959972) (lf 123710025212113) (lf 123710025212113)) (lf 3195211)) (node (node (lf 18143619751945) (lf 8855419034664868462636) (lf 18143619751945) (lf 18143619751945)) (node (lf 13624729795) (lf 7305604282303086018568) (lf 13624729795) (lf 13624729795)) (node (lf 1925227) (lf 972891881472655422) (lf 1925227) (lf 1925227)) (lf 3408255)) (node (node (lf 864779649745649808) (lf 8855491097756464660534) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 6376005711) (lf 972868788372684812) (lf 6376005711) (lf 6376005711)) (lf 132507057660081) (lf 1026943869403299936))) (node (node (node (lf 11074183301) (lf 7822194192156302082076) (lf 11074183301) (lf 11074183301)) (node (lf 1062946280693907620) (lf 1008922871206690900) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 52232909840411) (lf 8781541974282720559126) (lf 52232909840411) (lf 52232909840411)) (lf 3211543)) (node (node (lf 10805715085) (lf 819749695282135084) (lf 10805715085) (lf 10805715085)) (node (lf 1392794) (lf 8855491120846208843872) (lf 1392794) (lf 1392794)) (node (lf 7181475939) (lf 8191237165519779430438) (lf 7181475939) (lf 7181475939)) (lf 3359067)) (node (node (lf 18143888187405) (lf 9150666019036560490540) (lf 18143888187405) (lf 18143888187405)) (node (lf 116561454579844) (lf 7674593206973476683784) (lf 116561454579844) (lf 116561454579844)) (node (lf 1062978719843958954) (lf 8191291226307494019142) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 9060401176)) (node (node (lf 1017906985415508131) (lf 954868679890862144) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 16040714439) (lf 999917873928060940) (lf 16040714439) (lf 16040714439)) (lf 8121147479) (lf 1116978477548142616))) (node (node (node (lf 79174032212100) (lf 9150404801462079504412) (lf 79174032212100) (lf 79174032212100)) (node (lf 16040452267) (lf 8486529211176512684116) (lf 16040452267) (lf 16040452267)) (node (lf 15101305051) (lf 972868789714862112) (lf 15101305051) (lf 15101305051)) (lf 3309861)) (node (node (lf 14161191059) (lf 8633941012189639344172) (lf 14161191059) (lf 14161191059)) (node (lf 17114341567) (lf 9150666053121420951658) (lf 17114341567) (lf 17114341567)) (node (lf 195719848542244) (lf 118759605272624) (lf 195719848542244) (lf 195719848542244)) (lf 3506533)) (node (node (lf 6375612447) (lf 1053942375476985910) (lf 6375612447) (lf 6375612447)) (node (lf 5436399685) (lf 1071957875511640072) (lf 5436399685) (lf 5436399685)) (lf 110620845065368920025317422) (lf 100064618528822)) (node (node (lf 56628540203047) (lf 8265123235300205346880) (lf 56628540203047) (lf 56628540203047)) (node (lf 1080987069898670224) (lf 7674593213570546450452) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 25233924214) (lf 1116992771199516696)))) (node (node (node (node (lf 1106053) (lf 1080980466318344216) (lf 1106053) (lf 1106053)) (node (lf 1515657) (lf 9371999937318829768768) (lf 1515657) (lf 1515657)) (node (lf 186922681647124) (lf 828750302432985110) (lf 186922681647124) (lf 186922681647124)) (lf 140203706269886)) (node (node (lf 81605370723245044590002182) (lf 8412670146501176623132) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1507476) (lf 1035953265466703958) (lf 1507476) (lf 1507476)) (node (lf 1008928926708908190) (lf 7674737335355692335136) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3277119)) (node (node (lf 84022336846697872777953286) (lf 9371900847131911159852) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115624206496) (lf 8191020976244990836744) (lf 106115624206496) (lf 106115624206496)) (node (lf 16040911047) (lf 999907981276201030) (lf 16040911047) (lf 16040911047)) (lf 3375481)) (node (node (lf 53330676293661) (lf 9150566945342316298294) (lf 53330676293661) (lf 53330676293661)) (node (lf 981897982089117834) (lf 8781587002582412951560) (lf 981897982089117834) (lf 981897982089117834)) (lf 9372022478413690945710) (lf 116557292945492))) (node (node (node (lf 2483101701) (lf 1144037459110920216) (lf 2483101701) (lf 2483101701)) (node (lf 24741897609229) (lf 1117015860944044108) (lf 24741897609229) (lf 24741897609229)) (node (lf 12618104422856248672326) (lf 1071957876451164182) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3195149)) (node (node (lf 1187857) (lf 8855464061865049227292) (lf 1187857) (lf 1187857)) (node (lf 1515703) (lf 9371954915616207143002) (lf 1515703) (lf 1515703)) (node (lf 123710025113761) (lf 972891879727824932) (lf 123710025113761) (lf 123710025113761)) (lf 3490125)) (node (node (lf 1269787) (lf 8634085127377715462188) (lf 1269787) (lf 1269787)) (node (lf 15235375299) (lf 7231844327605877866504) (lf 15235375299) (lf 15235375299)) (node (lf 1630363545428901930) (lf 8191246189211708604484) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 9059893259)) (node (node (lf 1008911880453079184) (lf 9372026953419035902006) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 7449731147) (lf 7674638245168773726220) (lf 7449731147) (lf 7449731147)) (lf 974931) (lf 1117015861950873696))) (node (node (node (lf 73735) (lf 8412490002516081475612) (lf 73735) (lf 73735)) (node (lf 3288719399) (lf 1080980466318360660) (lf 3288719399) (lf 3288719399)) (node (lf 1558295504352788506) (lf 999917874599149590) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3424537)) (node (node (lf 14026940553) (lf 8264961094718503436332) (lf 14026940553) (lf 14026940553)) (node (lf 173727132516380) (lf 9372063005305799114848) (lf 173727132516380) (lf 173727132516380)) (node (lf 15504023779) (lf 972891879862042662) (lf 15504023779) (lf 15504023779)) (lf 3490139)) (node (node (lf 86322065875085) (lf 864791189785149494) (lf 86322065875085) (lf 86322065875085)) (node (lf 125358554259588) (lf 7674611221371986198536) (lf 125358554259588) (lf 125358554259588)) (node (lf 15906726061) (lf 8191291228506517274698) (lf 15906726061) (lf 15906726061)) (lf 126452897726488)) (node (node (lf 10773348923200854310916) (lf 8486457142587358347328) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7583965263) (lf 7674521155976508391444) (lf 7583965263) (lf 7583965263)) (lf 8523800631) (lf 954857684640038936))) (node (node (node (lf 614411) (lf 8043645193033766928412) (lf 614411) (lf 614411)) (node (lf 62126769446957) (lf 9371972926716181774420) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101304989) (lf 7305703374689027883040) (lf 15101304989) (lf 15101304989)) (lf 3260711)) (node (node (lf 1220629) (lf 954857684640301100) (lf 1220629) (lf 1220629)) (node (lf 12819292335) (lf 7305541231908302716936) (lf 12819292335) (lf 12819292335)) (node (lf 15369789637) (lf 7674728336952530599984) (lf 15369789637) (lf 15369789637)) (lf 3359083)) (node (node (lf 4228112407) (lf 8043735279319965663286) (lf 4228112407) (lf 4228112407)) (node (lf 180325276237892) (lf 972881982243979272) (lf 180325276237892) (lf 180325276237892)) (lf 140203907735787) (lf 1053942375476805639)) (node (node (lf 88859811120685952352403462) (lf 9150566950839874437184) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5839167571) (lf 891813891221798932) (lf 5839167571) (lf 5839167571)) (lf 16711884985) (lf 1026926274868150296)))) (node (node (node (node (lf 1597573) (lf 123151745466392) (lf 1597573) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 116554004594764) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311307530389) (lf 972867689532129302) (lf 119311307530389) (lf 119311307530389)) (lf 3318163)) (node (node (lf 1433745) (lf 9150539909450900865052) (lf 1433745) (lf 1433745)) (node (lf 30239992635415) (lf 1144039658134208598) (lf 30239992635415) (lf 30239992635415)) (node (lf 1144036915530023070) (lf 999917875270238240) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3547567)) (node (node (lf 819742003734659206) (lf 1035922479141011500) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 5033746499) (lf 7010438362724686807048) (lf 5033746499) (lf 5033746499)) (node (lf 1892581) (lf 1071971072872398928) (lf 1892581) (lf 1892581)) (lf 3473785)) (node (node (lf 87046200935750735069642768) (lf 8486529194683838267446) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 44535388921869) (lf 7674512144379207122956) (lf 44535388921869) (lf 44535388921869)) (lf 202317723713584) (lf 123154362794070))) (node (node (node (lf 4630618117) (lf 1053968763756265496) (lf 4630618117) (lf 4630618117)) (node (lf 97318390292621) (lf 1144039658134208588) (lf 97318390292621) (lf 97318390292621)) (node (lf 136904298930389) (lf 7305793441184017317910) (lf 136904298930389) (lf 136904298930389)) (lf 3211535)) (node (node (lf 5435957261) (lf 8855473069064303984668) (lf 5435957261) (lf 5435957261)) (node (lf 1581241) (lf 9371972930014716657754) (lf 1581241) (lf 1581241)) (node (lf 123709622460577) (lf 972874287675736102) (lf 123709622460577) (lf 123709622460577)) (lf 3424597)) (node (node (lf 14698127515) (lf 8634103141776224976940) (lf 14698127515) (lf 14698127515)) (node (lf 5704818755) (lf 8191075019440519381000) (lf 5704818755) (lf 5704818755)) (node (lf 130307900334251) (lf 8191291225207982391364) (lf 130307900334251) (lf 130307900334251)) (lf 9060401163)) (node (node (lf 3422855203) (lf 981890277923455040) (lf 3422855203) (lf 3422855203)) (node (lf 14027448523) (lf 118759604977676) (lf 14027448523) (lf 14027448523)) (lf 1666396739890462770) (lf 1144046255808168048))) (node (node (node (lf 1122439) (lf 9150359765465805717532) (lf 1122439) (lf 1122439)) (node (lf 7449468971) (lf 8634058127770183745620) (lf 7449468971) (lf 7449468971)) (node (lf 122610245066955) (lf 118759605092378) (lf 122610245066955) (lf 122610245066955)) (lf 3277083)) (node (node (lf 7674638256168252833928) (lf 9150404810258172526636) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 69823216672799) (lf 9150639028225121796196) (lf 69823216672799) (lf 69823216672799)) (node (lf 15772475619) (lf 891813892698193962) (lf 15772475619) (lf 15772475619)) (lf 3408225)) (node (node (lf 121506840682637) (lf 8633941017687197483062) (lf 121506840682637) (lf 121506840682637)) (node (lf 6912860231) (lf 7674638242969750470664) (lf 6912860231) (lf 6912860231)) (lf 1080994218402152620) (lf 139647037456408)) (node (node (lf 15369347237) (lf 9371900858127027437632) (lf 15369347237) (lf 15369347237)) (node (lf 7584096337) (lf 7231844334202947633172) (lf 7584096337) (lf 7584096337)) (lf 16712130791) (lf 1026915279751708696))) (node (node (node (lf 1663115) (lf 8633941003393546321948) (lf 1663115) (lf 1663115)) (node (lf 11879702701) (lf 9150639019429028773972) (lf 11879702701) (lf 11879702701)) (node (lf 53332690034775) (lf 891813892027105312) (lf 53332690034775) (lf 53332690034775)) (lf 3195179)) (node (node (lf 10182981044251920580612) (lf 1026915279751970860) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 17114325151) (lf 5682263782215928414216) (lf 17114325151) (lf 17114325151)) (node (lf 1062975421309026468) (lf 972886382974910512) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3162479)) (node (node (lf 10805829783) (lf 8634031089679745056822) (lf 10805829783) (lf 10805829783)) (node (lf 1663051) (lf 972885280778911752) (lf 1663051) (lf 1663051)) (lf 140203907735759) (lf 1080963975187660854)) (node (node (lf 8486322024707295297670) (lf 9150593972437638709312) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5839151171) (lf 972881983049285652) (lf 5839151171) (lf 5839151171)) (lf 2089087) (lf 1144019866924613656)))) (node (node (node (node (lf 1335435) (lf 139646433148952) (lf 1335435) (lf 1335435)) (node (lf 15772000427) (lf 1053958868151468108) (lf 15772000427) (lf 15772000427)) (node (lf 121510330671253) (lf 7305703369191469744150) (lf 121510330671253) (lf 121510330671253)) (lf 3514795)) (node (node (lf 1695883) (lf 1080949679992782876) (lf 1695883) (lf 1695883)) (node (lf 105015777091735) (lf 1080992560946430038) (lf 105015777091735) (lf 105015777091735)) (node (lf 193520556818464) (lf 118759605174308) (lf 193520556818464) (lf 193520556818464)) (lf 3227975)) (node (node (lf 819742003734659206) (lf 8265123224305089069100) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 13356277955) (lf 972859992011096072) (lf 13356277955) (lf 13356277955)) (node (lf 1974501) (lf 7674728344649111994430) (lf 1974501) (lf 1974501)) (lf 3219847)) (node (node (lf 123708011454623) (lf 9371972910223507357750) (lf 123708011454623) (lf 123708011454623)) (node (lf 1495239061920055308) (lf 828750301761896460) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 132507192107185) (lf 136348502523990))) (node (node (node (lf 11074084997) (lf 1144050653250650136) (lf 11074084997) (lf 11074084997)) (node (lf 97318390243469) (lf 1144042956669141068) (lf 97318390243469) (lf 97318390243469)) (node (lf 16644776148) (lf 8781532967083465801750) (lf 16644776148) (lf 16644776148)) (lf 3326223)) (node (node (lf 3288604689) (lf 9371999917527620468764) (lf 3288604689) (lf 3288604689)) (node (lf 12819194011) (lf 9372063002007264231514) (lf 12819194011) (lf 12819194011)) (node (lf 1013431976446263456) (lf 118759605190694) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3359063)) (node (node (lf 1286173) (lf 9150620983040286703660) (lf 1286173) (lf 1286173)) (node (lf 6778691653) (lf 972867688592605192) (lf 6778691653) (lf 6778691653)) (node (lf 131407411765419) (lf 7674755370644922777670) (lf 131407411765419) (lf 131407411765419)) (lf 94567060045848)) (node (node (lf 11476967587) (lf 1053947873035124800) (lf 11476967587) (lf 11476967587)) (node (lf 13893198023) (lf 972885281047347212) (lf 13893198023) (lf 13893198023)) (lf 16510632146) (lf 1026906483658555416))) (node (node (node (lf 1122313) (lf 7822239228152575868956) (lf 1122313) (lf 1122313)) (node (lf 11879702699) (lf 8486511196778003169364) (lf 11879702699) (lf 11879702699)) (node (lf 999920078253867162) (lf 7305649331493499338784) (lf 999920078253867162) (lf 999920078253867162)) (lf 3178789)) (node (node (lf 3422740499) (lf 864785692227010604) (lf 3422740499) (lf 3422740499)) (node (lf 11732696719070564040734) (lf 8855491124144743727206) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15772442787) (lf 7674737340853250474026) (lf 15772442787) (lf 15772442787)) (lf 3375461)) (node (node (lf 990878240020267148) (lf 954863182198439990) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1035941177349128326) (lf 891813890416492552) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 69826572574823) (lf 94567060389932)) (node (node (lf 15369347237) (lf 1053947873035206720) (lf 15369347237) (lf 15369347237)) (node (lf 132506252353681) (lf 8191075026037589147668) (lf 132506252353681) (lf 132506252353681)) (lf 16577781943) (lf 864791188308672536))) (node (node (node (lf 95118293082253) (lf 954848888547278876) (lf 95118293082253) (lf 95118293082253)) (node (lf 16174686381) (lf 9372062998708729348180) (lf 16174686381) (lf 16174686381)) (node (lf 105785658228184424395685918) (lf 1071957877122252832) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3211569)) (node (node (lf 14295474325) (lf 954857684774584364) (lf 14295474325) (lf 14295474325)) (node (lf 35738356162593) (lf 6493920521460625080328) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029808136231) (lf 118760007991358) (lf 61029808136231) (lf 61029808136231)) (lf 3375473)) (node (node (lf 12819095707) (lf 981884780365398070) (lf 12819095707) (lf 12819095707)) (node (lf 58829040083011) (lf 7674737322161552801800) (lf 58829040083011) (lf 58829040083011)) (lf 131407411994799) (lf 1008911878707740736)) (node (node (lf 1515687) (lf 8855464081656258527296) (lf 1515687) (lf 1515687)) (node (lf 14295916739) (lf 8191237155624174780436) (lf 14295916739) (lf 14295916739)) (lf 1720444884563509310) (lf 131948912148504))))))
set_option maxRecDepth 524288 in
private def p22706 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c1e0298dca8d0b014c3424705807a360a37ec1631bbd0d7e193835e82d709640b546fb875a379a37cc4711b211bde0b18e128deb058c6f8467182c619c2377c2551bd10196027806483d3014c0f4407d80d201f210bc06d042d04c6035813080f701a403d438780de0e1a1adc05506b507be02981ee83db014c0f6411580a20452088c0510221044e0288112821f0144087438580de0e1210cc06d04311bae47488788dc71c5437546c38e2a1b0a327c7150c9d1b7638a86e28d571c8435546158e1a1852331c70d0cc518d638e86348c231c7430846978e3a1bda329c6970ca51b6e36e86da8d9f1b7436746bb8dba1aea357c6dd0d5d0c76382831c8ddb1c1437a46e58e0a1bb2356c7050d591a9638286a48da71c1437246198e4a1862368c7250ddd1a4e34986fc8d331a4c369468b8da21bea333c6d10ccd0b3e37c82ce8cbb1be432e46138e3e184a330c71f0cc116de38585b68c331c1c2db431d8d320c72167c68b059d003630c800c8c2b185400646138c260032308c6110019065605c804f032937260298dc89bbb03740288ddc9b4b01d46d2426380ea098a6bbc05d1aed35fe0698d7e871f01dc1c7408980e20222043c071010d0e4603b839083ef016c0fb422580ea089208fc059023d020e03880828233016408c40ed80e603b209ec07302790d8602e836086c701741b14d89864e36226afc05b1abd06560ca80649c1b13740144df581c6046e02c811a9bcb02ec6fa411d80b2047233dc0c7010b01c4042467784a202fc17f82728c67085c33b867b0e3e1b4433f863304e601ec17d8e0c80cf00ec02b806685bf379416f4e21896617d270fc17b095a06a21b2c05d06c9387611981ca9c37034c1f44e198bde110270bcd8d092938562b7860e8d23034c1f2468d8da21a42336c66d0e1a1a32354c6930d51384e06c8121021d18ee133858e83d7014c0f5408f8c76023a708c0d507770eec0564deb9bd601f213cc2790159383e32a869c9c1b04fc0d346858d0a023a6e4c2551b911a9e38f86a6872701dc1c94e0b81a206a26f0c08f1bc204420b5c16b00d6382a002c2990009382e06e82991bed382631386788c7f18fc0474e078bf20b7a6f8c04f024a044231ac635011d372e6e581ea9bcb37c404747098e421c242db4dd7809e00bc0324671824a02e41278005809e3794368867103d200240028dd69bcb013c315864d1bc91a1634281ec9be318ec347c6f90d1d3766006808f1bb2184a08bc0e3022d1a8634986a09bd737ac04746378c6e023a0cacdf903291ac61fa8477089508560368214847f01c4064823f1be11a5638986948c37186c3584e0587e236fa30fc61f0d75380e1f5849e9c031c9c364c7210d911c4e38a87128c7b18f404746b58e421ad20fcc1f9054937fe2e6847b0bfd1c0e06387028c83190438f86249b87370c4944dfd877a02b208bc05903060a7c08b46758e3a19d26fdc70d0cd937e632d86278e1a189a6fac0531be937de028808f1bc204526fac02d00c937ce6b486de9be3010c0414de980da014c0dc8de9042e19ac38f86768d0b1a143364def83460c426f6c0531bd137ae31a871d0c59186e047861b0c7d18e631c808e8d3f1c3434f4de9837207aa6f3c31708560d6a6c2c03d1b0937960328003021d378e03d82730c5f18bc38f867e8c97192c04746498e1a19226f0c6490d0b1c3431c464b8c76192c08746178c2e1a12381c07102a61c0a322c71d0c89377e028802f017204946e9c0651b8f023c6e386228caf1be432b46699ba619a26eec169021d376e38e86688cab1c7c32a469b8e3a1a6a6ecc71f0c6d375e08780651bab19146e9c71d0c45374638f86409b9f185c3384dcd8e4e1bc639086f09b9719c404786170c7937260dc81e88cfb09cc047867d1b8f1c7431a47038082020a30ec61d0e0537161b5850280cf03140334dc388fa24726e0c1db1b1d35b62e18d6c8d1315d430546218c421a226dfc40f1b7b1aec2f4861f8c3e1c626ddc18d093d36e62e285e49b6f170c2ff4db58ba20d642174db38b8617a26d8c5cf0bfd1a1e39286869b5f127435a87210dad36b61ac8d4c9b57043414e46b78e2a1ada6d4c5d50c15194630f86509b4f1acc363c7250d8d1afe39286be850f0a1c13d80ac9b4b071413382249b47174c6d0c10d0861098e13182248e4717ec2ca87230e4a1bfa6cfc5e51b3b12741f5c7130e2a1b621f0c3e101320faa6cdc3ef081936660098025068d365e5df823319e1365616182c700ea06fc13282249b270b9c1614d9188da06ac0d481790615363e15b828c9b1b026405481a886bb01741ae464b8df2192a1afc05d077e0d7c28585110b7d362e04f80a5005107060e085be9b1301741df835c9b0f039c2034d85819a360e02b80668363038c08141ab836202540d54d818baa17c26bfc4af07760fa26bec0d1051135ee25a85f49af3129c2fa449180ee0c846bc448d892202a42464d79876e0e3a6bbc3b906b9074e0f081d3005135d61c0852e9ae7179c2738d718e221b8639086e09adf0e042274d6d8bce17f46b5c70f1ad31c943914d678b8e17a2076c0ed027935962e485e89217274c164890a91d30b2c16688e890f321e416488549ac70ffc20080289ac309bc2cd4d5f8386098c0fb4d5d88ee0fd42244d5b87a2355a6acc3d307ae28ba6abc35906dd) (ReplayFast.packedGroup 6 0x1bf27a2cc17167e04946304f4380b6016402b8b49183604946334f41857a3cf279fc05717213cf678e8bd51a313cee052809307d235425eac0a5014217c42ea849497932f245ea8b0100b2015c0908b1497ab01645e4805716592f265ea8125024e2f225eacbd50246303a79cc12318513cde0928c7c9e6b024c1f14f33812602941f14bdf824604945ef4f31857a06ba78ec5ef1e391d8e3b581910ec53cbe0928127179d190607a864100c93cb62fa8471068d3cae23585f49e53016c02c82f305553c7678e80a50126017402c80570a3a148c1f48c291a162d84791812317e2107478c4f2785321d02792c05d00b2015c6138b5f024a31da791c74f06b21d1a790c1df05193c760528093003a003c29183e91e3a3c7e290834a9e3b015c5b0805d1e37342c78cc3691a053bde05280931ded3c5e12787069c0f16f40e3417d82fa046254dc1b304b607aa33cc4d70a91095e190838e842f00d412b81b5045e185433c821684bb111c098417382e60974703405180a205c431e46ef865e16fa339c04906910b6e2fb860716da0bfc16d427189fe01bc29481b90e0e07ac377867304e21a4c2b3453b878614ec19783908b5f171c2e485c1130e16bc542848305e618322d7c5c70b92261c17985ae944f068478645af8b8e16bc2e085c51536182c2ac857b153e0b041618213025e289c6b78d750dda1b3278ac7110dc21392789c5db0c113c4619f8f0f898e1392786c46f09793c0e19d84e49d2711e474985b10b5e14ac6e685fa9d2711e47498f029e170cfc738440b8b62102c2754f098be605740ad8041010d3c1e26284e5073a1abe35786e69e0b03ec1484f0388f21122688c55b099614aa022c045011134266848b6706d234425a0cb4119720da465d4f0180e201d42aa81df04913bfe0ea82448d13176c3444efd81de103a77dc3d30b293be603b807308d6118277bc5a107d13bd66b485fc9de31aec2064eef8d7e368a2a3c5470a92152c2c6468b88ce3bc22b4c07100e63bba1bec5690d1618f21bcc37906fa3762779c4c709cd3bc603b807309061182777c46f03460572776c5c91c093bae1c084489dd30fc42074dab8ba636aa773c5f302b9142628485be8e3718742ca46218da6139214ec5c9053a17a4310871a9dcb11e422545ad8b5a16c421741c5838a16fa771c5bf038a0b1a126c06d049a18f2770c0d507cd184602981b30c213b7e06e8de09dbb06cc0e54edb8a4e089276cc5cb0bf903460688ed782f202b276acd0506da3452769c3c706c53b462a585409d9f0c241828ce89d9b0b2449a4ecb940e3b26164893e9d8f28444a3c2c9128d3b162638d729d87250c760c2c914193afe1f8844a9d7b13b46b885e69d77252475cc2c914293ade75389ee9d6b27c4164892a9d672434758c2c913a93abe26384ea9c1338240568ead80e60b1a755c9d11d530b244844ea7859224a2752c61d0e2d3a8e35b86f28d5313142658998801b1aa40064ea186da30ea317c0350c5d382603a8265015937860288de0842b382410a4e9f84563a760dc82149d37012c014462f872e08cc03e862f04e93a660be80e9023d39d61df8e749d2f14b474ac2d104260b02749c6cf0e5a1b34376855d0a5616b42fd4241848203240434e9182aa17d2747c2e1058116de2db83109d1b0f9425f45b78b6e1302745c4c509cd3a261f7840e9d0b0fbc7424e878db61cb2742cdff081e1adc3944e8383aa0a32740c46d084139fe2e18e049cfb15742fe4e7b84ca0be273cc3fd084139de2a585f49ceb0c9c1b2434f8aaa17d21a2c345002e0d3a739c46907fa108a738c6b50dc213942d8840c9cdf077c1484e6d8dda14c2735c21f058d14be2ae852e9cd313442a04e6783460c32732c46b1cbd398e35a847b1cc31b5c24e4e5f826e117a226c4790899397671e86d89cb7170c6de4e5985060c4272bc7110bd1395636b86d90d6a1c4c20785af0bd1134e26a84d30051394e1fe845c9ca315e405641a1834206740564e4f81fe0a42726c1db0519392e10f85429c9306fc1124e478a6239162f28e438e261bca720c605058538fe35886cb1c7b1c4c2f44e3b898e14c2227c3f1089d001e31c800703d538e603783af0c69388e0228084975f034c71140ed878a03b40564459817a02c405d8bae81db0f140ba80ed08b2068424743bb82f6034c1dd4e3799ee38d61b48cf0807700ec0424e3380e6121c24180ad003204f2076c45901d938c60b78299021d37e62a68df89c5f02ac1f24e0d830604626a7c4b10be9137e26f8e0c9a87350c1d383b11a7d350e6a783a51a8538b62cf82889c570104042432b88e217d2194c32b065216fa0abc157010938a639083469c4f15dc30446698366375c33481e89c4b160430445a78b4e17d2711c4af0359384617280ac8b6f09840c28e10863b0c742db4e13878a0d8a6fcc4d10a8d37c607181189bd737e40cb4de99bce031c1f24de78b4617d210cc24d043237926f1c0270691086610c86229bbf09ac2c6421983720862319c0bb049a01b4115802b0c6537760c1811c843319d410c403f807e360a6eac60704d60be26e5c4f506953646313806491d3032c043487981a606a2392cdd500c91c8619283230b7d1c7e0328dd51bb91c76127870d816a00d4119870c8e2b034c1f1467b8082054c33d470d80d2378a385c0691bd5)) (q (ReplayFast.packedGroup 6 0x1eb41e98d44837b022c02e801d001e06f418d8c010eee18f43c5834907a6147c3d6463d837a017402b8b07063630046018c0500b22f342568bd9024a1ddc00e800f06921d0c1e9851f0ea50c6e02e81bd180a02940498f3304af129c27441bd837a022c12b8f330635140627f851b0f510c6e1b580a10126016c02c8bcf17e22f9c3a5812517b606bc18282b317ea0a643b54257837a0da41b5805904ae0c6c5f88c070bde12b45ed80b91e5e016c5f38059179e1d1c397875506b210a421683550bca1c3c0dd84ef04b609646058bf51ada2f8218dc0a50142017402d8059094e12ac2578bfd17d22f445ee81251e460c6c7398423092e16ec2de85130c0e2fdc1558f2689fb029404984e99bce0f9218dc01d001e145c1a5425780b230346048bd317fe12dc5ef80a50126007400783e50692145479141bd80ae2c3c0de810908822c320dec05700b62bf402c8af51602029431e8af902c62c342558b0b0eee0e941b380c10bde0c6c1ac8429085a06f427484ef00de01ac5848af708b6095a274c05700b62bf4127820b15fd06f602b8b0d160217bc02d8afd036606f40dd8afb0dbe1c3c27a84e90bca1ec2277c1630e0d06ee0de81bb0c310c6e02b805b15fa016457a804d0e6e1e7c18c831b04b20a6431c8df70d3e002c06f80e106b6140427e864e8637015c2778b10863313fc12d86390d3e0d6c005831b063237dc14d82970c9f179430c870e8c7b12b458644ef960635b430387a089430ccc26184ef09ca1e9a045c0a50126015c24c86010ec2022c1f18b0a811712643b0860100ba015c0458f3316fd022e25086010ec2022c02b8f33040e2cf2250c1090ec2015c2208b6281171d8408486010116128436c864f025a1c4c2f5875486af0f8c5c5408b814a024c3b083e30c02015c5c580570c022e345b081091e3a2dd4189803906ae022c1058b568117016402b8b1d02c6016c5a381b3017e022c16d435780ae01a4035872f15e22ca40c6814f0e610b6e127804d0c6e18f478b86131b9e140427e80df01c207a430c81050e1e17943aa408b80b6015c5a3824f00b22c740b180a50142013404583b306ae0eac5c781eb170e19ac33786130d1e0374594845b05b6124a3b0cedf0c023d3c3b04dcb84b200126a9c20b19f11ece0f582951aa51d863b08dcb0c02042405280930f660fa41038caf041633e43aa870d80b6333c1278059189602840498125192a06a40d7813f02a60bec3868bc48f673d7c084851b0f660d643cf4f619a6a3bdc69e4f5f8ec2180408480a50142024c02e8d4507d23d3c7af8c91035205546f34f5f80ba016462181250ea92fb61f18d4497c3181c3ab47618c020294049805d0ec20f8c60047619b96180400e800f06d23ccc5fd876106912e5e0508093035d1d8602d8be70212028404984e309ea2f8401781b30ec2089c0e786630cc21a04312820b17da02ec127827300ca0bec0c881af17b51d86049800f010e2e5c3b0823304162fb23b0c7611e9f36742f54dcb8c0202940498dcb07c62fc26e5c6011b96180405280931e9d372e084805d088610746e54f5d9856049463d4f4f87c634526e5cf331e35314e00e800f1b952e76049800f010905165ce8c53028a2e825cec14702822e72300cf4f06da18041e883d7021201742208d2d003a003c3c68f5b8a3e0d227acc12519093d5e27885f49eab017402c8c1302462f627a9c5c30bf53d4602d805d00ae2d1412d8259170a181c5b54f4f80ba180402b8edf170118061eb860107a21e327a6c305035d3d2e292820b040e13e45a98b3903663c5a7a0c01d001e15441a44f1d883a110a300c36706d6015c3008b771dbf04242204bef8bea0ad6052801d056905a60b48ede8c03007400786010a3e0d2a300cbef014a02847a08f431e8e123a1bec05b00ae2d240268b931e3a096c1be42bd80b6015c5a48059163e177430085db0c0a3c7415e8b6e9e8f11a42fa4f4197de3c9620c85f49e3f17d45f7c01d001e1d3e27883488a33048424f42b58a960e42084c0a10126015c3a782b5021217bc5f781af1e3e0dac1b38b5d083a1d8c7a085191e453c7e2f78f251e3d2fbe02e8057003a003c5f78f4716bd2fbe02b801d001e0dac1b38bee9e932f545af4dd99bb21daa084c1091e3e1d3a7a3c52106962f5278fc5231e812fbe78f8b5c9793015c5ae477780ba1ddc1b5836d17f11dde02e8057160e0d9c582476380b2015c5e4410980b20ad42f7805b02120b841514109856a17bc3a7876302120dac1b6805d00b2309c6808123083a2fba3b6c0ff051d042615a85ef0e9e017402b810907ae3d247a387770a321db41ac8b5e9e8f04347a34f498a461e727a3c2b50bde016402b8b1482131dac08487969bb30f5c3bb410980b2015c0868b14820b04240828dd897ab0dac1b68d008ec710ec15a42bd85321db215ac74f1e862f5415e82b50ec53d0e02e805717220dac6a547638142024c0d7805900ae14742918f411e863d1c58f8b350ec6043414c8b6f1baa3c743cd4f4780ba01641b58c43024a32427a0c74b07ae1d4a79ecdd70c46079c31a4f1d80ba015c5c984ff1701354e050805d00b2312c6a2829909fe349c6ea8d528e9f3c747a08f3d014a0284049805d00b6016402b81af0416081c28e852307d22e2c6258ccf1a8a32bc64a8cf9024a093c397874f06ae) (q (ReplayFast.packedGroup 6 0x38600e800f01bf107c1a3400d86361e2c21481bd00ae007400780df001a2e341b3850116f100360de831b0852037c25684a5001a0d9c02b801d001e04c4070850116b904c602d8057003a003c2808b4281c304c42fa8001074a024c02c8057001e038458c8b2f0bde058c06081051696050c7a5855509e6021c59c803515d9050e12a8057028504c602c80570bea038458c8b2f02c603042f7807d874a015c0268105169601b412a86350c5a04c403e8f4b0287167415a85a516f62dcc1388b5280fb02940498057003a003c2aa84f3010e0e4459c8aed16e608bc1cb807c8263152c2a68f4a820b028c02b801b020a08942a5854d0a723d2c0378b72820b15542a9823d1e9601a457640e1883a1cc2006c31b094a17d406f842900ae06f45b080e1083a2dd41898059163a016c5a380a50126013400e800f020a111407f828b010a2cf45788039036601a40068b8708b60e4459485270a6614e406e8b8f042e2d3a006c069062601341d583990e861e241c28107001904162148057037a0c6c5b080e1083a2dd42568b3300b22c7405280a1003a125c1c78b87020a050c3a18789026204342ee87648287015c052801d071e2e1c0378059163a058c02d8b4701260134007833b067a0e64578814f0482021c5948b570486155406e824f017e2cf43d281b306f104c63a18789021a3ca43b24105814602840498057001e38cc0428b2915e2050c1cc875881c317bc21f40df8852017402b8b7f01c2037c214805700ba2d7c2f78b8300b22c6c05280a1092e04143aa810d02621de2082c5c70bca1c3c35f842f07ea1d2408681310ed10386214805700ba2d7c2f7879f01be10a402b805d16be0c6c5c184ad166203040de805b168a016458d80a501420134070829b052e0a642f28b6b0e221c5c3528371092e1cdc3a38f510c0e18145c283a903de1c2418a828b167600e40d9810483df017402d84c309f6144c3cd40e181c21d9c098c5dd1e51038605280a1092d037e214805700ba2d7c2f7831b170612b459880c100b22c6c0b1805b168a0134241861502621e7c3d085c31b661c443878d690bfe17ec12c8299075237dc31c800901be03846fd870909f607ba098c0570852017402c8b1b00b62d145af831b170612b45988163018217bc24183f9088a041c08682df0ef216b43c1818b0eb6082c1038b551676093c0d981e90cd604dc32a8131164d16b602b805d05662d7a16fc0570852017402c8b1b00b62d140de8b5f06362e0c2568b3102c603042f7848307f210fc20e8b710b8e179438b870f0dca35a435f85ad085e0fdc02b805d00b62d145af82df049e12861058b5485bf015c02e8059163604345c1831b09062d7c0de82df0bfe1dec07f82ad0eba062c3c342df80ae017402c8b1b021a041c5c186150636120c0608163037a013425082df07520f3c28187b70a361ed2250c05700ba2e0c30a80c10bf60ea4250461580ba015c037806b16fa116c59344a180ae017402c8b1b02c6016c5a28b5f009a18e41458b3b007206cc30a43f9809a1cbc3aa87470eae171c6d9870f1ad21afc2ff85fb085e096414c83a907f2192a214c31b037a022c02e805b00b210a41b68369094210dc23684fd1a8e332c62084ad191e02e409281630eaa1d1c2e385e50e1e35a435f842f07ea1d2424187571b9617fa2ccc0a5012613be2d183e489430da41b68333014a024c25084b109d1128602e80590032003c78d8d47188212b40818c8f051604fc05c812502c61c1c65444298636022c0de871d0956017400e800f085214045ea8d02885306f418d808b0e3a12ac2568af5094a128457b8437083a1d1c2fa87550b8e1cbc05c805d00b6016439f8d2b1872330c1ac83550852179438b870f0c3a06ec277825b049e34e42cc859d0ea51cfe2e3836b0bca1c4438786e10d7e16b4272874d09e61cfa57bc0b900ba016400c800f02060a2c09f873115f20dac61b8af719452be605c80591872329457bc1630e0d1cfe0518093001e006c2a885550a9a1d0c3a980870e7e08941e98bbd19ba08bc6524af580ba007400785010f4f32141b58c868e3b0074007871d0f4e0dac28087b19a6e12dc64547a780ba007400785011a5d1c76250805d00b2006400780b90e3a34bc6878c45083a058c081828b027e1c1c656471d89420dac38e878b896213f23b0c20b19e51cc600e800f068d1c7605c80590032003c69b8c4d083a058c6298103196204fc383cdeb1bad128600e800f0942140620e83468943017402c84a106d634bc61b84ad1eb112862508d37187212b40928c86894312ac25b8c3d024a322a1abcd030956341a18dcedf0636022c08487af014a028402e805b06ae0dac280871d0f521e5c2e385e50e221c5c370861d09421c1c24a85db0a2615642ba85950f591c1e28d8f3a86af0c6c04581090f5e0294050805900ae2e4458f83570e3a1ea43cb8495085a0af42f2833300ba016c38887170dc21a9425083750a2615d4383471d86b21e5a1abc0a50126015c5bb836706ad14061b4836b014a024c02d8d35198a3d8428083e88e0f1eb41e9878a86373b7c02e805717020c6c052809300ba34b41b68bec8637022c18d81bc8cdf0284049805d035206bc09f815305f61c745e1431b814a024c1f1801d001e0d1c20e834906361e2a31ec05d00b6333218dc05d0a3e) (ReplayFast.packedGroup 6 0x2bb403480b700fa041401a8b4b1672050c2798f4a86270c4c25b861509f90c4e18983670762185424c80a50146015c02685330b4a2ccc0b8842b0bea19ec578820b16ae18cc350869906b611fc27c84ff0bee2e3c2ce858c8c6701a412780b50c7d18b630d805103ca022c02e805716be2d745968367096e2d8227ec47509f918a65778217814a024c10b83e48c37022c0068475030e0794028861509fb13f425e46158032003c258846d08de040c29945a580b2015c58c859986ce2c72299c0570eee2c2a274cea50b290eb63c783390f1104c605280930be613a425e406180a20794045805d00b6015c5a28b4306ce1e2c5a3405181160294049805d00b60184098836d00a232ec5f28ccb0bde0eb42744051811601442998d4f014a3cd4299c05102620db4030808b00ba342c60085ef075a17d2277c125076b37ac03243ad8032003c20d810308de110a028c13106da018402e83ad00a206cc2cc820719510eb6098836d03ca0294049805d09de3c6a126c62300c9014604585ef001a0294049820b00a213bc2f98475097a1102028c13106da0184045805d0bfe33d4098836d00b2018402e808b0bfe31040068475014a007405d824f049a169427c851703d6373c2d18051075a0ed46a18d490a660e422ffc4b71e65168e39d833b0e69093605180a101260174007801b0b46152c2a9859d056a09322d2c0a501460284049805d003a003c00d85250a9a15541f283910b12093611280871a7e352466f8629178104c603081e50116003402e805b00b234045fc8c37198205c42ff8d2b017a0e9c2f78e190c2a321425985f50c3618b410585a519da093c12681e903d60a6427c8d1d0a4a0c142aa81308c5b017402d862d1981186e006808b03ca018402e8d0117f217fc70c8d2b0c2a321425985f5074e02f402c8c3702e2016c660861b021a082c676824f049a07a4316c1b3040e328a126c05d00b63304127804d1bf6373c31c824d00d2336c5dd823d0e05169602e805b1982028c0508093001e006c2d2854b0aa6167415a8ced044a021c6988d2919b62eec0dc86298a5218ca30dc1e500c20174006808b1a0217fc70c8d2b0c2a321425985f50146006c30d854b0aa6167415a8751044a34c4694852919b5186e3a983d30e85185602e8d010bde2fe423a8187087e106c25e45ff814a024c1f181e500c2017402c8c37011612dc6428125079634041b785ef0d4a1d542d6c7170bd50d4e21587468633082c677406186d60da40f2800d014a024c02c80610e8e3c8c2158c390a360f92030c00d011607941b4836b06a616b42f7843f08360294049805900c213a461c406180c6022c2d685ef08820dac1b4800d0762079402d81710856049439b879f040e082c18c8cc3194a33bc0d9806086330294049805b009a0f942d084b718c60c6464645ad86d60da40f2808b014a024c02e80591e3630942d683e3024a12dc63a435380b22f2c21583528b5b0dac1b481e5001a0294049805d00b6016478d8c2519720f9418d85a919c10d4e1d880a50126016c02c804d17f62f2c5f18f3307ca05c425b84b10b52085c5eb8beb172a0494034800280c301841a98f1685b712c46f341e5801e00741a484f101163c941a34061849e02ec02680030c72018434f82db06b600240f28df687b7186c1ed4527836607a2280c14d01090e1630f85ea86e3157c1698ed884af3ccc25884fa81bf0da4682408b84ae007400c800f011611bc23683470206037a16fc61f0819022e799808a81bf017402b8b0d18060da45fe408b84ae003402e801d001e06f416f808b006235141b680df1a59022e1b8838500b60164045836b199e312c64a81250636354a1c2c0a1012605540d443718032003c237846d0205095e006847500b6016402b825709fa06f416f837100620ec45ac8b8b163e2d24061824f08561cdc1038051167e373c0d981e905322dbc25c80a101263d340454371837a0dc402e863d08ea01646a28cf718860e9c1278207195612e43378c9109361ce437e4371837a11d402d805906d6333c6258cf9040e0c6c65784b90e190c6e1d8804d02e210ac39b80038176093c31a8de10c46000c03242df80ba0b7c601836b180d0b7e02b8b0c84af003402b820b16c606f4052809300ba16a41f48d0d037a01641b48c2b1a0a10ac2148d7b1eba1d1a0dec05d05be3434070c36b1a29022e02c8057166a2e2c58f849b08561e5a018c05d00ae2e02006c1bd0636003412b803106d60da4070808a862b082c68240e181c234ec2538d348117095c018800d09fa0da41b5801d001e0c5469a4031837a003412b803100ba00740078d4506da0dc4696403184ae003402c805d18860c6c1c284af1922049405c8d0d01161404696803100ca016402e8c43095e32440b181250172016c66680a501460284026801d0c4618a432e819b05f6082c67b824f0ce20bfc14a8d2505f237542418d4d1c720e3c6a04501801a0c6c120838489f717d4214c0a501263d041f243f980561c7a1c2c05d1a950de66b58db084af00340de805d00ae095c5c08057003a003c5c5836716ee0dc607083158e9e17d216fc05716c5095e18d800d1e7e024c052825684e309d4121c6610cfd090604980a507ca3d046bc422f812602941f2800f003a3d6a10bc00f11d207be2a985f482631e743be826f0ebd)))) (q (q (ReplayFast.packedGroup 6 0x1b46718307001217d2036c05d00b632ec026824f00d903de01880f500ba00340028059184e048c0b385ff1a1602f406c805b1976013407b8d0f02e20e9c0b5817319c6093c6f2862300db18d4036806b19ae0afc62a417381ea00c4006805900ba309c09180d9005a00140b385ff1a1602f407b8d0f02e20e9c0b580a101260c1c0d6813f02e610243204173803a003c1a58521087105ae02c805d184e016c65d804d054633f412c82990e66192a07bc0f500ba001402c8c2702ce17fc685805b197611d408486010f5e03dc0b582d105320a8c3b5416b80ba338c0c38cfd060e1dfc18186950bd503de018800d00b2017407a8c27024600b406c805b1976015c1368de50c4a08446e88c53081203da0b3c05d01ea343208ac093003a003c0428347027e04520b0c01d001e1244739834682af0294049800f02ae37a203dc23300f618c43318edc80f708cc03d414581de0a4207ac00d01b703bc05bc2070521023625b83e2810702940498d7b07c500260518093003a003c7a082890aaa0d22002c05d000a31dc004820b18dd01460b78dca8013003402e8059000a304c06c805b18ca31dc07780311eaa379412786230cea19147188c81001201445d08145057e3a7c6344051801a00c4002805d18ee002409f80ef1eaa016c6328de50c56185c12780bb0126003c0418227059609ca004c05d00b2304c06c80ef1eaa016c6328de50c4618946e8802d01ea10243988c8506720cdc1038c5f0e6a1842002c00d006200b402e805b00b2049c0288005016e0584046816302ca309c60c8c41183e0db46f28c371886188c31285ef1bb63744398840901ea002406d81e9053a1d520b0c031001a049c05c802d00ba016c02c81611996310467a80d91bca18942778dd1093203d4204843b1a890586018800d024e02e401681470769045620480f4816f001401880b9001a00b402e8059022a051c10580b7184d051e24c816a8287058c0ca411580a201741058d0a800b0144018800d024e02e4049805d00b60164007813f028e050408a8ccb18822f0462c81630106089c002823f046e32a466f8dd70366095410a400580b20174620805b199633d40b08de5000a188c6918675057e3a7466f4115801a051c09f805d012601640078115010a2e6208ac13f001a051c02e809300b6003c08a8085174904560b1800d01b204fc018836d0286051c09380b9005a01740268b9d1766082c5d681611bca19c400286230c4a0a6c14b8bb90c8a0afc37a8ba900da086408a863507ee0e0c266831c82c30174127825904aa33a415f8cd2828704fc02e8093001e02140a241319bca093c6e340b782c613ba059c163017213ba028c0b302c6016402e8167188a00c4006812701de3ccc2538051042e058439e40b3814a024c1f18031001a049c05c802d0166364432d40b3893200c400681270172065c028c0a1027e006402e800d00a2051409e8467028e17d45e184ab0261014609f8b9c8063017402b800d00b22d7c58d80d900622e0405b8b310242058c08886490cb601440a18b7f096205cc059862882e712c424c805700ba016458d81630242065c0a386288287126402b805d00b22c6c0b180d902420444324865b0126003c0608143032d05ae24d8600822b01b40dc8612816f017402b8b8100b22c6c06c80a5012605cc05b83e316fd02de5cb82fb00ae017402c8b1b060a2dac0b7805b168a0c245aa824f05320454326868d05ba17dc05b80c303ca37dc0b58069164e053457741e580ae017405280a1074e0f341d183cf17062df43d6849308a22fba0b9c05700ba016458d80d9170202dc24c81a3096e12b45bf8b830e6e128402b805d00b22c6c0b883a700b62d1405180a1009a093c0618df70c7e0a5414c869916d611fc2fb82f8816f016c02e8057168a016458d80a10126387c0d381a917060c2418284b702e22d545b58b7f049e030c14c83a70e6e37da018c05700ba00c45c0407d803a003c23683468063015c02e803116fe014400680591636036402d8b4516be029400e800f00fa0434090810b166212cc2568b83074e17bc2fa80b70aaa154c2a7834907222dc45be85a3072a082c292878d16aa13e41ec824f0d0902de1d3805b00ba015c5a280a3012602dc0b9824f04b2096c5aa8ecf1c5a2e120b9c1e500b6017402b8b450146013400d808f0c72195c3478dfb1b922d3411285390a6a2df45c2825d02e62c9c15f8b6a83cb028c02e8057003601b40378b4d16fa14e411240b78126017402b800f016e021c577407d80a201f4236805700ba00c45bf85f50e860f4c3a98f41056a2dc41ca8b7c828704fc0a3808515dd01f63a2805d00ae00740078743068e0ce45b84031814a024c1f2805105b600c2028c05700ba00345af805700ba016458d80a101262e0422081091e662dfc0288f3116610146090849b0e9500360528093001a0f8c02881e500ba015c03e8b5f16ba0d9c5b0410580ba015c045cb2f16660d9c598407d8116003470c406186ce2d1a01bcaf106ce2bb2006c05103ca022c00680a300ba016402b804d00361264030861b0c5a185403e8b7116622c6c58384b70bea05c45bf867b074e2bbc0348037016e0e6c1058b55049e0f6c3858593044e08ac5c28b4d0a6a089203ec61500b2015c1d88313160a2c645978171096e17d45ba867b0bde) (ReplayFast.packedGroup 6 0x198433540038b8a131478a85e68003000c000800500b2001c1b48c3b06d608bc625400780b2015c58f40038002001400380a50126007400783e3011a000a003c78b000a0004041800380b216941b4836b18710006002805d000202f400c836906d6000c01680070f4e12b401b87b0800f0024002801906d20dac05e800300b6330c0068123009a001c18c402d8002001400c800d024602fa001c0010bfe003400c8123000a000405f800d0032048c397800506d200b405e800101b2002402d804d0956000c01b8cc7000e02e201bc00d0032048c1a980048007016c0268c8b18c605c41d8842b0416000c6364019801a03bc0028009000202f403081211c3217bc02b843f08da10941fe80f7020a12b400c836716f210ac3ca8367014a024c02b801d001e1e241c78b73072e111c01b85011649006625680a50142015c00e8019171a2dd421587950f120e3c5c3844707322ca401b814d027903de02b84b7095613f459b40618002001403080bf81ee1102030c001001201842f7875480c3126439780bd0002001400680ef00ba016c02b85e30e8e3c8c21f842b085a11b421285e50b7616f438b870f0a2618746b485590bf61d5c2ba87530b2a165c1e5836700c22de405f84ad165d04261f8840c806300c438c40f786a6042205fc121049e02fa05ec0bd000102fe060816301b2013405f8301033503d622d813c817f196c32c86490c6a0d54088406180b6015c0308b42817302e4117872500da1d82003c163017203646f2824f0c46189c3228ddb0dea0d641aa800681470fc416f408f86b207aa03ec4070b7d0006047800500020dac1b480a31a6a01f4006812300120d4c6a884c11aa6016c667812301b202ec6f2824f0c4619146ed82071c6232bc693866903660c143d940a3801a00040918747001a0004091800501461cbc1b4805b009a0d5405f8cc5062a322471a80b902c604c205fc005011e0034000812306a609040028369045e34ea051c0a3011e12bc0068001024600141b4805b198a34ec18a831b1c69028e04784b509f5023e0068001024600141a9808f0002003409181090ea9023e052809307c60014000836b06d234d400680ef014a028400e800f011e0d64215842d1aa2179424787191ce61b6c1a5849d0a2e1ea2047c00d0002048c3a340318db6128a000c005006200041aa8746800300c402b800d00021cbc59a805b1692002400280f5052a0a645b7808f00ae2cd40028b8b06ce051c5bb874b00fa1302047c16300b6015c5a480d9014a0284049804d04162d6412780bf011e378432e842b1e7e028c1f48ef7092a16442fb837c8147028c050809300ae12640cd819705f604fc0a082f91c662caa07ac72f02c6015c06c804d02ce192c05f8156800300c40048005001a015c07a8b8b06ce0e945bb816701ee0584000816f02d62dba000c0d900ae0134087864b0c8e01a40008dd1022a2bca0b5c00902d60a847948057000a03d45c5836716ee003407780a5014205c47a187311ce6125a0b5c0f700621d0207bc0a1052a002400680d90062015c07a8b8b000a0e9407b80a300b62d2414c8b6f05f205ac1b38b7700fa12e415e8dd501de017479185130e6216f4211416b8012001407a80571716003406c8031074a03dc5cb416780b6015c5a4824f02ad058602b80c302af082c5ac40f780b6015c5a4804d06120c145ac8b6f049e030c14c816f0e5e192a07ac031000a029404983e300ae12bc1a98b908063015c0048005001a03bc050809302422cd40188b7706ce2e2c15b81af096a12bc2138b9108560eb2018c057001a048459a805b1692002407780a10126007400780311716020c0d481af060a2dbc14c8f2d00b601642f987311e82108c6ec85bb0555020e03e8f1e806310a40414009801a015c004803101ea048c5b140f5806201646154031801a03bc004876300ae001402c8031162a0dac2ff8f38806300340048123017a015c00680ef00121d8c0028bc906ce17fc5b0400980ae002401881bd16c200141b380bd16b900c6052809307c6015c02c8009162a00143a38b63085612ac5b24009801202e405d80b1000a0dac0188ce51756055c6354031814a024c01885a907c900c602e800506d63c6c00480b1176a003402c8c2901b2016c65e802d040a32740d98093003a003c1a48087022a138c11386430cce073a004c00d005a01940048031037a02f600e800f011b0d1c1a484191ead00c60048031014a024c02c80bd011a30aa05ec0a5012602340028f33095e0d4c68c40318c461914312800d005a0014077805b00b2013439780bd04ae31ec6158cbf02c21bdc0b180d91a260eac18b8030817b003402c872f0c461914312800506d600b402d804d18f230a465e86f702c60364088835106aa00c6018861280db05c421581108063078c31a40098c461914002836b06d2003402c8d051a06309406c8009096e0d5c63a842b0de90026002836900b632e41b58d030c56185c31186971bb60294051809300ba015c00d83e91dee16442d48d0919c20ecc27f825304ea37b42b382271db63352002c0a501260174018800501ea059c0048bd5011a342a004c167001a016402e80f5184e00c40918005005a17fc68580bd049a03d4018800d00b20174613812301b200140b385ff1a1602f407b84ad1a1e05c41d3816b0966)) (q (ReplayFast.packedGroup 6 0xa3a1dfc2bb1c9900ce6e0803286ff0b244834219843218ca088c4790b8638f4365872907d218ca019c61700661a3c019837f02221a321bfc93306f70b244fc411180661484356833901e6028c6d940f392620b244fb40338c2e148401986f50cea3aac07983810d4103ce23c8111077e03cc6d9871307d503ce539851514f500ce29080330dde0fc40798a3f0cfe191c223866e81e711e431e87111b6619bc51e40338a421a5475a8699027e0ce41e886731d6e36cc38887170e1e1c6435586b50de21a946b486db073a0e7c206841509fa0dd41b784a306fe0dec1f98033024e0d6c0798dd10d391bf616489ee8d2b148437e86490d291bf623c866f0c7a1c446d986fa8c7b0fc435a86c9081a103c319833301de04bc31e46fb91f61bde16489c28deb243c16489d68ddf27ac368c2c912491af64f682c9124d13ce15c828d051e365427986af82a217d2158c2c31b2a05f414682b10cb51ab647a82c913711a86477869f859226ca34cc9b70d2f0b24479469591fa0b244e2468f92060b244e5468d923e0b244f3468593ea0b24497467f867219bc23c81e3070219ee50782c9128919d64e482c91201078607e81e1052119ce7318d9a8ce3276416489108cdf0ce41e88daf021119b636586b70211199e1fa84771b45196e32c809502f23c2232cc2c71cf60b0a32bc26f0b2d19562668f090ca7026424a42658aba173c2fd417d858e0b0c132817c8c9f0ce46cd464d842614b2325c475093919261f886488c8f0ce41e886468c930ce41e883810c8f10341ce86ad0d71190e2e486419b7a042230fc33902110ace159861e8c7b13546ca841909ee00542f986388c5b28bc3168aad1ade2b2231cc15b02be031c043461f9d1e003c11b81350c3d18d61f88d6e82fb05f41128015004e0d1a319c3f11dc90b6633682d88c630e1420844d589aa1062316caad07e2298a315c4cb0ab60e5a00fc073003e1062314c5c30b9217144d24627846e187e170813302320a8a30dc3691881185e07f861583b60a42308c4cb0ab614b2300c3c1092913a61e984e88bff05e40ad41d38002074a2e6c135083115d60e78135039e15d4099811880e301cc038815e8b5317a42d2c5c90b8e253a2d1c1af02b90c36173830c8b3b056c0af80c7035d161e0c084cc8b0b099c305457585e6177421382aa8a7b0b9c306453386420e42131c47704c63572280c49b0bd113f626585631d2e3b6227dc7fd07aa20e2277c5510be913360c282c2896717142e489a0894f1b2c3618da289431b0c365449b8b8617244d54493829604f21bcc3791ac9124645e82cb141911fe1ac833b021a30da14ec479053911461698dfe889f263c4f782d3157d10b650082cb116110a623e84791519109e00782c088330b1c16182650449104e6b287110dc23c0a205c33b065d102623483fd084239cc190867287ef35a46d8404b88d20ff4025804708490fae23c86cb0e5211341f4c2191b6d0c762b1831d1b9a3b621edc5d90b7d05f60be822487b30fd447f43cf85f20b021e6cd9d1b650c6619d8318877f0c746e683b2876b3c4477886e682fb13540be43b38ac6172c2fd43ad8bd20e9638886e11e210e8e1a08e70845b131c6d987110dc21bc4273822d1c750c6e18d89b68737089416040a18be6023405c83c301410e661098e3a862f0c5c373439786b217a438b86e50a050e0e141830a86fb177c1544365814e069a1abc2830b550d5635e865302590a1635e8653025109e6142827886a7175430443518d5e3c3a19bc04301110cbe72b86e11e1d0c9e19686ee863b132c2b1852a8197032c042431b86820c662728d711b650c5e35d8414862b0cbc270413b880a04ec22f43138bd21c4437086b508161032184c34100050c1e19383bf07210c0e1db84b885bb063c0c58826829b053443942bd81520be215ac18f0f850a8672e849e853b11ec540429b87ae128a131c6c91cc109862638e4684bb1b4437f425b8b9e0b4c2fe42578996171432742558d761b9a126c5db0a2509062e28e451a2105860b08728847f11f4450423785c20b0a117c7110bd508ae199841284330b4410bc12f0585085637882118e0216520f4c5cb0abe17ea0f2c47908f629120f1c3f1089e369c20641cf85e60b0a0e1ced516c506f60788e04837311342638e6d0d9906b66de841483370fac2f5419786b2140a0cacdbd1d1105f60df84f682e70cfc6cd416d8aba35b20b5c52f0aba059e376872b0bf9058e6b58d6482c31c4c6d941578abe3b620a6c18d0fdd051e2ea860c8283156c6d640ed800202b202ec05d01d904c6071828e82430cec7834115819e1c1202bc5c700ad001e2a7800682231574749410f82da0972082c02f1db9034613080d080ab015437d409388d6024a00ec469003903d60c080f481d303a40be40f785a636c206cc17b175d03162a68e68817f14f46d240a58106029404340bd8a360d9205cc39307220cb472f40a5802a005c11280ab072102862f986090c1e16ec15f845e812704dc230408d826e0b1a041c09701320894013839080c3187c6b3401d826e007202dc3c304ce14fc2c4405986823aba02bc3ef086501362e885c70b9a2b9201dc33b147100de062803a805b21144278341108d00761fe845e8033136c014400f8386098a006c46f03dd00262c280ab0b0d001e10f8246800b) (q (ReplayFast.packedGroup 6 0x2941dd8575062602f4164890c862727544e389c90fd625341fa84771aca368c35f870e82db17240b680ef0522072418983410d2e148416488f0828305046ca85c1052203bc0b640bd817a1c2a32ac9ef141a078c4e1464b92a214844a744d58ba61952245c4d513dd0ac616488d682db17a438886b51d12103c1f88670822f3a247748a86817b359438c86db05920ac448040a5803e0eec018813705863654163841905ea0a3400a801b004e045c21e846b014a0d34245816d0bea155c10780bd0a36192c19f8b771a6a0dac696464b94c628643998a5e822f1c141f683bb026e073c6ca829101de11ac39285f50c9611d428d87070e1a103c35d87190bd625ac08b89a88e0f1c1c20786b30d761ad435f87190dae17ac24f872f1002045c41d472f8322368c4f147078e6a1c1c39781910e611cd64ea89b3139e1cce19d80028e631b6424f472f8e261b0c6b28da314a11c9623580310e3f155c2fa471d8592234a386c94d0e170b24464470985921f62383c2c90f9d1c1609b82c30cde18147324655821a1952381c3391875195632a844a8dff24b416489f28dbf3bd437f4427884e0a9235ecaaf1462078c53245cd80461732357c91f11ea078c48146ad93ce078c4dc46a19d32046c01184188d3b105402c869981de0724148469583fa0aa2346c2c9119919fe23c847b102916760ad859d02f20b0a0b3c1670ce7131c296466f9dc61062300c46b026e399423184cd0c0119b616489048cab1284218462b8782123a303c9e9059224822d4c9db0b470b2448a44fb85ea36a413382c089ab19b475f43b587de0ed2253c2c9126d0eee018839c873303bc20a41e387020d0408481e30d7204bc3768399058d0e7615d8523051a0a3c2ab86af1b290ac63e788ff03220a1623b849e83c30b243eb414188320b1c0118140838b11dc25386b082fb1b1c36f4141804e101c0e2411786820ed2019c3d3073900c60188117006204dc6ca828d1b260efc30b846b087a13bc16182c70832009c0f08033014a122c303820f0a2e082c1a38363050a05044e8890904de29d20a0c17d121609bc47f8141120d0a1671b8b5882fb274c4e38141139d05b647483bb02b900ce018813709aa0b0c08b82c71b2a0a446c980a50c0a16fc1f68475039e03bc01983bf02da05f20d7c5c70c5505f64fb89b9067218c20b6c40f0d661afc16487d5119e368c4894033806200cc08bc1371b2a0a3416382c308d60c142fa80a5099a195432981ae814b11ac23080b9014a020c05485a28067185c01881370066365414880ef0586045c26a816d02fa192c23a86050b7e0fb420786bb0d6a1c6436b85eb093a0f4451e416d826e364c6ca829101de11ac2ea85bf0bea0fb4325840f08ea1ad436b849d093e05b40c884fa82db282c1ea89be822f05b4018813709aa185c6ca829101de00cc08b8285022e0bec01881371b2a0a4407782c305a205b430b82b10c7a0b2408b4285826e073c2d482c911ae24743ee810d1d12064414245a988d617542df85f507da192c20784750d6a0b2436b849d093e06443e683d50fb5045e018816d022e04dc6ca829101de0b0c163828d05a2185c18282b1046b16a450a4117806204dc6ca829101de11ac0e78d93022e1f2c46288df0ba604341f78e890bea1acc32586bf08ea10c208bc031026e185c01982c31b2a0a34148811703c205b41df82348c9711ac09b80a108c108d609b8d93039e256c4e187f51422278c21e83d5021a305c625823511d22e6a323c2c90c7b2524742891c8b533a144f1416d806204dc6ca829101de05b416485eb0e221ad47448415067223c20b6c617006204dc6ca8033052203bc14682c3058e16a40b6830588d604dc17283050bea3c2404c8083092a024a0b6c1371b2a0a4407780330b520b0c168816d14263a144f0416d9b2a0a4407782c305a217ac0b68711138a1ad419c84148b53395409b81cf1b2616a438886b51d12103c4da89e107da0f543258e648c2b277c16489188aa3064414d45218b8e38fa115c3f1052213dc077822a87c702a41f140318062146627786170066054430a424185ce0b041208224806715440be40319b8200c430b868f00621a34019803103b60a3414882af01de098c1648eed119d098e77689528063370401842418156099c29040318066185c01882631d56090428c81db051a0a4415780ef1dda234a28cc2c903b60a3414882af01de3bb44ab426392820b2450540318066185c13180310cea090634c83d503b60a3414882af01de39542518241059206443e9424192a2359438886b51d122762018c2630066185c28c86a10c2e0e041ea81db051a0abc12082c911921f3c0c880311ac909061208517139d146601983f103b613ce148838581de0e1420742638d7a185c485803304c6076c1468291055e03bc77688d484c700cc0ed828d05220abc0778e05059217244ac40338066185c131863d1b260b9c279812f05822b345648aad145e18b410983810d9a1bb46ba8d110ab21464562463d84c60efc07942639b82098a290c48f0c1d098e13183bf1d6d098e1318dc1077e3b0a131cdc104c514662ed860a84c7185c1318519077e24321f3c0a907cd14661318617077e3ac2131c519077e148447d838107aa098c48e45218c921bda28cc3bf1d8d145674485190861111e07783f3855e) (ReplayFast.packedGroup 6 0x98e09b82c2837f098c1fd81bf0149098e1fd80a50b86098c226828c84c70fa41fd80a50b8602f41318291089b0724762426381de0a2c13143e987f6029406085c3017a0eb4529437b88fa0fa2131c37b055e0b2413189ca86f739fc48140c18b8604dc23582c3058e0b4410980c0814b02f400f83bb06f61eac56580a508e2113224dc4750c1d111607f824086f70dec0b1c3fb098e03fc14881c902c50dee1bd8445017a050435e437b817a007c1dd837b08e200743d1844d81fe09ec148437b817a05045578933026e36546c7837a87f702f41dd80f301fe0a4423887af003e09ea1f4c7110e1e1b246b483e908950c4e388870f0e321ad435f86db0a29058e18984e682c305846ff40c18bd21c4438786f11ad238ec6db837708ea118200ec13705860ff400e86010c0a19ba05ec3a901e602f406085c302c6044408b82b3037e26346b287110d6a363c15b81c9051e03bc20785b11ae50fae2e385c912fd0ea607f83878522081c147427b83b207446b182618882108a0e2c1d103b200a20b1c11702221bbc2e183ac822f170c09b82c31b2a0b4414880ef0bd21c4438786b51ad2103c0e28db6818302f4079811702c60acc1308a570f221e4c4bb84791aca1c4438787190e261b246b486db07d636dc7a9849f093a0b4416a82d70752030416186370c7e04bc353869308960fec1c383d5072a000c2b3426182c603cc05e81bf8b8606fa11acd9502960a3a0b1ceab022e03cc05e81630b863b1410cc1c907ed058e33a847902c608b416483811365058e46e88c902c603da08bc0f3017a050408b8eab026e365414682c70426170c10c84cd055e196210cc46b026e11841bb8260817b050410c80bd01e608d4159827b1576126c182c63d1c0909ee15984c709e626442e4817d1ae508d605e8141022d086605e80f3028229e4159897d0b9206fe762817d8392363a05ec0f3028205f437a81bf0cf602f41fb41bf8cf63ad40df82c9074a23620dfc4c712ba172434b81c91ae505f60a086f502fa06e609b85cc82fb04dc1638213058611ac07981410cb213340bc8e6508c2056c1f6837701de103c35c86bb0dda1c6471d850081e700c41dd80f314da2b040a08add02fa28040dc8ab508f22b5c159899d04321acc36a8ee9093e03bc0c382911b2a04bc319844d0d9e0b4439682c104ca06fc56d822504f60c3a0dcc0f3077600c40be868f140105f6164893a822f04dc16182c71b2a0c1414640f383720eec08b8ac901e61a3c6c781c91b2a04bc517862d02fa0162079c3bb01e6045e11a82b3022d086623c8d690d8e08646d84117877605040dc82350d1e189c08b8d8f1b2a04bc31986cb0d6e3ba431ec0ef0481045e1dd8141037208d43478627131e090441180ef022e2a1c359847b07de3bba313cae909172afc0f18a4284830adc147423583720eec0a08241046a250c24589290b3b078c47d448b877604dc23582c30b3a0b44077863c846b0eec11a8eb905920eec4f784790b9a04bc19f848a8b9b36541fbc2af051908d61dd813708d60b0c2ce82d101de0b2411a4241837205041dd824107ee252449488eb11ae11e416980f7089a1c9c09786b51b2a173414843f7877605040dc83f70592256a1fbcec104820fdc161812f1d720b244f786330d961b7435b85cd0522072419f8eae8b9b03bc77443f784820b441fb8d95025e3ae437e844d88f218cc7008db087ef0a440778eb9059227bc774847907ee1aca120c13705863654168829101de191c11a41b984820eec531814114fe173434c8a5b037225ec74782ad001e189a0dcca770d5e04bc22682d10582084c51083810371113609784791b621c9c36486ad08991abe23c8a7705860b1c16882131b621c9c3788e3b0d5b0e04510469984821a3e09b86559b2a363a120c3bb1d65071623a83ed1cc9050601880a5038a050452e80310caa364c173813702660b045548241037e0a3414882ad01de3bb44c9465580621bfa0a0c1c5014a00c40a08d93026e04cc32a82e7058209040df828d05220ab4077868f0d761c642f485c70b922602347c40f1d120fc45404655806202940a08d93026e2954099812f05ce07141608241037e0a3415689730b9238fc5244141838a0294018866d0d1e00c40a088d11aca1c4435a86c90d32248432a89148d3304dc6ca864b12291a3e0e28031014a19b41648031028225542e4868f13d238f436586971b2a04bc35889da8d2f0a440778e048d1f04dc6ca89db052203bc0ca466d8cda27320a0c2f30bba05020e2c0a5077600c4536803107762b043478d9305ce04bc09b8133058220cc55a824107e206fc14682ad133a071454a468f80620eec346c93b0592280232ace890d6203bc0978d950521192e14885ad81de3a22131c29101de098a1d2c3a51ac913ce1f884f3017b072405e43138da616b216fc2df12a102f605e85ea82830abc21340a5814a364c099813705ce0b0412081bf1b1d02f66b88ef2814b029405e814106260b24357892e86271ab44fa416d8dc21ad47798699081d050634780bd814a0eec05e85750626192c0a0812f02da1a34290898503c62582325cea707e2192c0c8865508ee127c36c82c90d86368c46b46559452078c550464b9002078c41d43138caa0504097864b05be14844da81e313bd0b7e4ec89b707de35941a082de817b))))) (q (q (q (ReplayFast.packedGroup 6 0x12cc28044af847614f4162c4af13522614241898d07ea121c23a87750ee2159c4ab85750e220b2c36482c910ca234c0d0844b025e0bd410d82c48aeb359c4c24567890e122411d87750ee2159a257c487091208ec3ba8771095e255c2b3c1a5006202b2290c1c909d912be24387750ee20b2c43284fb0341034611d87750ee20344304860d1c4e09ac29081a109e50656165886481a312bc243823b0eea1dc40ca860b01a216ac2a988d30a420b244ab4521834a0baa0cac48709121dd43b88579032a06840d284f28a2b07bc38e423b8baa26a411d89570bb626842e081470bea14062f387110dc20b244698555095326643548f0312cd08ee17389850baa26a42ed89a1047611d4241898d07ea36e438886c9042f085c225423b834621940cf81a50bb616ec0a387750ee2183c0ca85f50582016c22e82cd11a6364c11d813d01ca0a420cac5771ca1051e236846f095225dc43287e501e214043068147130a17040ca89a88a030b9c23784f390ca0bb6165895685d70bb417580ac899b120c25e42ab831e127a091cbf316c6048c61542a7814e02a42c541fb854e07ec15544299942133465a43bb88520eec5564319805204d4161404d809a0c621c0c3810639139e1a183ff084913562508d20893b01dc24e44cd8bf232ca250cd3b0bf234f21f1c09507c512761908028871f29fc5678ae91486192455f432d865a0e3a245c2a91c1a0a92079c09501e5104e135858e82d310ac0b440a38826028a075c2a901d616fa242c10913dd113607c8028888f025c04c858e888b06441e884a2877711ec54341e583ca0eea209c9c50672275a051ca151412275c4f880a31b710fee35283e987a6355a1ecccff19ce0bfc63d43bb948e11f452943a58cfe208423e8816873b209423b881e86f317842df431b93de11e44fb40e781ce16fa189c3d106250c662e28a9c86270ce469a42e385c63842182c46f0be908d611a828c8127399404982df88060e42159c2d31ad90a7672482c0850f30e458c836b186d03062e983f5070211f406084a10891097e4ab87f3021a277a116c4c71e0508661b4812a83c7170c2e489ae837f04dc231419d833a052c32c4197812e025417c416d863e0d820b1c3dd07be382200dc3a90035045e0d18058818311f40cb401b801e006c0d1825f00b30adc72c401d821a30aa00dc01b003a016475580c1128a23e42e18341022e190449240c18592283c4df85c30682045c32089ea80b3007412f801b0182003c23785f5045a058c0b682c900b2078c0df88fc80b324ac47985c30bd21c44370821900b105b6164816d03c60e94463416d91e605b4466422d801e11bc2fa8163045a078c4e285c31c7a1bcc39484fd0a3626f2116c4c7063627c20b6c5c9068217a438886e10d6a1a72060c01d0036131c06082c9121e0c644774163826e36541618163051903064eb88dd136603044e483810459007612f801b003a15d4143829d02da1b4416488f90566234a0b6c2df07e2078c16488c71aca05b438842df859223cc1a080030a36248a14ec5751d520b2426388ef08262322143c575003a0a1c14e89eb137e255c159c3410c850a762ba801d05be15d40f183a512950a1e4e889b3129a09ee2e4840a84bf003c11bc46f0e3d08460e2828c837f111c73f41b987e20fbc4ec419787ea36820becde7098105062ad819681731b8410840a19b2e329a00dc00f08de006c1ce80b9034602840dc817d154228f45748ab907de0d0423e840d0d661b1c225812f046e26a40a0883a82fb122c00781a308de0acc0df81e306822a1c1f7840d0d721b4c0be8058837f28b4514880112d611f40a041b980360e7434780b88143006c1ce80b914a229fc53b8a210caa04bc09b8a5b014211f41c08d6f0d9a1bb471d82131d1e25ec26a881081733acc05c8eb70df6078c76140b9826e02e40dc86588173003c23780a9090a02e40494163855e196a0a0c3ef0ba6043426a8431025e1b040ad86b51df903ce04c8496817b0bdc09982c2803f17bc612401b801e007c23780bd0346364c173830f02660b0412f8225003617d42ab859f050e121c30740bd817a0e74079890d0b3a250a079c39d1d8202f41ce8eb103c61bda05ec01d073a3ada052c3f107b102861f883f514a100c617a858505810076007846f0906024c05085f4801f00c4052800f003a24b4164844513e50076052800f0062297400e8aa907762b040a08ac30b8624b4164830513e5007601880a50776003c56081411586045c52e400f803a111400e82b3028203cc2468031014a02f41dd83e9087a1a840b1829d189e0de416882990582003c66841638b922a5c5378ab7106a11dc1fa83131acd03ce09b8655003b007407980bd014a00c40df827b0c0e0b2448281111279007600e80bd014a00c407f82911b2a04bc0b143e992e6262c088899e84f72734501811113d106fe07980bd014a00c40df8905022e24f20dfc0a500620b244e68117140503ce00f80f3028211c405e80a5077600c407f82911b2a04bc0df85210f3209ea0dfc0ff052211c43d2827a82c7181c29085a881e705041fe8704817b02941dd803101e603fc147893b05920adc500401989b20062052c0bd014a058c49780ff051e0b2415b89f482c7058c052c3fb014a170c05e81bf14c20fa4347830515550fa605e81bf0d09) (ReplayFast.packedGroup 6 0x19760bf82f88cb70ae414642678a9a099a32ac281062101861f780608b0704945794143824a050a243c5db090e160c3044649859a0b2c470464786520d7200ac0150046040a1b2c09706c9190e07e80f9003109961328df31e1d18ee2ae867282bf176c306415b82ba01040ad4043808e010c0af44138c76104c160464185763a0a1a8c33b06a20e7a31fc4d303be13da31ec0e50279032e02080ca82eb03940ba813c8c6f0ca41b0463387762b3a124c54f043e09220eec0fd03b918b607e82908c1715bc305462b86821392313c5eb0252194438c461387a61c6a156c1d507ed07e619e82ad03f20c2a0eec1dd052118060c0862a8bef2e445c985f916dd17be2d3836d1701173626b84d10a4912c62588c7a8b6b03e4737453f8ab6165227bc55509ed0dee1fa837a8a4316ec07f842505220ccc290404b8202012c148450d83ba0404148449382ea0a3c0728492894b09ac76b430f81ca0c3a229c4530279099e26884f6833312942fa405b8e423a6a013c267078614fc02d83910726009c22a81ef0449059633b82ff02ca0662284c50d0a1116a62ee82f30c1615bc21345a78b4e2ddc1b58d348b4f0d9c1b48b8a8b3f0a3414780470205151e2a9827f0b1d14ce1658856869327244d98533138d037609c82c2813f0b1c0bf82c080e303fc2388070813b01dc03a86788043027c04e807700ea151a008c02100220d2202ac0dd00a9043e03a8eac80ab0154707810e8b3b30542f78c0e8b37171c197459780ea01dc6fc40c9843e001c12480c90109163e0ea82468b17033401f43a5834612ea1cec24f03d50b661d2839d105d07b612c829905b207b21c1c2b7070516260ba8d9281d70a94154818301d604622c2c2e7061515e67388e568aef00546f145758176375a2b5c04101110dbe1b68cf085eb0dbc17a81088acf11e47a945618b8e11dc6cf453387ea3baa28ac55d0a59141633586610395140602088e8884b11c421244cd87720d8a25fc5b5086512ce25c80d3097506f60de859a8333066432e868289632d8c0928c2a895f2d640928c20891311b42fa40b3805602ca06ac5a701aa0f9222fc09501520f921dbc3b70a65004e00980250691112645387c1032221d2218c11d023602540098d82885f10bc4fc87f7031a21f2217c42f1156062c417442f8322063c3e4440d88ce120c22f430389020c0c22e43f987de396c207435586aa10521d5c38d08b90cd619a8596874f0adc74143a182ae37cc7454373855a0a3a19ec2ad05190cd606183a70cf9085610a852a8437088410d800e861f053c09e42f58d6a1a8a176ccbf053233fa175c0b107f1094e2dd81371c82399211cc1e70a09085e6168f3716c906fe2cb81bd9d4a179a0cac6e10de23a2c33981c90426091a0a3c5bf082e0a42083c54f1c95034623581be815b11a473c407b816201ea029c0531e79018e0688063020e263405689a9032a21942378f0d08ea26142e383f5037a25dc71e86cb089604bc0a341bd81a2018c083898d032a2194786898507ea11bc23a80ad1352042c365844b025e03fc0ad419581a2018c083898d015a26a43f282cb059a255c46982e70582261418785c7047217d40de846d12ed051e0ad80ef00c30184207410b8b8e38f2083c467099902b603180ad086e25dc4c283ef028e1b040688107097a11d46da810a820f041c4ab80ad0baa129429e410780c602b421b8977130a0fbc0a386a30fca03440ca84bd0912047416485f511a607bc2aa89a712ce0d141e983391872321c0928374819f01246cc8102815b018c3f280d1098212fc233846d08de11d44c6897710ca26141fa80f1081e1acc363844b025e364c176406392ce018c2d080ac80c702b44c2806307960f9404b8589134e1564067851d1351033e2ca8ea51acd02b606780630eea1dc41ef80ad095612c430782eb0a2a255a056c98501a21f9429189a90b8e02b424484bb08ce11b4237898d12ee06f443240ad8ee21dd406887e500c6261429189a90b8e0f7c1e5811d015a0bd4307868908ea120c4d08363131a0d641fa8c91188610bc09286c50d4a0dca067c1070fca0d4c244811d0956018c068810b09f226141f2836306b2033c6488b81024a310a085c51d1341041e4d3898500c60f2c3f285f70ee61dbc4d485c70bca1c4438b870f0d92187435f85950b36094c083860908ea120c4c683f5085e10c422483ab0216085c2b586930c7e02bc1f242178d7e36d2083c9a9130a171c2f287110d92041c23a84830c0a26341fa8216820f183c2ed89a1134e0f2c4d489850b8e179438b861d0b361a9438886b5081a355c19d899905ce255c137834f11a5018e1e587e501a21dcc3b783a1090e0ef41ee83b7077218241a98f13134e26142dd85c1135226841ac85e50e221c5c38786b50d4a187435f840d1aae0dcc2ca845d067a0cd40318561131a0fd4219810b020e049431b8c770c2607fc0dd8c64881b119c236898d0c3e25da0cac46f03290b16327896684770e5464a41478d6a103419c896681a31dd43b8823b058a1824306817904d603440698dfc81a312bc4d4823b058a183430480d1134e26140a38501078e160c4d083590966342a280c26b0a3a16220a3c4af1352051c16285ef097112ce1e98966895f08ec162860d0c1209ac2578957028e1dd43b882ed10ca17d40d085831342)) (q (ReplayFast.packedGroup 6 0x18ac1464401949a0434406415f85ee161c0af43f587ea271a108c2b708020ffc108440d912a0b2c4e9437f86fe273a0f1c1e30bd21c4435a8a4f1c0a103c54283ed026e10342bf473193fe29ac5498d6705921c4449c872f8d6a075432546d98db20b2c24f41c783e6071a094c1910251127e4ed8e89139904a624f812908ea04340468a490e5b3ba4540472594ba192c545471d91020b2c4dd4093890e024a16fc48705bd1c6e15b81a28e2700641fe41c7843a071a259c4b30d51034e2ed80d28db3223c74488988b131b644ee44b3843a12ca10dcee91d122a22099c2c3058204cc10d80ec827304e423145858b0e1962186c30d0b0a162470543498692274222ec5c508b916be27385ae8dab197442882c910e9197616586d4874b03fc1d245b9851a0744226828e89cf0b2c27345af90fa0b34476416185960b24420884d10920b4c0b044e78592216214ec28d053a19746ca429d853a0a3222ec5c70b92260a211c4670b7211720e9c47101fe139c72784230802074a079c0f30979078e2d781e28e171f5c16687be8e0f0adc21f81a285cb029c172829c8e0b193c4b146fd8c6a24820e2c1c505211bee16488d08a770ce451b41fb81d207ea22ec5bd090614ec22e46f781ce040a377c6a908411456378851483bf15540ef46ed889a0fca175c4b105b20baa224c1db07ed0bae5e38b91189e0bac62e418f8892062c0c78828824f2d8c5f9812718f51b1636286df85960b2442746dd94060b2c45946d98596226a36ac2cd11c91b4e5478e8914cd1b4614f82a88d9f1aa42df4653812a194a1fec3fd0b7d0a7e14f813102311b0608086c08d9b162c18846c7892e3c32362c873059a238a361c8af059627fa360c0fb0051034e23380d2834b069432a463b8e1e35a438886f10c763a5473e46a19b1e0adc315c1d91b2a0a3c305c0e5020512ee25d8d148aff04dc131808d030a19622b4c38d0a810ede038862a874b18ac21141a3834615a41db83a48afb15f42bf80ec88b715bc2a5860b1c2a16e422d82c286570cac23886a08d7b07bc0074027804e0372358c6a908451abe13b827d01d91ab67158244834f026405481a6847708ec0928b7717160e545c4423b991208ec64945ff989630ec1ca8c488b8712bc638440988120ec2259c1f31c0d0e8e2de84b28137026c05383a2892705fc2ff4015802a0a4206ec2e7056e124c2c2830d01ba0a040d440278926120c013449385ce0b0c15b84930619000600085c28cf7000433d440580021012315c0010c550ede00083b684f3000413c463f800218fa00cc0010031190e000864280b7000402d44d38002134a18cc00106311276000849c85c7000417141638002058a0e2c0010389068600081a08053000401446a98002358a345c2050b5518e6237800d1cee006a049c48301251186087848300850f06077868e877b11dc1de42df8906103416f846087470004054845f144d02c6233848301a602c42dd8072845f0e8c117432d8b760cb41e08e248c1314d42fa404388d6000409b80431cca03f42e1425584aa103a1d5c001080a0eac0144043852204dc0218e6b0c7114f62df84df8002137a069c00109061a2c069845d89061822046c1dd01190846000821088b7116c2a040278a7a16ec173815f0c1e0b046c98467004e1172046c001011a399410e8404889b000407e844c89d313a42f246a782060a3a351c36919850506265814083bf077c12546a19cee003a34ecb1f05322dba34dc369191d05ce19f84c502e51a6607f84248d2f158c0b346938ab6195a347c1d505211a260ea8e4e8d0b062c21541bf8b8a156c0df4683866602b2310c6b9098a1882176c2ed185519fe5898369182519f623684b88b87101411182c68a57156c295859488af03c474441e583ca275a1e0c45707820cb20b4c5c70b8501ae035816887eb0fd44e4467b8b7e10162028403005112ee68d859319cd05ee260817b0971034e30684bb01a612e2114c5e70e221bc40df82290a5919e63708e8a80670cec01943df87be16aa322ca1d067e28ca1f3c09507cd14ae1ca852a8c5f36e4721861080d3119c240846080cb01a4032462b87fe10040e28e4e8c030d0418b862a8bdf131478144b38c8e144a155c4b3034e12ea07bc2ab01ed0ad615a89f51152062c415453b8a7611722e1c5c90b8626221adc4c714690c0e1dd8abe83ef11a41ad40d381a607da039c4670605006e271801a80bb01cc02e404d8bc601321d8c4691ca505d60a5817482d30ec40b445b78b8e0e5a0c0c0b50c5d01760c0805c809b170c02645a7818e388a22dc45b0c01114e0c080e502a2114a089c5a7022634b22bccf491a150ad615a818d032221da15ac2b50fe512961a085788337066c6dd432b8aa60caa155ce87055510ae0868626877b380c6b341e782f6385a0b9c1e702e50ede23785b71ccd0e661998398874b11bc1d2435b815a0edc72941f7877a12920f3c25509c905c62628502822717bc6a240b189660f9425c406d83ee357c160406980d22b8c2b18ae680d315742af8ae080cb2b94575855b15d1013e63f8c2f024a2d9a005c0b10056019431186450d3601a40278171076201b42158dd30016044c0f3835a8a0b06cc11980350a0919d623581370c7102e62ae80b91e1d19ce36f85948cdf088c0e34269826e10620fbc26903ed) (q (ReplayFast.packedGroup 6 0x16dc27e84bf086a156446082d10935075e077842a836f024c002c1b70a3e06dc13f8553044e00e422e85e50e221b842f181d50a8e357c125806703ae13cc0d5844103ca07b4002807b045a0b2c4a5400598c231c46338b35049e0414002852683db166c43141e5836e075413f85e309e600e42a38d5f03ae084c22e85e503ca132c2a9824b0bca1c44378852d0ab216ac065829083cb154c38786bf0e221b847a381e5059627ec11689bc83cb229c44d87c10cce228a0ebc5530496019c2c8822709e606ac22082b518c231c46338b35049e041405d8270836f06dc0eb81d31cde107c1a741d39e0a14340cd41b7807205862f18524829b266c4cb89990282260203dc16105ba05344f940439df2010a038c07103a500ae015807a8193153c064416f82de07b20cdcf010c7d05062e8814082c321cc3df81911149057e1e98d6081bf037c5b1412b840a37ba031c8ff119200743e7405f9bea0a3a01cc039005a0adc2f1828f00be003c07f870680bf00b401c86a1056e0a3c1468d9505ca18f4234851b1b821c7a01cc3a7005b00e4031800f005a018c01c800f04f6017c097815d0256057a0aec7bb059a1f2a097c85b059a2312095c03900c6003c049827b00be16942f287110dc23bcc0e4829101de3c3c1998129011a1c3c35f85e30cce10ac0c6886f088202b2094c64910e1023646f82cd10d9017e08782c90596210442687b9109217240c8816105420ef427384751096176c23487348073075414880ef021e0ab428b822700c617ac388870f0dc21ad436486f1025e04fc344864300be169424f82a9059e3c3c77984c70cca00e40e581b5036e38ec30c837707da03442df81b90692176c0f2405f855a04bc34481d50bd61c6436d86510e221ad414880ef0a2e018c02f808d1d12202452e819b12e502360878819151604a44c0405f83aa0a44087812f0c86071c03185e3055a1a2421e81dd051a17ac38c86db0e221ad43708df501de05742e38e89065e3c3c02f89710fc20644150828508ea02344b7405f8bd61c4435a8e890e1e35a4364805f100e114440985db0cf620142b08d5d072a1fe202fc5eb0e321944086842b02560c0402f820b095d0cbe5308977033620320aec12f0d1217ac388806302ba07542f587110dc23c3c148868901de3c2c2f587190db6194452388030322128c1b6812c82bb3c2c526412f83aa17ac38886b5052203bc156851700c604bc36c815d065e3a2443589cb129a1fac0c6842a865f3c2c4e342a993a23a244ef415d8d6a0b2c0ae8e89111a217c3de819b832210aa0aec2cb1e16222a097c1d5021e145c031850d1e0a12cc00c85bf0bb604bc154815d13e621cc4ed87ef03361b72154c9f510ee283c3f989df033711ec0cd412f821e075428684b31e0a00642df85db0bd61c3c6b482ad0a2e018c165812f02ba2294431889908a21b720aec10f03aa14342598f05003216fc2e0832f06660a342f1851b041e14441f08441022504be432889d117e1144454406384f6018c0ae802d00360aa41bd85a50bca1c4435a86c90a2e26ec4e6849f01de0a440ec8d950cea04bc31a860686f7018c13d815d005a006c15482c90a2e042e00d890511ee234448a8d6502161c4436586b51d1203bc14881d91b2a19d409786fc85530aa428b89fc85530b2428b8936805b09ec049815f018200b42d284a5053f2374166886a805b138c16482cb109200b41da884684f7177c0fa82af054a0aa40f1c2f1053d05761d48063018205740afc5170d890576031809302ba1694205415d80c6024c16482cb04f62102060c0c110d20b3446d40c185920b2c42240938126239c166887681270b24165885280c70ab40ea810f052203bc1cf851b0182176c243803102be03b413e80630c8611bc0d0807f0b7e024c0ae8eff07da04bc15f860d08ea17ac388870f0d6a1b2435f840f089629141f588051b4225ba031c1d50522146c060839f01de0ab428b85eb0e221b8435a86d900c608b4785814990fe0b2c4d9406380c6172420682cb137e12944e840c183aa0ab41cf829101de145c0a4810f0afe05a42f387110d6a16cc0f180c104360fe439640c1943620245378a4912e6030452a41e3821e15fc0b485e70e221ad4313863b03c63a241bd8a588c4f05a42f387110d6a1b8410d822d144516ce38886b50e7216cc10d83f9094a28922d9ca79149a0dec52b440d910a12944494149855a07540b485e70e220a4407781490e623c2c206439f83aa0a4408785171e0a04042598019038e16fc36785c1073e13ce2a98488873f075414880ff01de0ab42f387110dc205241cf84f3045a1b0a279c9c10596221a1cfc8bb0596282a0a4c5e70e1e1a1c38b861d0e221aac3708149073e1c7477d855d0db90e7e2f3863b065e0cec44482cb138905261cf814909e50e7e45682cb13f905262d987f3137e097c43b83d306760e7c0a486268b670b2c44287c3117e227478182d30b6636aa39ccad915220dec55841659a4233c40b28c88879f027c1e74251986a305c6108c1b163e09440d9873902091cee69a8cf10b2634f21a6c04906991ce600281ea8d9f176c367459b90c2219442e833b0b351b3e00c86ce8d6307440ec828b0d611cde0ec80490525034e2ed80d3090610fc087846d0e6b012c1fe813b00310e9603883a4897f043425f8daa8c57) (ReplayFast.packedGroup 6 0x26146b387110d6a0b144bb405780a601bc30a806f005a117402985e50e1e1afc0028eab01021c241f7845d0bca1c64328870f0d7e1c4435a8457021a015c1ac817701de07b445a4081805a097c502835900ad01be03781db005a117402985e50e221ad400285550176023c4ef829101de3ba45418f2b0101023e0028053005a11742f2806f03b6155405d87110d6a178c21f808f0c9e1ff2047c3ef044e179438786bf021a015c08e820b041e07fc0eb8b1f182e308460d824f0376041432f8ddb011d02ee40689d1149a0a44077832f0856062c182889281030b2c44e406f800a014c016845d0bca1c44370806f010202ec049801b094d02ee2f287110d6a1fcc4ef89fd08ae006c43b408194d220344e88a4d14e23a2c0e4801b0522224c077868480df00b4029800500de020454c8a91067e000a040c00500a600b4037845d0bca1cbc388406f88ba179438786bf0d0e1c5c3728a69101a2934538840106b205c425f84350ab217e416884750c1e29e2029c0050186014c016845d0bca1c4435a808103b602ec28f81e500dd02ee040802d08ba179438b86e50e221bc435a8053000a155428f806f0216261c05d89828217193c4b2864f028225a205dc1bf0c2209b4109858e810300b422e85e50e22014c00286b50dc202047888705130102064b9822d12bd01be4b68975035e25e2029c0c30176014c016806f03b602046b287190ca21c5c30e86e50e221ad42e482c90c96246c48b87d10522132c0df855b0a7e03bc180850306d604b2040c0c3059602ec029802d00de02046b287110d6a3c842aa81db0416091c109864b113e18bc2c440818b92076c790820b0b6a077c040819b066605140d6406f805a0584029c51f00a602ec06185c900de0eb436f406f8216014e05d80c31aca172428f80530e221ad416583ad1132193c38e405383aa09fc00285e3087e154c1258067001a00b428f85471abe084c05d80c31aca1c6436d87110de21ad42e483ad0e4a0534265852d0a6215641d7806f02920c040c881890326326c5ac8053196d052625183cb0b5502ee0618d650e2e187438886f10dc2172400285e3087e00b40a481cd036a043408e8207041e082c0ff85250176242c1648219120d02ee11385550b1e084c05d81d79d32377416140bb982e308460d8b1f0366093c08280bb0cbe198c6ed868103d618bc13a4149818600140a48127029214640a4810b81860014164810a829300b40618d650e221b8400281d50a3e075c1658149112217bc44741d78aa60c146b287190db61c4435a81d71012286c222872483af359438886e1045a0a4450b87f903ae286210cc4cb0d26156c1cb88fe83cb0b2414885ad119507365278a4b09961a4c31781bf11fe084c136858f142e15542958f0f149106d6405880f09961a4c31781bf0f9e084c136858f0ff215542958f0f1011053636983c1001d049e16582c9108d030e2d280050bca1c4435a80c3129a253c327894a818700b400285e30b4a1794388843f0e2e187437286e1024e271c4ee8f110996276c0ed851f13c214fc2ad80c30a06327c1b5820f167d049e00285a50bca1c3c35f87170dca049c3f587f107de132c12b83590a0e0a5c02b4127800a16942f2870f0e22178c21f87190ca21afc38b86e50d6a043408e8207024e05341f78057028a05de10c8410829b273c0a089d2824f147c08685e50e1e1afc34387110dc2049c02b83591e2227ea093c10d139a273c2638359072e12fc21a85590ac60b4423a860f13ad047608e84310039030e265814d0c5e156c0df853f036a08a406182730486073208ec01d023a37d40bb812683c30b2c164884083af06440eb41b7876e1a620afc2cb05921ee20a6c4cb0aca08e2002c15f000a00e422e85e50e2e1b9438886e10bc60edc07f8617084a0ccc0f081e51e1e25540a681b70df5079638886e1095107864cb8f0f1341057e002803908ba057c0f285e50e1e1afc34387110dc20edc07f8617084a0ccc78787ef13f6276c08684cb06b20e5c21a84bf0ab2158c23a82d10c1e280a0afc26104e2057c002803908ba179438886e1076e03fc30b8425066605b478785a306b2004c08d81e1021a02dc613427184c2057c002803908ba179438886e1076e03fc30b842506663c3c766426182be001401c83b701fe109419981ed0c2e000c25341ed80360a440ed8ad083cb11742f2870f0d7e1a1c3f9825f13be28141ac84bf086610d416885b108ea0e5c2ac85f90c1e283a0dbc471076e03fc279826082bf1a24002c00502be0a840af800510820b2442d415f84e2001401c845d036e057c165851f0551057e01c845d03ca178c22085e50e1e1afc38b86a502be21c443a886d0f7621a433382851ab5057e0db8271000a00e422e85e50e2e057c0f6851f0dd507960db8271000a0794165846d0072117427782a98bca1c5c372865d011a050437541e5800a024c01c845d0bca1c3c35f868703ca21d443687bb09960d641cb810d097e10d42ac856305a211d4307887c83cb0014138809308da00e422e85e502be13bc2f281e50e2d057e38b861d10a2147c45b815f11050a86165812e850b1a0c4374271800a00e40db86c508ba179438886e1045a03020f2c1ed03ca1f120f6c61d0dca156c0a086571091079626585e50e1e1afc3438d690e221bc444f8359021a)))) (q (q (ReplayFast.packedGroup 6 0x1af202cc011056e01640aa828e80230adc0084091847617fa037ca9b03d6093c67d406b87fe1b04148402796d60d9c5b6401180de00440d88281019a0c42008c06f004e00442a58e7700b20a0c1c184891e8e1be414681791b1a1c542478091018e07441ab81af0a46146c0fe8ed3004a110408c813d00d6048c20f811280bf03a4151401180220a3202ac48d00a60b646a8401182e201bc013801102c2076c06f810f03a206bc18f83210422149402f820503fa1734284854906160afc02a83108023196c0b88737077e01bc0138013002208442bb849d0a3a05b40fe820501e208e4185805f02c20a3c20f85f5033e0694171807302ea0b1c29a805580aa03820dfc36b178501566bf8cbf1a3230ac6868d1b1a26015462b419f87c20382029c053105a0f4c3fd4171851a009c0b885cd00de076c0ec81d10a4a043c0d78211004a067c74083e1036b075c089419f80de07440ec810f035e00941088205004e110423685f5034a0c441478e1f033e0eac31e81d7066214e41634171851a01bc013851d03b20744102810f0d5208e40d784dd036a3a046c68170836b17b42df4027851a01bc013846d037e078408781d1070606bc0da85230a36379c101867d0e4218142f0420380de05840dac1bf03c20e0c037810f0422009c740851b086e06d417385e0836b01bc01381bf00b2043c1088e8103a212dc0d7832901b900e614381b5007107860df82e1070506fe0378027074e076c0d4c46d0e3d056e6e18948829b2074411847d107d037e29281fd03c1009e013828c8073166458d402780de009c02c838301be00e42208d8d0e2a05e40d4809103a206bc18f80e081bf009c02c80390882363438a851b037100e62918027804e037c0ed8524804f00e401340df81be01ba029c3d107ae1ffa013c2fb00a6009a037c2b7051a01bc15b82030d9901be15b806f029a056c2a5805907060a340bc81db03b208640df825d0b56146c769811282b70adc14682b703b6076412e82b7048e0764136815b04c2044a136c25706c1098621f85ed0c6e0adc06e415b83b6056c0a682b7062212dc123825f899a024a0adc247029a056c11c8524848f0adc1468517056e0764123825d8696095e01286a6848f091c0ec851d087e01bc15b811309ae144437b828e848f145c28e843f056e091c0d2834507ca0ee40494247829a0adc0ad8310829b0adc0a640b5868a070a02ac4ff00a901ae0fc824704ae2cac5c08af316b22c7c5c880b5049e01aa12bc36b1a19091e67c8b8b1896351462d8d51049e116403542439ab2290453d83131599038668680e116c501de2a1854500ee137a11cc2b9062108b66c2829284532cfc657836b195508666bd8878841b0dbc67c4201969233141b68cce83db07b45a441f9969233341b58cce8383338c670836916a106ee0dd81c0802f009400b810283db33141b48ccc83cf043c33d41e586ba044a0f0c5df054a0ba42ef86d083bb24340c3893a83af14440e6c3291b16191a0e0cb4716860d9c5a241bf9c4210ea0ddc1bb06da0dac66041bb8d46332a0b8c17103730d8c08941b586da186a029c06f01be0adc029412f8a5e097409741b1807e360c080829282ef1574339405380a611b42fa83a71c9a155a0b0c41d051d03762bc81611e322d82029c0dd056e110402984f9036234340bb8b6300ce0824100820d176e327c65f8ce7036614141ce41b19b12143c2888d131a3614a466c8075036208442df417786d605da071c3e10225037e071843701bd038e15c81b50cb617c42eb820916c6038c0bb836b02da34320dac3a7077e0ae4147841b0e3d06c626c84db035f1b04147419b9c263b4c1a9419386b20f4c0c4c33905e9024e0498d04830f0cfc18b8f1082ef0f8468a41719dc2386c188416197aa0d9c5ae4047851a0a3c02381b080a7019402940e39a0a070c10484cd01272d8c1b48d0c804f024c01388bd074e0b344a1402781c603c415c8a9f1176009c5638839031a017c4d3810d0b3a363470d8c2907a228ea071c0270572038c32d8d810be2175c0048205062212ec0adcd8d1c3503c62ec833d057207e417481fd0da1038e07182b9004e0c32071c3a7077e17b415c806f004e043c146828f1b2a0b9420b80fb020204f42df81c100320c5410283b103ce0c42037c3a70d41009e15c80270cb617c42eb828f00de037e15c85f10b76196c2368e810bea13d41d3855680df011c081802506c234341df82090696037a013c43701c6009c4d3883914ea2a7c03783ef0ba6043420786b30d7e10cc1ac851d15bd009e15c843701c6017c1df8345004e25dc2008a69143e0cec6124027804e147400483bf057210dc071805f02b6061c25b8161113a2a8c4c2881b15222a6407885cf0abe0cfc78584c51a2e0d543748dc482c305340b08171021a20c40b9883682e326640b989a082c330bc61485931839056e15c8311029b081414640e385720cf41b985d90b3e038c34a4093812628320a4c4c50c01024e320809280d304dc23780d100d210140d0815a828b274c4e0861f13d904d64d98109136d02ee18c80bb005104be2ae8efa825b06e41fa411d858e027c31e410b88e20e92061c191120502ee09a84930cb1023e0f0812e8103232477488cc80df20e407888ba80af16d40ee82910732066a029c0091a350016002805300ae) (q (ReplayFast.packedGroup 6 0x946fa8011016a067408785b908de12640df800b007a02cc0cb81a301360f94363400b804a0a3c07c828d03b2043c26f85b9037e03c40e8806d1bea004405a819d01de076c3b6846f05a20b0c160814f00b20c14071803d0a720814027800b1c26133425e400b868a0cc42dd85f10236070406e8b4105fe12ac63e80f3165a31dc0058b9e82371fbc3f587e902921fc2027c0b5004a11bc147803d1bea00440ce84b10eda0a340ed834501e2074407c81d9040a17b40e680dd0956085c02785f90296046c17f81c082372cb408d8c748297279450189d702e62822079c67f1821016614681db01e2149201ec03d00b2045407940b3827e0b0c0a780b281e3009414780f9051a07640e88e4d0eda14740088205041207f421f814b032e068c07883e5034d02ce5ad8c73184602cc5d840b5804a043c2dc8e83001e137405a81510a961504193851b0a4617820dfc13708d6100c1c6846282a30094147828d03b61db40088205041207f40a8851d068a0f8421d814b0372068e05582bc82a30a341048025051e03e40ec81db03a21db40a88524829737d4161814b0962068a099c66d1dd2181a06bc10f058604cc0a7814b01ad05460eb834507c2110c08940e385860b040a88608816b02d429180110a3a038c6ef826b0579038e012876d016a148c1f0828d03b60d1428e81bf0412043c09983c701b902d6012876d08860a340ed810f0b72082407185a10169038e292850f0a120c8c07141c383b6099a0dfc097013216320dac1ad024d06c62fe85fb089e0c6c23c825b132906be2768e8b068219120d3c2090369069616588c282fb05f45368339067e28d20bec33b067e28820adc15b0b5e3adc166823e8277119c09d41758d8a03041178127824e0a7a098c2d10d8a16bc37583a10da903de0c6818b13ed00862de80210d51038626f856d06f103565728ac5134622e407b8a06812704c408f4025804a08241464083935a04345524025804a0044146828f1d0607440ec80830126148c06a810301ca196416180950152161c0bc8e8c81ab17c42dd828f1bea043c23686c108420c7c02984b1034e1a440704093851e0a340ec8025010610dc08180e51d060b1c6ca851d002e0d840ed834d0bda039c29b8d4f01b9020e147828d03b2076c008808301aa040c00b834d01ca1964054835d012503560418e83004a004423680d51cee0a741b2817c81ab0a3c07d810f051a0744012846d01060764354842100b617041998df503b60724741801102ea03540d383650d2207f40bd82f902c23af417687e281ab1704199846d0982117c09e8409090203541f2819702c23af41ec87ee82ff20ec41e88330fce099441f4175851a076408781d10d52020c14786c103b63a0c00880fb004a11b4210805b063e0ccc6fa84b1034e1a4425883651afa170423681c903fa05ec17c817501d20bb446b895b04de26b20bacebd0d89020e21f828f083a0094236828d03b207447418011010639dc6ca817505b6146c25e8e1301b9020e0d8828f083a0094087828d03a21b040d78011032e0a3c20e81a501060374163817f1c5e0be20bac28f01f611b40878365095a05d41d5829c83630b04147841d004a0a3408781d10d82020c0d7c4ab01ba384c288832881070a3c20e80fb021e0a340e886c108da07647418011034a037422f813d07620e241d5808307c90696147810f051a074436083290a2217820afcd2716de0dac692411b86d231da012c10f1d0600943158011004a06ac08d828f053a37d404b81b102be067e258805282bf148c220415d8b961a5a08dc02500220a34147829d03b603ec053813d007f155c7a340259d06046c291811b004a0a340ed81d903a2097400883e102ba147412b802906c20a3c0728659012a00fc089415d804a10ea08dc28d03b2076c0e8802504ba004412b8029051e03942218659012a02a41f1803f03c9045e08a809280a7057c0ae4025804a148c14681d903a206bc26e86a90b7e146c2f04025851a07440ec81af09ba00943548011051e16fc029803d012a194c09e84690755014e012811b09ba1aa40d5819f08d20e3409c83ab08ea194c24a83c501560cc417c8289022e12c402985d700da068e1ec82ed0fbd014e0d583d900a61fb43fb83cd0fe9067e012811b035604f41f381a3033e17b402a41a3804a046c22084b100a9067e2f684b0830b27fc1e989ba827b04f432c417196de0da4692416d87c203720b0c7c7059a1f720a1ca6b1dd22aca052c3bb0c660c0c23b8aa680c711740318dbf07de0294488403d807e360c01e829282570cec19f88ee824706fc5e24119841a2d62028cceb184232dc2e18050822f10740674027822e009c1b4836d1a45045e68f8b6906d6347202cc58b0459004612082b700b2004407e8d850caa360a04dc18501350166008811700b20ae4095865a80b3004408b82b900b21db421d411780b2004415b876d087d03366258ea1163d01c60ee894280b3004415b81a3019a1cdc02c83e101e201c427884f51b320d1c19e829302360c7c08b813f05f608a40298b8b189600bc0a18e911929045e066801100e20cf46cc811b05263a4425840f1818e0e941a240e996b233e41b58cf681bf2e6c2c18ba2819b0adc0e180110e360f8402cc0590a46004408b8440818f11c41a2405980b239dc00882b70346) (ReplayFast.packedGroup 6 0x2c15d80a31d760394164801100160aec00c8517038600940ed829109a202cc05180e501d224fc46b83710e56187477d88fa81d3157c76540e58022002c15d80190a2e070c0ed80250522134405980a30a9a281c475855f01ca010c30b89ef13aa08ac4e186130d710396166887a8147012431485e70e2e187407280a301d2127406285590cae3bec47e40e981f2139a051c0490b2e03a40148343002e06fc05140e981f216ba072c6290bce1c3c6b487170c3a0394074865704b63bec46340e58bce1c4435a80490666165c0748d6d05a20b0c07280290686005c0df84e9026903a602485590abe031424e80f90da9025e0ea829100220f3c163809704ee09140a78e2a81bf13f40ab81e90de20b5c16a8701066a14fa06ec10f0016004414580fd01f2113426f80b2808704dc2c2804281b319b430381110dfd02e61a08a2a804b00440ea821f004a001a059c66f044607c41e740ad8bce1c4436286790da9027674c865903060b0a04dc58708a61962037c4db038d0176002842c80ab39241e74051800a1a32027c3b1027900f6087844d005f135c017403990f60b34475403581ba225a00cc00b0576006429240278bc21c82012c277079d0066005820f004a00640058207052203fc1a24025804a0754148800b00aa0064012802703aa082c0ff8011000a0aec07c80fd036e13e40878df5033a15fc32181c7087e075c08983cb0166117c161830f007a07b404d80b8804b00640128011000a002c15d801b0d19009601280b70015009601a801900160a2c00882bb036e015410581ff01f203f426b810f1bea0674337844d03ae10fc01c817d016623a40858024807307b40df8df5079603bc26b84f90bd61c4435a80390a120cc41c585010166117c1f28497015e013c10d86f4809f00f412c85f7094210a407880ad0cd100e60df80ef09ae0fb42dd85130ab200e46b682d101c500e62f587170c3a1c4435a859514fa00e40a140358032002c14581b7057607fc01a4039867e18c201ac0f901fa135c33781d7087e044a019c0ab03460e6a017c1f30cdd009e08784d703aa001c083821f04fa027c2be40198016081c148800b00aa00bc00882bb0416081c0ff843f1bea105c20e80fb0202043c2848019028e17042888033000a06a40e380a506620ddc01382d105860b0407a821300720f2c25b803501e60174028806f0bf2013a037cc3d16420da4622405d987e311c1b48b22806b001401a808300ba01bc24885f9025e0d6c10a4083810620f202ec83b025e200201cc1bb00720a6401a89a9135a04bc4b54027800a37d401380b30582084c02e8c31162e0da46194027800a37d401c802700ba065c10986ac81130b2c433405d806a0174041816b13520434550405d907601440b38832809f230c0c58a148067002c07d82bb0022001c33780a506620ddc1c6813d0b0e117c01986eb0d8a03040ad833b07a634da01acaa701b220fa019c5eb0e221aac37586c500660302017c00b040e0a44008800b05760154105820703fe01740808f0508da043c00c802f0aee19bc04e402f805e0404782810f003237d423684f900d6013c0eb85090b7e0ccc2e08089006a0f2c22f80b3027a07dc23a8d790aae089c0bf825100df020c0378aa701b304344d8406f8e4615742484045859622f201ac03503f208a407480450b4e388c0d9806f044e065c3358dfb02be198434081050cee2cd2044c46d000e022401a845f055603640b080cd00e7037c7a282330b85014641d883d0aba20fa017c1011e0a043c00c8df508da13e40028169000e19bc035804f03ae14241998045006a0f2c22f80b3027a0aac03980d907ca02bc2f387170d4a1c44370837500a200bc06f8f45046609440928c8318ce026e12c80f0805f1c2c75e84e50aea00bc26486230c4a376c330806f039608cc5d3405d80b213e46fa809b02fa017408c80cb016600946628cf116ee329c61d8bbf02de0b2c015411982fa016410081190226093c285850f0a220c1c37b80411a6a329c5df873b030234ca02ecdf5002e001c02e80cb016635dc01e810b998a028461d829911ad02e641d883d106620fc05a80b881e33d1406f85c3036614140f540dd85962752066c857059623aa05ac833067e204204dc09b000902ce0cb81a307c902b634e829906d2310a02ec4d70226143c28885bf1b1215242a082210be605ec25c84c100ba196202ac00b05761494005820f00a9029608786c103890276005810f0d620a447828011009e07cc21080ad0b7604f405482a70745015600581ff040e082c00882bb07c2015422183450226142c287851100da001404e82910cde0ca4226809b800e05d2036c24302fa34d202ac00b05760154220810a80ab015400582071e0a0f840ff820b09f20aec008810f0522143425980190a1211042df8511022600d420f8e2b0bea025c11e83ce80ab002c10381ff0416004415d8e4f1e0a0f840d5806d000a155c7a382911bea04f42c385f50882029420f80cd192e2e44092805480db3c141f084f909ae043c148810108820224337806b03ae142401ac22901d207e40d9806f0cd6198403680351c3901b60918af280b3005c1a6404f82021bba01ec1711a41009621f8d208017009405a800b08de39dc0f782350eda148c6f3843f0981002e1468025016a076c7418237051e))) (q (ReplayFast.packedGroup 6 0x16940968dbf0e1a1fac00e89c6802b02dc008800d0012043c07e80f909be000407f80ef002a0b242f587110d6a020400c80230856018406140238ce23ba447f40198fa63ba43e740158012043c07e80f909be000407f80ef002217ac388870f0d6a1afc096840f0e1a1fac4e589c90cce271a000c253026e00042df400d8022043c00486c5011e1724006828d051e07240e881d901de006416482cb1ae602b426185db01ce00544244019851e0a340ec81d103921724008810f01de1b146b980ad0986176c073808d002b1b3c0308126801b004404785c90dd6179c02987190db6003416482cb0aa22132006c01100121bac04785c9040e0a442f387190db6014c087812902ea03ec080800d031a210c00a8231015a00bc3674015837a0f54060400d85361baa004c0090a3e002c15d8019002a00940088005021e008c2bf81d5001209fc006855304960a440a782c305a200dc32c80a907261a240a980ef0a8e084c04e8443068a0e3c03383e3008605740c38a72808720ec0488a3c806f2b5c51a8ad315ba0e0455a4023802a075414880090aa609fc1258041004a00640118085088e0f7a011c01503aa0a44004855304fe092c020807900220094002800b057603cc00c810f00463c143608085019600dc04a813d00ca017402183b108ea124406a804f159e290c1e88350809f0ecc2b181950e4d010e0d5800506ee0c84045842f056a027c0c782fd0639008e00a81d5052200242a9827f0496010407980250032002c15d8017020613842f080e6802b002428f8009002a008c007801100160aec31c80508047005400c80110016043c00482bb0a96010c182802308e2393c07f81b7039207440ec80bb06660c9439083210b8215042ac804f0d1a015436b8727036220fc50a8acf088a290a02ac6e109d61314765404f8bd21c4437084ed0bd21c6436d870f1ad20154027860680ab28dc5618835088a280a027c5670dfd008e011800b0576004400c8eb30d1a0cfc06d84150c423b2a019c5e90e221ad41bf81ad1dd202e2011c011002a00242a58305003218a42f487110086008c2ac80330c5217a438886b50cda181c06c853b021100ce3708f0b06fe1bd438685ef056626ca011c0150016081c004854b0032002c08782bb052218b407c80dd09be15042f08326802b0064004801100ae005428f8072802b104c05580a900660f0c1e480550046013c00a407b8bd21c44370809680e7002c0398057040e00440048573079e088c087800b05760a44782806b02020382039c00b057600640088207052203bc01c8629014a1b1202bc00b0576004400480190a3e082c103820f00ae0222032ce751c260ec202cc41900ca18f202bc29101de02742a580731cee12242d5856b096a016416d86c500ae18a405240738522043c2f080a700e63c1408084df07f901ce2b585e10c6e11040d5854b013a0164051807b085e044c6f383e30136196422a854500a60afc039812b09a9029e2f0863708820a44087811d0446029c782810100d614f2053c05908e6379c08940a5836a0cfc09340a3966a32441b48c88813f1fd407b887a812f1b542f780c08117022c3d3836d0d350226002803880cb029c112809e80730334164803880af009c2998045814201cc05a40278fea01cc47540198a360026068800b0576004405180050012284457589ad15ce0194571825b09961c9c37889470c9a025a004c0190012185c06f8011014600140ed800b057603440138ae515d229fc1648949012e084c3088ea300ad009e051801100160aec00480d10032076c316810f052203e426980df01120114079802708990116008800b0576028c06f80d1000a019407280450022001415d80e88113001403284f71d9203a4022c2d30561002606f80110146001400582bb034a037c00c81db05220044051800500160aec06880650012012402283431e0a0294079808901e103ce10e8096808b001430582c3058e0b4410980f102ae1c9c3788611008903c600282cb117100260518011000a002c15d80d100ca037c00c81db0012074c764808981d20b4c047400981460044002800b0576037c00482d30111002600c81db0522002c00b80a30022001415d80d100ca002406f809d0416083c07884f703be16f4020860b0cb20b0c054858702f210fc1c88d5508ca32645c98c51024a0532078c00500ca0394074c5cb02ae19cc395861d0cae0f4c47d40e5800a3b2a06fc0110016027400c80a3000a0aec5068a1501a2002450380df00220aec30b89d512b6173c072833301d239f427e82d10de6098c35b848481d31ca4371814113c5039600882bb0c2e27542e7855d03fe270c1e9833902ee332414c8c3e81bf0044051800500160aec43d82cd0022028c002800b057628340688a07099628542ae87850f02256c47580df012e1c9c109851481a3145c00c40b3883e17d2051c01100160aec01280a31d8e028c00c81db052203bc00884d10166070c28b86290bce1c4435a80d101ca03a40218617157a381453e40e985962302072c0110032070c0ed829109a202cc05185170c52179c38886b501a21c3c6b480250592012446a825b0596156442a80c501f21272068c0490b2e039424e802906860c8c00b80d102890396077833301f610544e940a38032070c0ed82910022134405980250a2e) (q (ReplayFast.packedGroup 6 0x147418003002200a4002828d1d06006c016800b03b6072400180110072176409884268053148c01c401b80560014016800b051a006c014402b800a0a340ec81d1051e000c741802b004100b6017802d000a0a340ec81db03a200a429185d5033608241a281e7084605b2017c02d000a0a340ec81db03a23a0c14780290056148c01f402d805a00141468029051e07440ec8e8300b200ac00d800a805b0014147828d03a207647418059005200ac08e81db0a46066c104834502da17546c086f7017e14dc0cc83528057043c07d86a909be16fc1ed85d5001100a60028e830059006e2ec80470d2900561a2843907c201b2003c43b1b01001605b8005000e081c105801503de154c0ac824a802b0aec29280b7000e0014105801b03bd001e00280b7041e082c10382bb000e00a42a9843f002a092a014c2bb0a4a0aec0038005016e083c10581df087e00560658028800f001405b820f0416081c080800703de154c20f841b049602140658032800f02dc0028207057614942aa80b303a50016003851f016e001410781ff0416081c15d8003002a0d140be843f198a2ddc6538cf1005e04fc07e802b177e021c4748033813206e2017c17d01de15ac0508070800f001415d80b7041e0054003843d07c2003c014c017019e0d840894007802a0abc05b8df50006001415d8009002200a4182855709e2001c019802f140e270c4f189ef03262752019c43f148229ec0418702805f0b2447d893f123a24a40c9890c804f0d640c44015816e03fc0144007887e02c2002c207000a082c003400583fe081c1578009021e0a44014862d1c9e03e426f866f089a00540028327004e15bc76840278576149200ec2c911f624fc017890c802b0abc00482070522043c01481ff0c5a03e426f866f089a393c6fa820f04160aec00180110b76005400e80330a9639dc182854102b2055421e835f018e009c05180450fba064449840338576081c1488029055e0024105820f021e07fc31680f909be19bc22680150a4900be0a4893a803b180c0714015821e18b414880f909be070c2a6851f06420c1400e80c507c20052016c003004100a600182bb0043004401c40139402281c4e1814913a9001671481c28007004400182ad000a075400982911cd6053c124401d871616042a0401380060044156800503aa004c06480410491006e0ac834e80271a3c001c0030892000c0ed8011000a147c268854d0386165c004828d0522082c0ff820f009219bc0098d99019e38a424e8305018a0f842c080158c06035a009c3430d810036390807c8007004c28d8003001a004c2d4804d002a0a340e4801100361db436285e50e221b842768ec51d1600ea00dc015001a000c14681d1051e03bc00985a90022006c0194015803a07640e8802d0026152c00682950006178c0088037002a1db40108337021e0a3c360848901f606ac0148441009e0bc4104802e809f017c161402f9be218f40174015802a00ce001800d003a076400980110412013a00ac003005a007414780ef009a072400880150065013e2f1843f068a0a3c00b860b008e0d8416182f105de013c0b18112809f06ac0cf403783fa0072014c54b08d200a41d5838d027215c424a402f891a0baa014c07700ea137c2b48028805b004c00680030b5100761fb800d8026000c2f18011001200142b7854b005a1a2c147800d1a9e12241ee8363003900b6001828c802b043c0df85b88027004c0018011002a177c0fa802d09ae03aa00ac003005e0a340e4876d00220052017c013000600bc2ef81f506fa078c152402f8026000c01b828d03a207241f980ef0022043c3768043009e006e00d8269005e1c4435a8132809f06fc0268032808717740e782f303f500be6d98db915a9005605685c50da9004e0048011000a043c001802f0b720a34012845d0eda074400981d9002a0a3c07781c9006700cc3368e050c0d00ce2f487110dc23a2c019402f8012000c14681d1021e076414785e3006e03ec367852480270044017400380220abc00280030026010c2368e7680870044157802f800a178c006401380060abc0088005021e00bc02181b71c9e0ccc2bb80130bd6016c38887170dc21a94290804f059227fc4dd89fb07d2276a027c93911ee24541f4893480870abc0018011000a00bc02186c4805f043c15780090bb6135c103802f00d616fa021c2af08ba004403d400380220abc00285e30012003401b8461016e010c01b8009002203bc01e804f059217ac38886b501021724019812b0005013e00880ef001200f42f587110dc2117409680331b7e17bc4d940438022181c33683f1070a02da01ec10f01fa03e426f828b0bb615ec01e832903fe093201bc01102e90056241846702760eaa006c009001a15bc2a58e770a360054146828f0d1600dc20d841f022a097a01bc009051a0a3c28d856f0a961a2c21c84cd003b0d1408b40158012003428d8011040e005419586d501821ccc3624015852203bc22d82f7021e152c28d856f00220054795862d01f2137c03b854104460ddc196844d0b7e0e2c2e082790bd216ac38883cb0d6a04cc78580330006048434f812a802b1b5406086c50612049a006c10f0012004400680bd002a1db4146828f0b72024c07781bf087a009400e82c900c5009626e85db0af60ca40fe824c803b) (ReplayFast.packedGroup 4 0x1413d80050a3a001400485db021e0e1c003864301fa000c09b846b000219ec0e8806f05be003a001c0050012176c1c3810f000e190c2df80f901fe000c00684070016075428b80110a360052008c517044e02f409f85db0932121c18286af006203b40d080af00fe3b9c12282bf087e05f40b2400b8022002c0074011800a00f4012828c8017001428d83050016076c012855680170014182851b051a145c01e8556800f001428d8009070e001c00285db0016004428b80030029004606980048017043c002804b01f61c4a003c38701de001400485db0006004400380171b0e16fc26b84cf085a12440c38034800f000c002810f00120e1c08080fb0d9e07440378020800b001400d828d051e03e400980070052002a003c0130036001414780f901de0a340ed81d103923a0c08785b90eda000c00880bd008613ec291811f0baa0c9c1948d81068a001c18280690aae13742df83ed003a0b2400c802712710066164812b09da1b9c35d80230102007c00c40278266241448a893511ee1ae419c83fa803f043400f401d868a046c00e802704aa06ba013c9c7129a273c23f89b2803b27344f489db13f626ec0c280268027006c0028e83051a0a3c00181db01de1db4008801d0025001e0038014805317640fe848a8037))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22706 : (runProg 6 (evenMask 217) (s22706,get4 s22706 0) p22706).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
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
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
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
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h64 h76 h84 h90 h93 h100 h102 h107 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s22706 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4857 u76 76) u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5641,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u121 Z2119 121),Z7153,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3254⟩,⟨⟨Z290,(R Z5006 u102 102),Z290,Z290⟩,⟨(R u84 Z1225 84),(R Z5790 u107 107),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2429,Z7454,Z2429,Z2429⟩,Z3547⟩,⟨⟨(R u90 Z486 90),Z5269,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u30 Z1620 30),(R Z6738 u28 28),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2633,(R Z7741 u28 28),Z2633,Z2633⟩,Z3827⟩,⟨⟨(R u71 Z746 71),(R Z5475 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1879,(R Z6865 u44 44),Z1879,Z1879⟩,Z2865,Z4461⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4876 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1064 93),(R Z5715 u102 102),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R Z2183 u122 122),(R Z7244 u44 44),(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3339⟩,⟨⟨(R u71 Z327 71),(R Z5027 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1374,(R Z5812 u107 107),Z1374,Z1374⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z7535 u44 44),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3651⟩,⟨⟨Z547,Z5286,Z547,Z547⟩,⟨(R u65 Z1692 65),Z6761,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z7772 u44 44),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z3875⟩,⟨⟨Z799,Z5499,Z799,Z799⟩,⟨Z1977,Z6939,Z1977,Z1977⟩,(R u116 Z2910 116),(R Z4618 u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4922,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1118,(R Z5750 u102 102),Z1118,Z1118⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z7273,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,Z3413⟩,⟨⟨(R u7 Z343 7),Z5055,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z5841,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨(R Z2506 u128 128),Z7605,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3718⟩,⟨⟨Z653,Z5307,Z653,Z653⟩,⟨Z1729,(R Z6808 u28 28),Z1729,Z1729⟩,⟨(R Z2766 u125 125),(R Z7819 u44 44),(R Z2766 u125 125),(R Z2766 u125 125)⟩,(R Z3990 u76 76)⟩,⟨⟨(R u65 Z847 65),(R Z5605 u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2018 71),Z7017,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3018,(R Z4746 u76 76)⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z4957 u107 107),(R u36 Z156 36),(R u36 Z156 36)⟩,⟨(R u71 Z1163 71),Z5770,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2345 u125 125),(R Z7407 u44 44),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3489⟩,⟨⟨(R u1 Z402 1),Z5240,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u93 Z1580 93),Z5864,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2556,(R Z7689 u28 28),Z2556,Z2556⟩,Z3776⟩,⟨⟨(R Z704 u94 94),(R (R Z5455 u102 102) u107 107),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z6843 u28 28),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,Z2832,Z4246⟩,⟨⟨(R u90 Z910 90),(R Z5622 u107 107),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R (R Z2077 u100 100) u102 102),Z7090,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,(R Z3069 u107 107),(R Z4803 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4862 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5646,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z2136,Z7164,Z2136,Z2136⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R Z298 u102 102),(R Z5011 u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1232,(R Z5795 u107 107),Z1232,Z1232⟩,⟨Z2437,(R Z7464 u44 44),Z2437,Z2437⟩,Z3579⟩,⟨⟨Z499,Z5273,Z499,Z499⟩,⟨Z1649,Z6742,Z1649,Z1649⟩,⟨(R u116 Z2640 116),(R Z7747 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3835⟩,⟨⟨Z768,(R Z5480 u107 107),Z768,Z768⟩,⟨Z1908,(R Z6870 u44 44),Z1908,Z1908⟩,Z2874,(R (R Z4518 u102 102) u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4884 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1077,(R (R Z5723 u102 102) u107 107),Z1077,Z1077⟩,⟨Z2204,(R Z7252 u28 28),Z2204,Z2204⟩,Z3355⟩,⟨⟨(R u71 Z331 71),Z5038,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1391 u89 89),Z5817,(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z2484,Z7547,Z2484,Z2484⟩,Z3670⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z5290,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u65 Z1700 65),Z6774,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2735,Z7797,Z2735,Z2735⟩,Z3883⟩,⟨⟨(R Z806 u76 76),Z5504,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u7 Z1987 7),Z6975,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u116 Z2923 116),Z4654⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4928 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1127 u94 94),(R Z5755 u107 107),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7279 u44 44),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3425⟩,⟨⟨(R u71 Z363 71),Z5212,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5848,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u57 Z2516 57),Z7611,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3735⟩,⟨⟨(R u30 Z666 30),Z5312,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6814 u44 44),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2771 u125 125),Z7826,(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z4018 u76 76)⟩,⟨⟨Z864,Z5609,Z864,Z864⟩,⟨(R u71 Z2023 71),(R Z7043 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3022 57),(R Z4750 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4980 u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1172 71),Z5775,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u126 Z2380 126),Z7427,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3498⟩,⟨⟨(R u65 Z424 65),Z5244,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1585,Z5871,Z1585,Z1585⟩,⟨(R (R Z2584 u52 52) u58 58),Z7698,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3786⟩,⟨⟨(R u7 Z716 7),(R Z5461 u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u36 Z1822 36),Z6848,(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2850,Z4338⟩,⟨⟨(R Z938 u20 20),Z5626,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2081 u100 100),(R Z7103 u44 44),(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z4827 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4866 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1017 84),Z5650,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z2160 u44 44) u58 58),Z7194,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3317⟩,⟨⟨(R u71 Z318 71),Z5016,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R Z5803 u107 107),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨(R Z2450 u107 107),(R Z7470 u44 44),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3611⟩,⟨⟨Z515,(R Z5277 u107 107),Z515,Z515⟩,⟨(R (R Z1658 u94 94) u128 128),Z6747,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u116 Z2647 116),(R Z7753 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3859⟩,⟨⟨Z777,Z5487,Z777,Z777⟩,⟨(R Z1920 u102 102),(R Z6878 u44 44),(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z2878,Z4573⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4890 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u30 Z1087 30),(R Z5737 u102 102),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R Z2212 u44 44),Z7257,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3375⟩,⟨⟨(R u7 Z335 7),Z5045,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u90 Z1424 90),Z5824,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2491,Z7558,Z2491,Z2491⟩,Z3696⟩,⟨⟨(R Z625 u29 29),Z5296,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1706,Z6786,Z1706,Z1706⟩,⟨(R (R Z2744 u54 54) u61 61),Z7802,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3899⟩,⟨⟨(R Z810 u76 76),Z5508,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u7 Z1995 7),(R Z6992 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2945 57),Z4686⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4932,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5759 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2323,(R Z7289 u44 44),Z2323,Z2323⟩,Z3437⟩,⟨⟨(R u71 Z368 71),Z5216,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1553,Z5853,Z1553,Z1553⟩,⟨(R u121 Z2538 121),(R Z7627 u44 44),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3756⟩,⟨⟨Z685,Z5435,Z685,Z685⟩,⟨(R u36 Z1767 36),(R Z6829 u28 28),(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨(R u126 Z2809 126),(R Z7843 u44 44),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4034 u76 76)⟩,⟨⟨(R u90 (R u84 Z892 84) 90),Z5613,(R u90 (R u84 Z892 84) 90),(R u90 (R u84 Z892 84) 90)⟩,⟨(R u36 Z2041 36),(R Z7049 u44 44),(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u57 Z3032 57),(R (R Z4775 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4984,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1198,Z5779,Z1198,Z1198⟩,⟨(R u126 Z2393 126),(R Z7440 u44 44),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3505⟩,⟨⟨Z453,(R (R Z5259 u102 102) u107 107),Z453,Z453⟩,⟨(R u93 Z1591 93),Z6726,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u116 Z2598 116),(R Z7708 u44 44),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3803⟩,⟨⟨(R u7 Z723 7),Z5466,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),Z6856,(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,Z2854,Z4354⟩,⟨⟨(R u84 Z944 84),Z5631,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u57 Z2089 57),(R Z7132 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z3120 u122 122) u128 128),(R Z4833 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4870 u76 76) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1049 u29 29),(R Z5710 u102 102),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2173,Z7220,Z2173,Z2173⟩,Z3327⟩,⟨⟨(R u71 Z322 71),(R Z5023 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1358,(R Z5807 u107 107),Z1358,Z1358⟩,⟨Z2454,(R Z7485 u44 44),Z2454,Z2454⟩,Z3627⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5281 u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u1 Z1674 1),Z6756,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2697 116),(R (R Z7763 u28 28) u44 44),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3863⟩,⟨⟨Z782,Z5495,Z782,Z782⟩,⟨Z1931,Z6910,Z1931,Z1931⟩,(R (R Z2901 u52 52) u54 54),(R Z4598 u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4898 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1106,(R Z5743 u102 102),Z1106,Z1106⟩,⟨(R (R Z2289 u100 100) u107 107),Z7267,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3385⟩,⟨⟨(R u7 Z339 7),Z5049,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u90 Z1433 90),Z5833,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2501 u128 128),(R Z7589 u28 28),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3712⟩,⟨⟨(R u93 Z641 93),Z5300,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u36 Z1723 36),Z6798,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2755,Z7811,Z2755,Z2755⟩,Z3947⟩,⟨⟨(R u1 Z823 1),(R Z5601 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2010 71),Z7002,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2955 121),(R Z4734 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4936,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1146 7),Z5765,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2334,Z7378,Z2334,Z2334⟩,Z3469⟩,⟨⟨(R u1 Z389 1),Z5221,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1574 u29 29),Z5859,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u121 Z2547 121),(R (R Z7648 u28 28) u44 44),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3760⟩,⟨⟨Z696,Z5440,Z696,Z696⟩,⟨(R u36 Z1773 36),(R Z6835 u44 44),(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2825,(R Z4078 u102 102)⟩,⟨⟨(R u90 (R u84 Z904 84) 90),(R Z5617 u107 107),(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨(R u36 Z2049 36),Z7075,(R u36 Z2049 36),(R u36 Z2049 36)⟩,(R u121 Z3048 121),(R Z4780 u76 76)⟩⟩,⟨⟨⟨Z247,Z4988,Z247,Z247⟩,⟨(R u84 Z1215 84),Z5785,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2404,(R Z7448 u28 28),Z2404,Z2404⟩,Z3521⟩,⟨⟨(R u90 Z472 90),(R Z5264 u102 102),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1604,Z6733,Z1604,Z1604⟩,⟨Z2613,(R Z7723 u44 44),Z2613,Z2613⟩,Z3823⟩,⟨⟨(R u71 Z739 71),Z5470,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1873,Z6860,Z1873,Z1873⟩,Z2860,Z4362⟩,⟨⟨(R u84 Z997 84),Z5637,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u57 Z2099 57),Z7145,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3231,(R (R Z4849 u76 76) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4859 u76 76) u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1008 84),Z5642,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u121 Z2126 121),(R Z7154 u44 44),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3255⟩,⟨⟨Z294,(R Z5007 u102 102),Z294,Z294⟩,⟨(R u84 Z1226 84),(R Z5792 u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2430,(R Z7457 u44 44),Z2430,Z2430⟩,Z3548⟩,⟨⟨(R Z488 u76 76),Z5270,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1631 u28 28) u64 64),Z6739,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2634 u52 52),(R Z7743 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3829⟩,⟨⟨(R u71 Z748 71),(R Z5476 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1883,Z6866,Z1883,Z1883⟩,Z2868,Z4462⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4881 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1067 93),(R Z5716 u102 102),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R Z2185 u122 122),(R Z7248 u28 28),(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3351⟩,⟨⟨(R u71 Z328 71),Z5031,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1388 u89 89),(R Z5813 u107 107),(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7539,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3653⟩,⟨⟨Z548,Z5287,Z548,Z548⟩,⟨(R u65 Z1694 65),Z6763,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7777,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z3880⟩,⟨⟨Z800,Z5501,Z800,Z800⟩,⟨(R u7 Z1981 7),(R Z6942 u44 44),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u116 Z2916 116),Z4622⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4924,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1121,(R Z5752 u102 102),Z1121,Z1121⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z7274 u44 44),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3418⟩,⟨⟨(R u7 Z344 7),Z5056,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z5842,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨Z2507,Z7607,Z2507,Z2507⟩,Z3719⟩,⟨⟨Z654,Z5308,Z654,Z654⟩,⟨Z1746,Z6810,Z1746,Z1746⟩,⟨(R Z2767 u125 125),Z7820,(R Z2767 u125 125),(R Z2767 u125 125)⟩,(R (R Z4006 u76 76) u102 102)⟩,⟨⟨(R u65 Z849 65),(R Z5606 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2019 71),(R Z7018 u44 44),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3019 57),(R Z4747 u76 76)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4960,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u71 Z1167 71),Z5772,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2346 u125 125),Z7415,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3491⟩,⟨⟨(R u65 Z415 65),Z5241,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u93 Z1581 93),Z5866,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2560,(R Z7690 u28 28),Z2560,Z2560⟩,Z3778⟩,⟨⟨(R u7 Z710 7),(R Z5458 u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z6844 u28 28) u44 44),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,Z2836,Z4318⟩,⟨⟨Z928,(R Z5623 u107 107),Z928,Z928⟩,⟨(R (R Z2078 u100 100) u102 102),Z7099,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,Z3071,(R Z4807 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4863 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5647,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z2145,Z7166,Z2145,Z2145⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u7 Z310 7),(R Z5012 u107 107),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u90 Z1328 90),(R Z5796 u107 107),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2441,Z7465,Z2441,Z2441⟩,Z3602⟩,⟨⟨Z500,Z5274,Z500,Z500⟩,⟨(R (R Z1654 u94 94) u128 128),Z6743,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u116 Z2642 116),(R Z7749 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3839⟩,⟨⟨Z770,Z5482,Z770,Z770⟩,⟨Z1909,(R Z6874 u44 44),Z1909,Z1909⟩,Z2875,(R Z4526 u102 102)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4885 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1079,(R Z5727 u102 102),Z1079,Z1079⟩,⟨Z2207,(R (R Z7253 u28 28) u44 44),Z2207,Z2207⟩,Z3357⟩,⟨⟨(R u71 Z332 71),Z5041,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1393 u89 89),Z5819,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2485,(R Z7548 u44 44),Z2485,Z2485⟩,Z3672⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z5291,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u65 Z1701 65),(R Z6775 u44 44),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7798,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3884⟩,⟨⟨(R Z807 u76 76),Z5505,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u7 Z1990 7),(R Z6982 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z2928 u128 128),Z4658⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4929,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1128 u94 94),(R Z5756 u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7283 u44 44),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3427⟩,⟨⟨(R u71 Z364 71),(R Z5213 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5849,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u57 Z2518 57),Z7613,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3737⟩,⟨⟨Z679,(R Z5432 u102 102),Z679,Z679⟩,⟨(R Z1762 u100 100),Z6821,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u126 Z2800 126),(R Z7827 u44 44),(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R Z4022 u76 76)⟩,⟨⟨(R (R Z885 u20 20) u26 26),Z5610,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z2030,Z7045,Z2030,Z2030⟩,(R u57 Z3029 57),(R Z4771 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4981,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1175 71),Z5776,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u126 Z2384 126),(R Z7434 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3500⟩,⟨⟨(R u65 Z428 65),Z5245,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1588,Z5872,Z1588,Z1588⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7701 u44 44),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3787⟩,⟨⟨(R u7 Z719 7),(R Z5462 u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1825 36),Z6849,(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2851,Z4342⟩,⟨⟨(R Z940 u20 20),Z5628,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z2082 u100 100) u102 102),Z7120,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z4828 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4867 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,Z5651,Z1023,Z1023⟩,⟨(R (R Z2161 u46 46) u58 58),Z7195,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3319⟩,⟨⟨(R u71 Z319 71),Z5017,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5804 u107 107),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2451,(R Z7475 u44 44),Z2451,Z2451⟩,Z3613⟩,⟨⟨Z518,(R Z5278 u107 107),Z518,Z518⟩,⟨(R u1 Z1663 1),Z6749,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2665,(R (R Z7755 u28 28) u44 44),Z2665,Z2665⟩,Z3860⟩,⟨⟨Z778,Z5488,Z778,Z778⟩,⟨(R Z1921 u102 102),(R Z6880 u44 44),(R Z1921 u102 102),(R Z1921 u102 102)⟩,Z2888,Z4575⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4892 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1088,(R Z5738 u102 102),Z1088,Z1088⟩,⟨(R Z2213 u44 44),Z7258,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3378⟩,⟨⟨(R u7 Z336 7),Z5046,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1425 84),Z5825,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2493,(R Z7561 u44 44),Z2493,Z2493⟩,Z3707⟩,⟨⟨(R u93 Z628 93),Z5297,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1712,Z6788,Z1712,Z1712⟩,⟨Z2748,(R Z7804 u44 44),Z2748,Z2748⟩,Z3915⟩,⟨⟨(R u1 Z814 1),(R Z5598 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1996 7),(R Z6994 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2946 57),Z4702⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4933,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1139 7),Z5761,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2325,Z7300,Z2325,Z2325⟩,Z3439⟩,⟨⟨(R u71 Z369 71),Z5218,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1560,Z5855,Z1560,Z1560⟩,⟨(R u121 Z2541 121),Z7636,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3757⟩,⟨⟨Z689,Z5436,Z689,Z689⟩,⟨(R u36 Z1768 36),Z6831,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R u126 Z2813 126),(R Z7845 u44 44),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4038 u76 76)⟩,⟨⟨(R u90 Z899 90),Z5614,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u36 Z2042 36),Z7050,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u57 Z3034 57),(R Z4776 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4985,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1203 u20 20),Z5781,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2396 u102 102),(R Z7444 u28 28),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3506⟩,⟨⟨(R Z461 u26 26),(R Z5260 u102 102),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u93 Z1592 93),(R Z6727 u44 44),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u116 Z2599 116),Z7709,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3805⟩,⟨⟨(R u7 Z725 7),Z5467,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),Z6857,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,Z2855,Z4355⟩,⟨⟨(R u84 Z947 84),Z5632,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u57 Z2093 57),(R (R Z7133 u28 28) u44 44),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u126 Z3207 126),(R Z4834 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4872 u76 76) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1051 93),(R Z5711 u102 102),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2175,(R Z7223 u44 44),Z2175,Z2175⟩,Z3328⟩,⟨⟨(R u71 Z324 71),(R Z5024 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1361,(R Z5808 u107 107),Z1361,Z1361⟩,⟨Z2463,(R Z7518 u44 44),Z2463,Z2463⟩,Z3642⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z5282 u107 107),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u1 Z1675 1),Z6757,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R (R Z7765 u28 28) u44 44),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z3864⟩,⟨⟨Z783,Z5496,Z783,Z783⟩,⟨Z1937,(R Z6913 u44 44),Z1937,Z1937⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4899 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1109,(R Z5747 u102 102),Z1109,Z1109⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),(R Z7268 u44 44),(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,Z3386⟩,⟨⟨(R u7 Z340 7),Z5051,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u90 (R u84 Z1435 84) 90),Z5834,(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R Z2503 u128 128),(R Z7590 u28 28),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3713⟩,⟨⟨(R u93 Z644 93),Z5301,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u36 Z1724 36),Z6799,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2757,(R Z7812 u44 44),Z2757,Z2757⟩,Z3951⟩,⟨⟨(R u1 Z825 1),(R Z5602 u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u71 Z2012 71),Z7009,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2956 121),(R Z4738 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4953,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1148 7),Z5766,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2336,(R Z7388 u44 44),Z2336,Z2336⟩,Z3471⟩,⟨⟨(R u1 Z395 1),(R Z5236 u102 102),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1577 u29 29),Z5860,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u121 Z2548 121),Z7660,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3762⟩,⟨⟨(R Z701 u94 94),Z5441,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1791,(R Z6839 u28 28),Z1791,Z1791⟩,Z2826,Z4114⟩,⟨⟨(R u90 (R u84 Z905 84) 90),(R Z5619 u107 107),(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨Z2054,Z7077,Z2054,Z2054⟩,(R u121 Z3055 121),(R Z4781 u76 76)⟩⟩,⟨⟨⟨Z268,Z4989,Z268,Z268⟩,⟨Z1217,Z5786,Z1217,Z1217⟩,⟨Z2407,(R (R Z7449 u28 28) u44 44),Z2407,Z2407⟩,Z3524⟩,⟨⟨(R u90 Z476 90),(R Z5266 u102 102),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1606,Z6734,Z1606,Z1606⟩,⟨Z2626,(R Z7729 u44 44),Z2626,Z2626⟩,Z3824⟩,⟨⟨(R u71 Z740 71),Z5471,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1874,Z6862,Z1874,Z1874⟩,Z2862,Z4366⟩,⟨⟨(R u84 Z998 84),Z5638,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u57 Z2100 57),Z7147,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R (R Z3232 u61 61) u64 64),(R (R Z4852 u76 76) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4860 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5643,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u121 Z2128 121),Z7155,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3256⟩,⟨⟨(R Z295 u102 102),(R Z5008 u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u84 Z1227 84),(R Z5793 u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2431,Z7461,Z2431,Z2431⟩,Z3550⟩,⟨⟨Z496,Z5271,Z496,Z496⟩,⟨Z1638,Z6740,Z1638,Z1638⟩,⟨(R Z2635 u52 52),(R (R Z7744 u28 28) u44 44),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3830⟩,⟨⟨(R u71 Z751 71),(R Z5477 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1893,Z6868,Z1893,Z1893⟩,Z2872,Z4463⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4882 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1072,(R (R Z5721 u102 102) u107 107),Z1072,Z1072⟩,⟨(R Z2187 u122 122),(R Z7249 u28 28),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3352⟩,⟨⟨(R u71 Z329 71),Z5036,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1389 u89 89),(R Z5814 u107 107),(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨Z2481,Z7541,Z2481,Z2481⟩,Z3656⟩,⟨⟨Z551,Z5288,Z551,Z551⟩,⟨(R u65 Z1695 65),Z6771,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z7778 u44 44),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,Z3881⟩,⟨⟨Z804,Z5502,Z804,Z804⟩,⟨(R u7 Z1984 7),Z6964,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u116 Z2917 116),Z4626⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4926 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1123 u94 94),(R Z5753 u107 107),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2295,Z7275,Z2295,Z2295⟩,Z3422⟩,⟨⟨(R u71 Z361 71),Z5209,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5845,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u57 Z2509 57),(R Z7608 u44 44),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3721⟩,⟨⟨Z657,Z5309,Z657,Z657⟩,⟨(R (R Z1759 u100 100) u102 102),Z6811,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R Z2769 u125 125),(R Z7823 u44 44),(R Z2769 u125 125),(R Z2769 u125 125)⟩,(R Z4010 u76 76)⟩,⟨⟨(R u65 Z856 65),(R Z5607 u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2021 71),(R Z7027 u44 44),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3020 57),(R Z4748 u76 76)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4962,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1169 71),Z5773,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2347 u125 125),Z7416,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3493⟩,⟨⟨(R u65 Z418 65),Z5242,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u93 Z1582 93),Z5868,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7692 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3780⟩,⟨⟨(R u7 Z713 7),(R Z5459 u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1817 u107 107),(R Z6845 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2838,(R Z4326 u102 102)⟩,⟨⟨Z932,(R Z5624 u107 107),Z932,Z932⟩,⟨(R (R Z2079 u100 100) u102 102),Z7100,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z4809 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4864 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5648,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z7167 u44 44),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u7 Z314 7),Z5014,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R Z5800 u107 107),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨(R Z2448 u107 107),Z7467,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3609⟩,⟨⟨Z503,Z5275,Z503,Z503⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z6744 u44 44),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u116 Z2644 116),(R (R Z7750 u28 28) u44 44),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3854⟩,⟨⟨Z771,Z5484,Z771,Z771⟩,⟨Z1914,Z6875,Z1914,Z1914⟩,Z2876,(R Z4542 u102 102)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4886 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u30 Z1081 30),(R Z5730 u102 102),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2209,(R Z7254 u28 28),Z2209,Z2209⟩,Z3372⟩,⟨⟨(R u71 Z333 71),Z5043,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u90 Z1421 90),Z5821,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2487,Z7549,Z2487,Z2487⟩,Z3675⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z5292,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u65 Z1703 65),(R Z6783 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7799 u44 44),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3885⟩,⟨⟨Z808,Z5506,Z808,Z808⟩,⟨(R u7 Z1992 7),Z6985,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2939 57),Z4662⟩⟩,⟨⟨⟨Z88,Z4930,Z88,Z88⟩,⟨(R u7 Z1132 7),(R Z5757 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7284,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3428⟩,⟨⟨(R u71 Z365 71),Z5214,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5850,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u57 Z2524 57),(R Z7614 u44 44),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3738⟩,⟨⟨Z680,Z5433,Z680,Z680⟩,⟨(R Z1763 u102 102),Z6822,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u126 Z2803 126),(R Z7829 u44 44),(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z4026 u76 76)⟩,⟨⟨(R (R Z886 u20 20) u26 26),Z5611,(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨(R u36 Z2035 36),Z7046,(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R u57 Z3030 57),(R (R Z4773 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4982 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1182,Z5777,Z1182,Z1182⟩,⟨(R u126 Z2386 126),Z7436,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3501⟩,⟨⟨(R u65 Z431 65),Z5246,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1589,Z6723,Z1589,Z1589⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7705,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3789⟩,⟨⟨(R u7 Z720 7),(R Z5464 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1831 36),Z6851,(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2852,Z4350⟩,⟨⟨(R Z942 u20 20),Z5629,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2083,Z7123,Z2083,Z2083⟩,(R u116 Z3105 116),(R Z4831 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4868 u76 76) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1044 u29 29),Z5652,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z7198 u44 44),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3321⟩,⟨⟨(R u71 Z320 71),Z5018,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1341,(R Z5805 u107 107),Z1341,Z1341⟩,⟨(R Z2452 u107 107),(R Z7479 u44 44),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3616⟩,⟨⟨Z519,(R Z5279 u107 107),Z519,Z519⟩,⟨(R u1 Z1668 1),(R Z6754 u28 28),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 Z2693 116),(R (R Z7759 u28 28) u44 44),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3861⟩,⟨⟨Z779,Z5492,Z779,Z779⟩,⟨Z1925,Z6893,Z1925,Z1925⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4590 u107 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4893 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u30 Z1093 30),(R Z5741 u102 102),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R Z2214 u44 44),(R Z7261 u44 44),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3382⟩,⟨⟨(R u7 Z337 7),Z5047,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1429 84),Z5826,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2495,(R Z7563 u44 44),Z2495,Z2495⟩,Z3708⟩,⟨⟨(R u93 Z631 93),Z5298,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u36 Z1713 36),(R Z6789 u44 44),(R u36 Z1713 36),(R u36 Z1713 36)⟩,⟨Z2749,(R Z7808 u44 44),Z2749,Z2749⟩,(R Z3931 u102 102)⟩,⟨⟨(R u1 Z817 1),(R (R Z5599 u102 102) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1997 7),(R Z6996 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2947 57),Z4706⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4934,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1141 7),Z5762,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2330,(R Z7355 u28 28),Z2330,Z2330⟩,Z3443⟩,⟨⟨(R u71 Z370 71),Z5219,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1571,Z5856,Z1571,Z1571⟩,⟨(R u121 Z2542 121),(R Z7644 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3758⟩,⟨⟨Z691,Z5437,Z691,Z691⟩,⟨(R u36 Z1770 36),Z6832,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u126 Z2816 126),(R Z7850 u44 44),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4042 u76 76)⟩,⟨⟨(R u90 (R u84 Z901 84) 90),Z5615,(R u90 (R u84 Z901 84) 90),(R u90 (R u84 Z901 84) 90)⟩,⟨Z2044,(R Z7072 u28 28),Z2044,Z2044⟩,(R u121 Z3045 121),(R Z4777 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4986,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1205 u20 20),Z5783,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2401,(R Z7445 u28 28),Z2401,Z2401⟩,Z3517⟩,⟨⟨Z462,(R Z5261 u102 102),Z462,Z462⟩,⟨(R u93 Z1594 93),Z6731,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u116 Z2602 116),Z7713,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3806⟩,⟨⟨(R u71 Z733 71),Z5468,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),Z6858,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,Z2856,Z4356⟩,⟨⟨(R u84 Z952 84),Z5634,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u57 Z2095 57),Z7140,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z4836 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4874 u76 76) u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1054 93),(R Z5712 u102 102),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2177,(R Z7238 u28 28),Z2177,Z2177⟩,Z3335⟩,⟨⟨(R u71 Z325 71),(R Z5025 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1364 u28 28),(R Z5810 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7526 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3644⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z5283 u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1680,Z6759,Z1680,Z1680⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7769,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z3866⟩,⟨⟨Z788,Z5497,Z788,Z788⟩,⟨(R (R Z1945 u46 46) u54 54),Z6925,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u116 Z2905 116),(R Z4610 u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4901 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1112,(R Z5748 u102 102),Z1112,Z1112⟩,⟨(R (R Z2291 u76 76) u107 107),Z7269,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3388⟩,⟨⟨(R u7 Z341 7),Z5052,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1438 84),Z5836,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2504 u128 128),(R Z7592 u28 28),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3715⟩,⟨⟨Z647,Z5302,Z647,Z647⟩,⟨(R u36 Z1725 36),Z6801,(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨Z2758,(R Z7814 u44 44),Z2758,Z2758⟩,(R Z3974 u76 76)⟩,⟨⟨(R u1 Z827 1),(R Z5603 u102 102),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u71 Z2013 71),Z7011,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2961 121),(R Z4741 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4955 u102 102),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1149 7),Z5768,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2342 u125 125),(R Z7392 u44 44),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3472⟩,⟨⟨(R u1 Z398 1),Z5237,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1578,Z5862,Z1578,Z1578⟩,⟨(R u121 Z2550 121),Z7662,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3763⟩,⟨⟨(R Z702 u94 94),Z5442,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z6840 u28 28),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,Z2827,Z4118⟩,⟨⟨(R u90 Z907 90),(R Z5620 u107 107),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z2064,(R Z7078 u44 44),Z2064,Z2064⟩,(R u121 Z3057 121),(R Z4782 u76 76)⟩⟩,⟨⟨⟨Z270,Z4990,Z270,Z270⟩,⟨(R u84 Z1220 84),Z5787,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2413,(R Z7450 u28 28),Z2413,Z2413⟩,Z3545⟩,⟨⟨(R u90 Z483 90),(R Z5267 u102 102),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u30 Z1609 30),Z6735,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2629,(R Z7734 u28 28),Z2629,Z2629⟩,Z3825⟩,⟨⟨(R u71 Z742 71),Z5472,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1876,Z6863,Z1876,Z1876⟩,Z2863,(R Z4434 u107 107)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),Z5639,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u121 Z2115 121),(R Z7148 u44 44),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R Z3233 u61 61) u64 64),(R (R Z4855 u76 76) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4861 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5645,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R Z2131 u107 107),(R Z7163 u44 44),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3257⟩,⟨⟨(R Z296 u102 102),(R Z5009 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1228,(R Z5794 u107 107),Z1228,Z1228⟩,⟨Z2435,Z7463,Z2435,Z2435⟩,Z3572⟩,⟨⟨Z497,Z5272,Z497,Z497⟩,⟨Z1640,Z6741,Z1640,Z1640⟩,⟨(R Z2637 u52 52),(R Z7745 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3833⟩,⟨⟨Z758,(R Z5478 u107 107),Z758,Z758⟩,⟨Z1894,Z6869,Z1894,Z1894⟩,Z2873,Z4466⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4883 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,(R (R Z5722 u102 102) u107 107),Z1076,Z1076⟩,⟨(R Z2188 u122 122),(R Z7250 u28 28),(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3353⟩,⟨⟨(R u71 Z330 71),Z5037,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1390 u89 89),(R Z5816 u107 107),(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨Z2482,(R Z7542 u44 44),Z2482,Z2482⟩,Z3663⟩,⟨⟨Z557,Z5289,Z557,Z557⟩,⟨(R u65 Z1698 65),Z6772,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2719,(R Z7787 u44 44),Z2719,Z2719⟩,Z3882⟩,⟨⟨(R Z805 u76 76),Z5503,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u7 Z1986 7),(R Z6967 u44 44),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2920,Z4650⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4927,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1124 u94 94),(R Z5754 u107 107),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2310,Z7277,Z2310,Z2310⟩,Z3424⟩,⟨⟨(R u71 Z362 71),(R Z5211 u102 102),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z5847,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R u57 Z2512 57),Z7609,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3733⟩,⟨⟨Z663,Z5310,Z663,Z663⟩,⟨(R (R Z1760 u100 100) u102 102),Z6813,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R Z2770 u125 125),Z7824,(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R Z859 u89 89),(R Z5608 u107 107),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u71 Z2022 71),(R Z7031 u44 44),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3021 57),(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4964,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u71 Z1171 71),Z5774,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u126 Z2377 126),(R Z7419 u44 44),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3495⟩,⟨⟨(R u65 Z422 65),Z5243,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u93 Z1583 93),Z5869,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z7693 u28 28) u44 44),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3782⟩,⟨⟨(R u7 Z714 7),(R Z5460 u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u36 Z1819 36),(R Z6847 u28 28),(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2848,(R Z4334 u107 107)⟩,⟨⟨Z935,Z5625,Z935,Z935⟩,⟨(R Z2080 u102 102),Z7102,(R Z2080 u102 102),(R Z2080 u102 102)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4811 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4865 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5649,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z7192 u28 28),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u7 Z317 7),Z5015,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R Z5802 u107 107),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R Z2449 u107 107),Z7469,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3610⟩,⟨⟨Z514,Z5276,Z514,Z514⟩,⟨(R (R Z1656 u94 94) u128 128),Z6745,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u116 Z2645 116),(R Z7751 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3858⟩,⟨⟨Z774,Z5486,Z774,Z774⟩,⟨(R Z1919 u102 102),Z6877,(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z2877,(R Z4554 u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4888 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1082,(R Z5736 u102 102),Z1082,Z1082⟩,⟨(R Z2210 u44 44),(R Z7256 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3373⟩,⟨⟨Z334,Z5044,Z334,Z334⟩,⟨(R u90 (R u84 Z1422 84) 90),Z5822,(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨Z2489,(R Z7557 u44 44),Z2489,Z2489⟩,Z3677⟩,⟨⟨Z599,Z5294,Z599,Z599⟩,⟨(R u65 Z1704 65),Z6785,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7800,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z3895 u76 76)⟩,⟨⟨(R Z809 u76 76),Z5507,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u7 Z1993 7),Z6987,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2940 57),Z4666⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4931,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5758 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7287 u44 44),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3434⟩,⟨⟨(R u71 Z367 71),Z5215,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u30 (R (R Z1521 u26 26) u29 29) 30),Z5852,(R u30 (R (R Z1521 u26 26) u29 29) 30),(R u30 (R (R Z1521 u26 26) u29 29) 30)⟩,⟨(R u121 Z2535 121),(R Z7623 u44 44),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3739⟩,⟨⟨Z683,(R Z5434 u107 107),Z683,Z683⟩,⟨(R (R Z1764 u100 100) u102 102),Z6824,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R u126 Z2807 126),Z7834,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4030 u76 76)⟩,⟨⟨(R Z887 u20 20),Z5612,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u36 Z2036 36),Z7048,(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R u57 Z3031 57),(R Z4774 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4983,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1197,Z5778,Z1197,Z1197⟩,⟨(R u126 Z2390 126),Z7437,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3503⟩,⟨⟨Z440,(R Z5258 u102 102),Z440,Z440⟩,⟨(R u93 Z1590 93),Z6724,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u116 Z2589 116),Z7707,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3801⟩,⟨⟨(R u7 Z722 7),Z5465,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),(R Z6852 u44 44),(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,Z2853,Z4353⟩,⟨⟨Z943,Z5630,Z943,Z943⟩,⟨(R u57 Z2086 57),(R Z7130 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u116 Z3117 116),(R Z4832 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4869 u76 76) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1046,(R (R Z5708 u102 102) u107 107),Z1046,Z1046⟩,⟨Z2166,(R Z7211 u44 44),Z2166,Z2166⟩,Z3326⟩,⟨⟨(R u71 Z321 71),Z5019,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1355,(R Z5806 u107 107),Z1355,Z1355⟩,⟨(R Z2453 u107 107),(R Z7483 u44 44),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3620⟩,⟨⟨(R Z540 u76 76),(R Z5280 u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u1 Z1672 1),Z6755,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7762 u28 28),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z3862⟩,⟨⟨Z780,Z5494,Z780,Z780⟩,⟨Z1928,Z6896,Z1928,Z1928⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4894 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1105,(R Z5742 u102 102),Z1105,Z1105⟩,⟨Z2280,Z7265,Z2280,Z2280⟩,Z3384⟩,⟨⟨(R u7 Z338 7),Z5048,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u90 (R u84 Z1431 84) 90),Z5827,(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨Z2498,(R Z7584 u44 44),Z2498,Z2498⟩,Z3710⟩,⟨⟨(R u93 Z635 93),Z5299,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u36 Z1714 36),Z6790,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨Z2752,Z7809,Z2752,Z2752⟩,(R Z3939 u107 107)⟩,⟨⟨(R u1 Z819 1),(R Z5600 u102 102),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u71 Z2007 71),(R (R Z6997 u28 28) u44 44),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4726⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4935,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1145 7),Z5764,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2332,(R (R Z7358 u28 28) u44 44),Z2332,Z2332⟩,Z3446⟩,⟨⟨Z386,Z5220,Z386,Z386⟩,⟨Z1572,Z5858,Z1572,Z1572⟩,⟨(R u121 Z2544 121),(R Z7645 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3759⟩,⟨⟨Z693,Z5439,Z693,Z693⟩,⟨(R u36 Z1771 36),Z6834,(R u36 Z1771 36),(R u36 Z1771 36)⟩,(R Z2821 u102 102),(R Z4046 u76 76)⟩,⟨⟨(R u84 Z903 84),Z5616,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u36 Z2047 36),Z7074,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u121 Z3046 121),(R Z4778 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4987,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1209 84),Z5784,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2402,(R Z7446 u28 28),Z2402,Z2402⟩,Z3519⟩,⟨⟨(R Z464 u26 26),(R Z5262 u102 102),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u93 Z1595 93),Z6732,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2611 u122 122),(R Z7714 u44 44),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3818⟩,⟨⟨(R u71 Z736 71),Z5469,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1871,(R Z6859 u44 44),Z1871,Z1871⟩,Z2859,Z4358⟩,⟨⟨Z969,Z5636,Z969,Z969⟩,⟨(R u57 Z2097 57),(R Z7141 u44 44),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3211,(R Z4837 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4875 u76 76) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1058 93),(R Z5713 u102 102),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2180,Z7241,Z2180,Z2180⟩,Z3337⟩,⟨⟨(R u71 Z326 71),(R Z5026 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1373,(R Z5811 u107 107),Z1373,Z1373⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z7527 u28 28) u44 44),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3645⟩,⟨⟨(R Z545 u107 107),Z5285,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u65 Z1689 65),(R Z6760 u44 44),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7771,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z3868⟩,⟨⟨Z794,Z5498,Z794,Z794⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6936 u28 28),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z2908,(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4903 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1114,(R Z5749 u102 102),Z1114,Z1114⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z7271,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,Z3390⟩,⟨⟨(R u7 Z342 7),Z5053,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u93 Z1487 93),Z5837,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2505 u128 128),(R (R Z7593 u28 28) u44 44),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3716⟩,⟨⟨Z652,Z5305,Z652,Z652⟩,⟨(R u36 Z1726 36),(R Z6802 u44 44),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2761,Z7818,Z2761,Z2761⟩,(R Z3982 u76 76)⟩,⟨⟨(R u65 Z843 65),(R Z5604 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2016 71),(R Z7012 u44 44),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R Z4745 u76 76)⟩⟩,⟨⟨⟨Z141,Z4956,Z141,Z141⟩,⟨(R u71 Z1158 71),Z5769,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2344 u125 125),Z7404,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3488⟩,⟨⟨(R u1 Z401 1),(R Z5238 u107 107),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1579 u29 29),Z5863,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u121 Z2551 121),Z7668,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3775⟩,⟨⟨(R Z703 u94 94),(R Z5454 u102 102),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1814 u100 100),(R Z6841 u28 28),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2830,(R Z4218 u107 107)⟩,⟨⟨(R u90 Z908 90),(R Z5621 u107 107),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z2076,Z7079,Z2076,Z2076⟩,(R u121 Z3059 121),(R Z4800 u76 76)⟩⟩,⟨⟨⟨Z287,(R Z5002 u102 102),Z287,Z287⟩,⟨(R u84 Z1221 84),Z5788,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2426,(R Z7452 u28 28),Z2426,Z2426⟩,Z3546⟩,⟨⟨(R u90 Z485 90),(R Z5268 u107 107),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1614,Z6737,Z1614,Z1614⟩,⟨Z2632,(R (R Z7737 u28 28) u44 44),Z2632,Z2632⟩,Z3826⟩,⟨⟨(R u71 Z745 71),(R Z5473 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1877,Z6864,Z1877,Z1877⟩,Z2864,Z4442⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),Z5640,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u121 Z2117 121),Z7149,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z3234 u61 61) u64 64),(R (R Z4856 u76 76) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22706 ok22706)
