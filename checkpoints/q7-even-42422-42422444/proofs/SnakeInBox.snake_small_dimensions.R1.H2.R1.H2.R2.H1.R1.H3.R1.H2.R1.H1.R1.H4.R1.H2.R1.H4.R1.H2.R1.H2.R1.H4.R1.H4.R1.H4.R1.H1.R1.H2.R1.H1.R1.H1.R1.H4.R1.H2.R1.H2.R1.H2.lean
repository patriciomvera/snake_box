import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s35505 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391789) (lf 7453340386469849055280) (lf 90117)) (node (lf 1335331) (lf 1053965467436007520) (lf 1335331) (lf 1335331)) (node (lf 56630687899719) (lf 7527109350565335220276) (lf 56630687899719) (lf 56630687899719)) (node (lf 14967038159) (lf 936825696159399948) (lf 14967038159) (lf 14967038159))) (node (node (lf 221195) (lf 3539291) (lf 221195) (lf 221195)) (node (lf 59926672416805) (lf 918820090991411228) (lf 59926672416805) (lf 59926672416805)) (node (lf 12249124497688531337228) (lf 8264979114614571089974) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 9076843046387410583718) (lf 7231916385199915925512) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 11879456905) (lf 1116978478823964700) (lf 11879456905) (lf 11879456905)) (node (lf 12550824099) (lf 136351925076026) (lf 12550824099) (lf 12550824099)) (node (lf 14295916691) (lf 9150548933142830039098) (lf 14295916691) (lf 14295916691)) (node (lf 16175177961) (lf 7674737324360576057356) (lf 16175177961) (lf 16175177961))) (node (node (lf 118757323341960) (lf 100064886849590) (lf 118757323341960) (lf 118757323341960)) (node (lf 4094124077) (lf 8855247897879028072492) (lf 4094124077) (lf 4094124077)) (node (lf 66526426865737) (lf 1080983764853276744) (lf 66526426865737) (lf 66526426865737)) (node (lf 2023615) (lf 7453277323980437848090) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1204359) (lf 3440955) (lf 7674755366246876266558) (lf 1204359)) (node (lf 10773132750418740527108) (lf 123155772080156) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1035945575395639430) (lf 8855301945472603127860) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15101272273) (lf 909818392046288934) (lf 15101272273) (lf 15101272273))) (node (node (lf 112711552868493) (lf 3441003) (lf 112711552868493) (lf 112711552868493)) (node (lf 1433647) (lf 100067101294636) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 1008906378532159542) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13355992207901063725098) (lf 8560181037701221892104) (lf 13355992207901063725098) (lf 13355992207901063725098))) (node (node (lf 12013756563) (lf 14362402902) (lf 12013756563) (lf 12013756563)) (node (lf 4228309031) (lf 15435874376) (lf 4228309031) (lf 4228309031)) (node (lf 121510599237829) (lf 7822338327135587500096) (lf 121510599237829) (lf 121510599237829)) (node (lf 811059) (lf 7453340371076686266388) (lf 811059) (lf 811059))) (node (node (lf 8043492070650799079562) (lf 864793392365174842) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691405495) (lf 864785691287486508) (lf 106115691405495) (lf 106115691405495)) (node (lf 50033349713947) (lf 8634058123372137234508) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260681) (lf 7453250307880231714852) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2483134469) (lf 3227975) (lf 8560226109981379395658) (lf 2483134469)) (node (lf 127005875298467) (lf 810733699665920028) (lf 127005875298467) (lf 127005875298467)) (node (lf 57730333745221) (lf 8633995059783214399540) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638225061) (lf 972886379418288198) (lf 15638225061) (lf 15638225061))) (node (node (lf 385031) (lf 3375481) (lf 385031) (lf 385031)) (node (lf 1564847) (lf 12080185396) (lf 1564847) (lf 1564847)) (node (lf 14966972615) (lf 8634031089679745056822) (lf 14966972615) (lf 14966972615)) (node (lf 16175177963) (lf 7453151215494289850380) (lf 16175177963) (lf 16175177963))) (node (node (lf 12147990677) (lf 864785695515344940) (lf 12147990677) (lf 12147990677)) (node (lf 1107989974220161174) (lf 131955623329876) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 65427317907527) (lf 9150548936441364922432) (lf 65427317907527) (lf 65427317907527)) (node (lf 8121147447) (lf 8191048005539336503318) (lf 8121147447) (lf 8121147447))) (node (node (lf 990878240020267148) (lf 116557561364552) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362575921) (lf 1116987273641525292) (lf 4362575921) (lf 4362575921)) (node (lf 990912328639266970) (lf 8855419056655101018196) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162391) (lf 8191147093527231856678) (lf 3162391) (lf 3162391)))) (node (node (node (lf 188423) (lf 3391829) (lf 188423) (lf 188423)) (node (lf 129205167038635) (lf 9150404801462079504412) (lf 129205167038635) (lf 129205167038635)) (node (lf 120410416439491) (lf 8265123228703135580212) (lf 120410416439491) (lf 120410416439491)) (node (lf 13208400238713586335814) (lf 7305586267904576503816) (lf 13208400238713586335814) (lf 13208400238713586335814))) (node (node (lf 1433759) (lf 9060286475) (lf 1433759) (lf 1433759)) (node (lf 1080969475564880044) (lf 119858981978166) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 132506252353681) (lf 9150620988537844842550) (lf 132506252353681) (lf 132506252353681)) (node (lf 1974479) (lf 7231871351402665394188) (lf 1974479) (lf 1974479))) (node (node (lf 14429642899) (lf 98965375221812) (lf 14429642899) (lf 14429642899)) (node (lf 34638576050203) (lf 136354475212896) (lf 34638576050203) (lf 34638576050203)) (node (lf 135804116066455) (lf 1053954470104891464) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872496543863466164312) (lf 7674728322658879438870) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12819095703) (lf 981901276328181844) (lf 12819095703) (lf 12819095703)) (node (lf 14161633475) (lf 9150593961442522431532) (lf 14161633475) (lf 14161633475)) (node (lf 53332690034719) (lf 8634085152666482901082) (lf 53332690034719) (lf 53332690034719)) (node (lf 3178789) (lf 8560226090190170095654) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 155659) (lf 3211569) (lf 7969876242132420296752) (lf 155659)) (node (lf 6644129827) (lf 1117021359777448042) (lf 6644129827) (lf 6644129827)) (node (lf 56630687948871) (lf 8486340042399976734772) (lf 56630687948871) (lf 56630687948871)) (node (lf 53332690018385) (lf 891794098334777364) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1269899) (lf 3375457) (lf 1269899) (lf 1269899)) (node (lf 90673421238059478307602444) (lf 1116978477548503068) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 112713566560397) (lf 7527136373262611120182) (lf 112713566560397) (lf 112713566560397)) (node (lf 66527500755017) (lf 7231979435594699227144) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14027202705) (lf 12080734260) (lf 14027202705) (lf 14027202705)) (node (lf 3557187605) (lf 117660629778496) (lf 3557187605) (lf 3557187605)) (node (lf 14698569923) (lf 8855491099955487916090) (lf 14698569923) (lf 14698569923)) (node (lf 132507057660081) (lf 7969930265536739541004) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 32437673615379) (lf 963870384875814966) (lf 32437673615379) (lf 32437673615379)) (node (lf 4362575901) (lf 819749695013699628) (lf 4362575901) (lf 4362575901)) (node (lf 12691900407449987498056) (lf 1117015860944044104) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3162371) (lf 7674728324857902694426) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335435) (lf 3162431) (lf 7674737355146901635140) (lf 1335435)) (node (lf 12148056227) (lf 6641602571436743295004) (lf 12148056227) (lf 12148056227)) (node (lf 48933166964805) (lf 963869282075738164) (lf 48933166964805) (lf 48933166964805)) (node (lf 6913024067) (lf 855780694075883568) (lf 6913024067) (lf 6913024067))) (node (node (lf 112711552966797) (lf 3408241) (lf 112711552966797) (lf 112711552966797)) (node (lf 3154468903) (lf 112161729380396) (lf 3154468903) (lf 3154468903)) (node (lf 5436465223) (lf 7822338321638029361206) (lf 5436465223) (lf 5436465223)) (node (lf 15772442827) (lf 7969930263337716285448) (lf 15772442827) (lf 15772442827))) (node (node (lf 46732801122323) (lf 15033491552) (lf 46732801122323) (lf 46732801122323)) (node (lf 7986405399) (lf 116561923440716) (lf 7986405399) (lf 7986405399)) (node (lf 990910679573217476) (lf 8633995066380284166208) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2023635) (lf 7453376399873705295892) (lf 2023635) (lf 2023635))) (node (node (lf 1286173) (lf 918839886428602432) (lf 1286173) (lf 1286173)) (node (lf 12953575607) (lf 8043645201829859950636) (lf 12953575607) (lf 12953575607)) (node (lf 12765696388194831515674) (lf 8855446073854818779212) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195149) (lf 7453340379872779288612) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9463472261) (lf 3408201) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981061849222) (lf 8486313007608072929308) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933703852041) (lf 8043735278220454035508) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906709669) (lf 972891876976427088) (lf 15906709669) (lf 15906709669))) (node (node (lf 81605370723245044590002182) (lf 3473785) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62126769446957) (lf 119858847760436) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843434573) (lf 8486466144289054965814) (lf 62127843434573) (lf 62127843434573)) (node (lf 1974509) (lf 8559955859918876213260) (lf 1974509) (lf 1974509))) (node (node (lf 14295670933) (lf 954857688331354156) (lf 14295670933) (lf 14295670933)) (node (lf 4362526773) (lf 126458199326806) (lf 4362526773) (lf 4362526773)) (node (lf 103367511405016791359471638) (lf 9150566950839874437184) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2040055) (lf 7969741119849947774998) (lf 2040055) (lf 2040055))) (node (node (lf 6375596059) (lf 123154631229512) (lf 6375596059) (lf 6375596059)) (node (lf 1597507) (lf 8633995055385167888428) (lf 1597507) (lf 1597507)) (node (lf 14832853197) (lf 9150593983432754987092) (lf 14832853197) (lf 14832853197)) (node (lf 3293463) (lf 7305793449980110340134) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1237127) (lf 3539285) (lf 1237127) (lf 1237127)) (node (lf 8633859947400709554314) (lf 8633913981795782049820) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8634058124478226456714) (lf 9150566944242804670516) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 128108608643239) (lf 6272586614173472079880) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1187857) (lf 819740903148535836) (lf 1187857) (lf 1187857)) (node (lf 1080969475564863632) (lf 131953610063926) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 8855446076609906966672) (lf 864793387868880954) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1925327) (lf 7453250294686092181516) (lf 1925327) (lf 1925327))) (node (node (lf 118209782145171) (lf 963869285364187188) (lf 118209782145171) (lf 118209782145171)) (node (lf 94905178115550791936065562) (lf 131957099724906) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9076770979996205891734) (lf 1008922871206674504) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905708339416) (lf 7969903249436533407766) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 12953313437) (lf 981902375839809622) (lf 12953313437) (lf 12953313437)) (node (lf 46734412128323) (lf 7084369478396991160372) (lf 46734412128323) (lf 46734412128323)) (node (lf 105784551419033653416149022) (lf 8855491117547673960538) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162407) (lf 7453340383171314171946) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548883) (lf 3506485) (lf 8191264192615101841456) (lf 548883)) (node (lf 15235063971) (lf 100066027552796) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768226848774) (lf 864790089333997620) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 193520556769360) (lf 765696606900404250) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 42334217805837) (lf 3490145) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577765) (lf 8265105201110486532124) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510062301325) (lf 8265006136212335362102) (lf 121510062301325) (lf 121510062301325)) (node (lf 16712016103) (lf 7305793433487435923464) (lf 16712016103) (lf 16712016103))) (node (node (lf 1812127763) (lf 12483387450) (lf 1812127763) (lf 1812127763)) (node (lf 99517816152213) (lf 128655746220096) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972254741) (lf 954868679756546112) (lf 48933972254741) (lf 48933972254741)) (node (lf 958563) (lf 7453160227091591118868) (lf 958563) (lf 958563))) (node (node (lf 85232590957989897410068490) (lf 1008906381418037302) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564735) (lf 8043600165833586163756) (lf 1564735) (lf 1564735)) (node (lf 15101272279) (lf 1117021358502264904) (lf 15101272279) (lf 15101272279)) (node (lf 3252619) (lf 7674755346455666966554) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597603) (lf 3309887) (lf 8560226106682844512324) (lf 1597603)) (node (lf 12148056197) (lf 774704902646890524) (lf 12148056197) (lf 12148056197)) (node (lf 57729796874311) (lf 1053941275965325364) (lf 57729796874311) (lf 57729796874311)) (node (lf 1859779) (lf 936845487771353136) (lf 1859779) (lf 1859779))) (node (node (lf 7527046286980976582794) (lf 3506545) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879702695) (lf 123156845821996) (lf 11879702695) (lf 11879702695)) (node (lf 6375989319) (lf 8486421108292781178934) (lf 6375989319) (lf 6375989319)) (node (lf 1062978719843958954) (lf 5682263784414951669772) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 10182836931262867980292) (lf 15704612970) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 93696104730988573316399126) (lf 128656551526476) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 990910679573102740) (lf 8265096213702441074752) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1728691) (lf 7969903248337021779988) (lf 1728691) (lf 1728691))) (node (node (lf 10478020865789331144716) (lf 981890281211904064) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12819325111) (lf 8855301941074556616748) (lf 12819325111) (lf 12819325111)) (node (lf 121510733439131) (lf 9150639015030982262860) (lf 121510733439131) (lf 121510733439131)) (node (lf 3211535) (lf 7969903257133114802212) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10000375941) (lf 3440973) (lf 10000375941) (lf 10000375941)) (node (lf 58827831877675) (lf 6863008536317934354460) (lf 58827831877675) (lf 58827831877675)) (node (lf 1663051) (lf 8855392017465150701620) (lf 1663051) (lf 1663051)) (node (lf 129757943185572) (lf 5460866824533992112136) (lf 129757943185572) (lf 129757943185572))) (node (node (lf 1433745) (lf 3375485) (lf 1433745) (lf 1433745)) (node (lf 106114751783085) (lf 131953475846196) (lf 106114751783085) (lf 106114751783085)) (node (lf 62128917192777) (lf 8265123229802647207990) (lf 62128917192777) (lf 62128917192777)) (node (lf 1941677) (lf 7453160222693544607756) (lf 1941677) (lf 1941677))) (node (node (lf 7822230220957683957892) (lf 1053936880133685292) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 171528109342772) (lf 123159932829786) (lf 171528109342772) (lf 171528109342772)) (node (lf 119311441649815) (lf 9150593972437638709312) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023655) (lf 8191120063133374562326) (lf 2023655) (lf 2023655))) (node (node (lf 10551960982613777399830) (lf 963882479772155980) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97322144410151951708749891) (lf 8634031084182186917932) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15101304989) (lf 9150666041026793046100) (lf 15101304989) (lf 15101304989)) (node (lf 3244315) (lf 7453376409769309945894) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1188959098322862084) (lf 3490135) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 26941055131685) (lf 7527136358968959959068) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921925) (lf 9150620987438333214772) (lf 44535388921925) (lf 44535388921925)) (node (lf 128108608413863) (lf 7453223270889304653832) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 3288473609) (lf 918820095219302428) (lf 3288473609) (lf 3288473609)) (node (lf 3959873587) (lf 112162668904506) (lf 3959873587) (lf 3959873587)) (node (lf 5839167571) (lf 8633941019886220738618) (lf 5839167571) (lf 5839167571)) (node (lf 1080992568866095278) (lf 7453277316283856453644) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 14563860629) (lf 1053941277911760948) (lf 14563860629) (lf 14563860629)) (node (lf 102816351084699) (lf 7084360466799689891884) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332287348821) (lf 981902372551442504) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007675) (lf 7453223280784909303834) (lf 1007675) (lf 1007675))) (node (node (lf 1581213) (lf 1080981567373705302) (lf 1581213) (lf 1581213)) (node (lf 14295802051) (lf 7896026217641687826484) (lf 14295802051) (lf 14295802051)) (node (lf 15101321435) (lf 9150666047623862812768) (lf 15101321435) (lf 15101321435)) (node (lf 3309863) (lf 7674737340853250474026) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138821) (lf 3277113) (lf 7305793463174249873470) (lf 1138821)) (node (lf 12013887651) (lf 112160655638556) (lf 12013887651) (lf 12013887651)) (node (lf 127008023044291) (lf 8043645206227906461748) (lf 127008023044291) (lf 127008023044291)) (node (lf 15101321425) (lf 909817292534661156) (lf 15101321425) (lf 15101321425))) (node (node (lf 81000834017453136196747268) (lf 3457383) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1062946280693907620) (lf 9150620974244193681436) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854109071898132676) (lf 918834384642572342) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 59930564976683) (lf 8560172030501967134728) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 14161191059) (lf 1138760) (lf 14161191059) (lf 14161191059)) (node (lf 12148048020) (lf 14227767368) (lf 12148048020) (lf 12148048020)) (node (lf 12544308436063486509076) (lf 1035933474257174592) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 974931) (lf 7453232284685629177876) (lf 974931) (lf 974931))) (node (node (lf 120409073885339) (lf 1080963975187660854) (lf 120409073885339) (lf 120409073885339)) (node (lf 96111964126363120197550110) (lf 7084387488397454164012) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 16711950553) (lf 8634031101774372962380) (lf 16711950553) (lf 16711950553)) (node (lf 3514795) (lf 7969930273233320935450) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 8560226107782356140102) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 9150359765465805717532) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259986953) (lf 7896125296833490157620) (lf 57729259986953) (lf 57729259986953)) (node (lf 15504007331) (lf 909831586185822270) (lf 15504007331) (lf 15504007331))) (node (node (lf 385041) (lf 3473779) (lf 385041) (lf 385041)) (node (lf 12819226795) (lf 136350985551916) (lf 12819226795) (lf 12819226795)) (node (lf 1712335) (lf 7896161326730020814902) (lf 1712335) (lf 1712335)) (node (lf 7315742765) (lf 6493920523659648335884) (lf 7315742765) (lf 7315742765))) (node (node (lf 14295408787) (lf 16107266160) (lf 14295408787) (lf 14295408787)) (node (lf 135802505322663) (lf 119860995244116) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232775720983) (lf 8265105220901695832128) (lf 52232775720983) (lf 52232775720983)) (node (lf 958517) (lf 6125012669280108625942) (lf 958517) (lf 958517))) (node (node (lf 121506572230797) (lf 1053947875249963072) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819292319) (lf 963864884029227052) (lf 12819292319) (lf 12819292319)) (node (lf 122610245001371) (lf 8634040113371674230868) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326223) (lf 7453250308979743342630) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221666949) (lf 3178833) (lf 13221666949) (lf 13221666949)) (node (lf 90068884532267569981440010) (lf 8043600157037493141532) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129206509478091) (lf 8486466143189543338036) (lf 129206509478091) (lf 129206509478091)) (node (lf 1892455) (lf 7453151213295266594824) (lf 1892455) (lf 1892455))) (node (node (lf 1695883) (lf 3473789) (lf 1695883) (lf 1695883)) (node (lf 132504104607917) (lf 12214403126) (lf 132504104607917) (lf 132504104607917)) (node (lf 123709085573325) (lf 9150566945342316298294) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175161551) (lf 7453178237092054122508) (lf 16175161551) (lf 16175161551))) (node (node (lf 10256777044238822162438) (lf 819754097556504628) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1531963) (lf 136354072559706) (lf 1531963) (lf 1531963)) (node (lf 118211661586583) (lf 9150666030031676768320) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781943) (lf 7969849206241004863510) (lf 16577781943) (lf 16577781943))) (node (node (lf 1826975) (lf 1080976070084001868) (lf 1826975) (lf 1826975)) (node (lf 15235326147) (lf 8634058105779951190060) (lf 15235326147) (lf 15235326147)) (node (lf 8265136760400524181660) (lf 9150593984532266614870) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3440925) (lf 7674755353052736733222) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1188989885118226438) (lf 3391835) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 24741897609229) (lf 8486367050803601473564) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 7084387493895012302902) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781959) (lf 7674593206973476683784) (lf 16577781959) (lf 16577781959))) (node (node (lf 1187981) (lf 1008892087766876188) (lf 1187981) (lf 1187981)) (node (lf 12148170899) (lf 123157785346106) (lf 12148170899) (lf 12148170899)) (node (lf 6107586627) (lf 7822338323837052616762) (lf 6107586627) (lf 6107586627)) (node (lf 1657386792527921232) (lf 7453367388276404027404) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1220745) (lf 837769595309211702) (lf 1220745) (lf 1220745)) (node (lf 102816283967642) (lf 7896017206044386557996) (lf 102816283967642) (lf 102816283967642)) (node (lf 66526963769431) (lf 1117010363385823304) (lf 66526963769431) (lf 66526963769431)) (node (lf 1711434936395595836) (lf 7969741122048971030554) (lf 1711434936395595836) (lf 1711434936395595836))) (node (node (lf 1581201) (lf 1053962168901124186) (lf 1581201) (lf 1581201)) (node (lf 14295801989) (lf 8633895980591412068404) (lf 14295801989) (lf 14295801989)) (node (lf 14967070935) (lf 765688910319009804) (lf 14967070935) (lf 14967070935)) (node (lf 3244331) (lf 8560199070791429079082) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 155653) (lf 3457325) (lf 7305793455477668479024) (lf 155653)) (node (lf 2617548835) (lf 1117015861950873696) (lf 2617548835) (lf 2617548835)) (node (lf 47834057990211) (lf 7822257255745224917044) (lf 47834057990211) (lf 47834057990211)) (node (lf 14967038111) (lf 936825696562053132) (lf 14967038111) (lf 14967038111))) (node (node (lf 352267) (lf 3162463) (lf 352267) (lf 352267)) (node (lf 90673421238059478307651620) (lf 1008892084880998428) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724082885) (lf 8855274924974350483510) (lf 114912724082885) (lf 114912724082885)) (node (lf 1908841) (lf 7305703361494888349704) (lf 1908841) (lf 1908841))) (node (node (lf 14026940553) (lf 11543830572) (lf 14026940553) (lf 14026940553)) (node (lf 12550824083) (lf 12885491776) (lf 12550824083) (lf 12550824083)) (node (lf 14698602707) (lf 8634058113476532584506) (lf 14698602707) (lf 14698602707)) (node (lf 16175145169) (lf 7674755338759085572108) (lf 16175145169) (lf 16175145169))) (node (node (lf 1269787) (lf 918834388870463542) (lf 1269787) (lf 1269787)) (node (lf 4094124061) (lf 9150395803058917769260) (lf 4094124061) (lf 4094124061)) (node (lf 66526963769417) (lf 1117012562409111624) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577716415) (lf 7453340374375221149722) (lf 16577716415) (lf 16577716415)))) (node (node (node (lf 1335431) (lf 3473723) (lf 7969903271426765963326) (lf 1335431)) (node (lf 1315075282931302404) (lf 126454307012636) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1035945575865442438) (lf 9150449850652492824628) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1013431976714764496) (lf 909818392448942118) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 95118293049477) (lf 3457387) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719403) (lf 102266124582956) (lf 3288719403) (lf 3288719403)) (node (lf 8707854109071898083468) (lf 1053942375476953142) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 109412288167125515646877738) (lf 7674755336560062316552) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 14161240211) (lf 14362435670) (lf 14161240211) (lf 14161240211)) (node (lf 4228309015) (lf 15704342600) (lf 4228309015) (lf 4228309015)) (node (lf 121510599237781) (lf 7896125303430559924288) (lf 121510599237781) (lf 121510599237781)) (node (lf 679987) (lf 7305793440084505690132) (lf 679987) (lf 679987))) (node (node (lf 8043618172539944263818) (lf 1053944576715079738) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115691405487) (lf 7527136367765052981292) (lf 106115691405487) (lf 106115691405487)) (node (lf 12765696389844703002698) (lf 8855419052257054507084) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3293449) (lf 7969759141945038684196) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630618117) (lf 3260743) (lf 8560262138778398425162) (lf 4630618117)) (node (lf 127005875364007) (lf 7527082315773431414812) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166948361) (lf 8855355988668131672116) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906660549) (lf 936859781019861066) (lf 15906660549) (lf 15906660549))) (node (node (lf 385055) (lf 3408249) (lf 385055) (lf 385055)) (node (lf 1450033) (lf 112162266251316) (lf 1450033) (lf 1450033)) (node (lf 1695943) (lf 9150539923744552026166) (lf 1695943) (lf 1695943)) (node (lf 1941739) (lf 7674512144379207122956) (lf 1941739) (lf 1941739))) (node (node (lf 14295474325) (lf 864785695783780396) (lf 14295474325) (lf 14295474325)) (node (lf 1107986125593821334) (lf 136353669906516) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 52232641372183) (lf 8265123235300205346880) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798679) (lf 7453223278585886048278) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302559) (lf 117656804573256) (lf 1302559) (lf 1302559)) (node (lf 1441187619047702576) (lf 7822338316140471222316) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 999919527894007962) (lf 9150566961834990714964) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211543) (lf 7305766428382346068006) (lf 3211543) (lf 3211543)))) (node (node (node (lf 319495) (lf 3424597) (lf 319495) (lf 319495)) (node (lf 129205167055019) (lf 7084387479601361141788) (lf 129205167055019) (lf 129205167055019)) (node (lf 129207314768067) (lf 8486484157588052852788) (lf 129207314768067) (lf 129207314768067)) (node (lf 13208400238713586335782) (lf 7453160220494521352200) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 1695903) (lf 10470088732) (lf 1695903) (lf 1695903)) (node (lf 1080961229026328720) (lf 123157516910646) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1080987069898670284) (lf 8855491097756464660534) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1974447) (lf 7453232280287582666764) (lf 1974447) (lf 1974447))) (node (node (lf 12282224791) (lf 918833289090400308) (lf 12282224791) (lf 12282224791)) (node (lf 32439015923739) (lf 128658296356966) (lf 32439015923739) (lf 32439015923739)) (node (lf 9076798002144061571270) (lf 1117004865827602504) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775456473) (lf 7453376400973216923670) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14966579351) (lf 1008922874092453972) (lf 14966579351) (lf 14966579351)) (node (lf 15235375299) (lf 8855491092258906521644) (lf 15235375299) (lf 15235375299)) (node (lf 53332690001999) (lf 8855446081551400173658) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195173) (lf 8560262118987189125158) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 286731) (lf 3244337) (lf 7674737344151785357360) (lf 286731)) (node (lf 11208532131) (lf 1117024658312331376) (lf 11208532131) (lf 11208532131)) (node (lf 98530627489893313900199942) (lf 8633913994989921583156) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1585320401457315920) (lf 936830094608564244) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1400971) (lf 3408225) (lf 1400971) (lf 1400971)) (node (lf 97318390292645) (lf 9150503880653881835548) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793849485) (lf 7822284278442500816950) (lf 121509793849485) (lf 121509793849485)) (node (lf 66528037642313) (lf 7305766411889671651336) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1204243) (lf 12214919222) (lf 1204243) (lf 1204243)) (node (lf 4094074901) (lf 119859653066816) (lf 4094074901) (lf 4094074901)) (node (lf 14698569875) (lf 9150639005135377612858) (lf 14698569875) (lf 14698569875)) (node (lf 132506789224625) (lf 8560226075896518934540) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 85231410240267290920763402) (lf 963870385144250422) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4094074925) (lf 7527091331768779194412) (lf 4094074925) (lf 4094074925)) (node (lf 123709622509781) (lf 1053968763756265544) (lf 123709622509781) (lf 123709622509781)) (node (lf 3187075) (lf 7453376403172240179226) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597579) (lf 3211583) (lf 7969885260326791331908) (lf 1597579)) (node (lf 99517413499013) (lf 6715389547731715719196) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259987013) (lf 981883680853655604) (lf 57729259987013) (lf 57729259987013)) (node (lf 6913024035) (lf 891809491497566256) (lf 6913024035) (lf 6913024035))) (node (node (lf 6346382602072256233604) (lf 3441009) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243499) (lf 116559775957036) (lf 4228243499) (lf 4228243499)) (node (lf 6376005711) (lf 7896125297933001785398) (lf 6376005711) (lf 6376005711)) (node (lf 15772442795) (lf 8560226073697495678984) (lf 15772442795) (lf 15772442795))) (node (node (lf 46731190509573) (lf 15033524320) (lf 46731190509573) (lf 46731190509573)) (node (lf 34638307680295) (lf 119860458373196) (lf 34638307680295) (lf 34638307680295)) (node (lf 990910679573217428) (lf 8855355995265201438784) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2023603) (lf 7674737328758622568468) (lf 2023603) (lf 2023603))) (node (node (lf 15944730714125) (lf 954868683447631936) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575599) (lf 8265006130714777223212) (lf 12953575599) (lf 12953575599)) (node (lf 122610379350219) (lf 9150593979034708475980) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244301) (lf 7453367401470543560740) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000343173) (lf 3457353) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981531652230) (lf 8633886960198017777692) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729796874249) (lf 8265096207105371308084) (lf 57729796874249) (lf 57729796874249)) (node (lf 15637979301) (lf 1044949471014486096) (lf 15637979301) (lf 15637979301))) (node (node (lf 1187979) (lf 3506553) (lf 1187979) (lf 1187979)) (node (lf 11215908654132681342992) (lf 123157382692916) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53331750395977) (lf 8634040096878999814198) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175177933) (lf 5682272791614206427148) (lf 16175177933) (lf 16175177933))) (node (node (lf 99516339626117) (lf 963864887586111532) (lf 99516339626117) (lf 99516339626117)) (node (lf 8120623157) (lf 128657222615126) (lf 8120623157) (lf 8120623157)) (node (lf 119311441748119) (lf 8486511185782886891584) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130791) (lf 7453250300183650320406) (lf 16712130791) (lf 16712130791))) (node (node (lf 4228112407) (lf 126452897726536) (lf 4228112407) (lf 4228112407)) (node (lf 4765294659) (lf 8855355984270085161004) (lf 4765294659) (lf 4765294659)) (node (lf 14832853149) (lf 9150621005030519259220) (lf 14832853149) (lf 14832853149)) (node (lf 3326231) (lf 7453367402570055188518) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1368199) (lf 3359063) (lf 1368199) (lf 1368199)) (node (lf 8633913990596238000266) (lf 8855274910680699322396) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8634058123378647646346) (lf 8634085131775761973300) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15638257863) (lf 7453178234893030866952) (lf 15638257863) (lf 15638257863))) (node (node (lf 1140957193) (lf 819740903416971292) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 136351656640566) (lf 1466419) (lf 1466419)) (node (lf 1080987069898670224) (lf 7822284280641524072506) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1925295) (lf 7674611223571009454092) (lf 1925295) (lf 1925295))) (node (node (lf 7896026205551422750854) (lf 981883683873701940) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015911276715) (lf 136355146301546) (lf 105015911276715) (lf 105015911276715)) (node (lf 9076798002144061472918) (lf 1053958868151468104) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712007896) (lf 8560199059796312801302) (lf 16712007896) (lf 16712007896))) (node (node (lf 1581215) (lf 1008923973604081750) (lf 1581215) (lf 1581215)) (node (lf 46734412161093) (lf 819754093060210740) (lf 46734412161093) (lf 46734412161093)) (node (lf 12913148743045081579550) (lf 9150639022727563657306) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3211559) (lf 7674728333653995716650) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548899) (lf 3522869) (lf 7969930285327948841008) (lf 548899)) (node (lf 11476983971) (lf 102265050841116) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768159698950) (lf 7527136372163099492404) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123710025212113) (lf 909811794976522266) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 80999653353768227677749252) (lf 3514795) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577741) (lf 9150548916650155622428) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323533) (lf 8486367065097252634678) (lf 130306155323533) (lf 130306155323533)) (node (lf 16712081641) (lf 7453367386077380771848) (lf 16712081641) (lf 16712081641))) (node (node (lf 10134659219) (lf 12886007872) (lf 10134659219) (lf 10134659219)) (node (lf 12148162724) (lf 131954281152576) (lf 12148162724) (lf 12148162724)) (node (lf 12544308436063486623812) (lf 963875879145504832) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 958547) (lf 7453178241490100633620) (lf 958547) (lf 958547))) (node (node (lf 102815008792731) (lf 1035927978913873974) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738356244535) (lf 8264961094718503436332) (lf 35738356244535) (lf 35738356244535)) (node (lf 16711885015) (lf 1117024657037197384) (lf 16711885015) (lf 16711885015)) (node (lf 3293443) (lf 7969903251635556663322) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 8560262135479863541828) (lf 7158066364012550996100)) (node (lf 810742502000967812) (lf 7527046286976412385308) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535120453641) (lf 1080962874132201524) (lf 44535120453641) (lf 44535120453641)) (node (lf 1859747) (lf 972874284790382640) (lf 1859747) (lf 1859747))) (node (node (lf 7527046286980775231620) (lf 3359091) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819243183) (lf 126455380754476) (lf 12819243183) (lf 12819243183)) (node (lf 14027448523) (lf 8633995060882726027318) (lf 14027448523) (lf 14027448523)) (node (lf 1941613) (lf 6051198665889813790732) (lf 1941613) (lf 1941613))) (node (node (lf 10182981046450943836164) (lf 16107044871) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105015642841255) (lf 131955086458956) (lf 105015642841255) (lf 105015642841255)) (node (lf 1761367) (lf 8486457142587358347328) (lf 1761367) (lf 1761367)) (node (lf 135255098540210) (lf 7969930269934786052116) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1279055281468375052) (lf 1008911878707740736) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 12819325103) (lf 9150449846254446313516) (lf 12819325103) (lf 12819325103)) (node (lf 121510733373595) (lf 9150666036628746534988) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244303) (lf 8191264186018032074788) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074117765) (lf 3457357) (lf 11074117765) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 7084369465202851627036) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829979623499) (lf 9150539922645040398388) (lf 58829979623499) (lf 58829979623499)) (node (lf 127558517031076) (lf 7453115184498247565320) (lf 127558517031076) (lf 127558517031076))) (node (node (lf 1695889) (lf 3391869) (lf 1695889) (lf 1695889)) (node (lf 132503030849709) (lf 136351522422836) (lf 132503030849709) (lf 132503030849709)) (node (lf 101553310987325458780586000) (lf 8486484158687564480566) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 15906480301) (lf 8191029985643268849676) (lf 15906480301) (lf 15906480301))) (node (node (lf 1237015) (lf 1080958477897957420) (lf 1237015) (lf 1237015)) (node (lf 171531867439156) (lf 126458467762266) (lf 171531867439156) (lf 171531867439156)) (node (lf 135804250415255) (lf 8634112159970596012096) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023639) (lf 7453277321781414592534) (lf 2023639) (lf 2023639))) (node (node (lf 1302683) (lf 981896878281670732) (lf 1302683) (lf 1302683)) (node (lf 13356277955) (lf 9150539918246993887276) (lf 13356277955) (lf 13356277955)) (node (lf 14832804045) (lf 9150566962934502342742) (lf 14832804045) (lf 14832804045)) (node (lf 3277083) (lf 7674737338654227218470) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9740205138888510980100) (lf 3277145) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 33538393350187) (lf 7822284264148849655836) (lf 33538393350187) (lf 33538393350187)) (node (lf 44535388921869) (lf 8855491096656953032756) (lf 44535388921869) (lf 44535388921869)) (node (lf 15504007367) (lf 7231871349203642138632) (lf 15504007367) (lf 15504007367))) (node (node (lf 5435957257) (lf 954848892238331932) (lf 5435957257) (lf 5435957257)) (node (lf 12282405043) (lf 116560715481146) (lf 12282405043) (lf 12282405043)) (node (lf 6107603027) (lf 9150449853951027707962) (lf 6107603027) (lf 6107603027)) (node (lf 1974385) (lf 7674638245168773726220) (lf 1974385) (lf 1974385))) (node (node (lf 1237129) (lf 1080962875676033076) (lf 1237129) (lf 1237129)) (node (lf 104466155454634) (lf 810742495758942252) (lf 104466155454634) (lf 104466155454634)) (node (lf 48934106603593) (lf 1008923970718318664) (lf 48934106603593) (lf 48934106603593)) (node (lf 1007725) (lf 6272640667264605274138) (lf 1007725) (lf 1007725))) (node (node (lf 1843357) (lf 1117010364392734806) (lf 1843357) (lf 1843357)) (node (lf 14295867589) (lf 8043600170231632674868) (lf 14295867589) (lf 14295867589)) (node (lf 15101321431) (lf 9150666053121420951658) (lf 15101321431) (lf 15101321431)) (node (lf 3326247) (lf 7674755355251759988778) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204357) (lf 3309881) (lf 7453367415764194721854) (lf 1204357)) (node (lf 15235113123) (lf 116558702215196) (lf 15235113123) (lf 15235113123)) (node (lf 127008023109831) (lf 8265006135112823734324) (lf 127008023109831) (lf 127008023109831)) (node (lf 123709890961617) (lf 909817292937314340) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 95117487743109) (lf 3309929) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062946280693907596) (lf 9150638988642703196188) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8117504253868195217548) (lf 954863182198407222) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 58830516477995) (lf 7453376393276635529224) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 10403111059) (lf 13691314252) (lf 10403111059) (lf 10403111059)) (node (lf 1499191) (lf 14362001480) (lf 1499191) (lf 1499191)) (node (lf 119311307530437) (lf 1053947873035092032) (lf 119311307530437) (lf 119311307530437)) (node (lf 974899) (lf 7453250299084138692628) (lf 974899) (lf 974899))) (node (node (lf 120409073901723) (lf 1116992772206690358) (lf 120409073901723) (lf 120409073901723)) (node (lf 11732417495893935570990) (lf 837764093523214380) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 1117015867454570708) (lf 9150539935839179931724) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3178761) (lf 8560226083593100328986) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483101701) (lf 3457347) (lf 8191327255104513048646) (lf 2483101701)) (node (lf 10847144912193109417990) (lf 6715425576528734748700) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 48933703852101) (lf 8043699249423435006004) (lf 48933703852101) (lf 48933703852101)) (node (lf 15772442819) (lf 909831586588475454) (lf 15772442819) (lf 15772442819))) (node (node (lf 647185) (lf 3506547) (lf 647185) (lf 647185)) (node (lf 1433771) (lf 100067638165556) (lf 1433771) (lf 1433771)) (node (lf 13893198023) (lf 8043735279319965663286) (lf 13893198023) (lf 13893198023)) (node (lf 7584194637) (lf 7010429357724455305228) (lf 7584194637) (lf 7584194637))) (node (node (lf 99516339626131) (lf 16644104312) (lf 99516339626131) (lf 99516339626131)) (node (lf 135801968320663) (lf 123159530176596) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106488855) (lf 8486466149786613104704) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 6272586621870053474326) (lf 2023543) (lf 2023543))) (node (node (lf 10537312397) (lf 1080969472745799744) (lf 10537312397) (lf 10537312397)) (node (lf 7084410014100092207262) (lf 1008900880974020652) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 999920078253867210) (lf 8855401042256591503444) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3178773) (lf 7674611237864660615206) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221798021) (lf 3244369) (lf 13221798021) (lf 13221798021)) (node (lf 102816082665643) (lf 8264961085922410414108) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410282221763) (lf 8634040095779488186420) (lf 120410282221763) (lf 120410282221763)) (node (lf 57731273252903) (lf 7674512142180183867400) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1302663) (lf 3506557) (lf 1302663) (lf 1302663)) (node (lf 132503030833297) (lf 112162400469046) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178595533) (lf 8634085132875273601078) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175161519) (lf 7969687071156861091852) (lf 16175161519) (lf 16175161519))) (node (node (lf 10256777044239291965446) (lf 864790093561856052) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 34638710399003) (lf 126458870415456) (lf 34638710399003) (lf 34638710399003)) (node (lf 135804653068487) (lf 954875276826345544) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577650871) (lf 8191210135125922136086) (lf 16577650871) (lf 16577650871))) (node (node (lf 10671579287) (lf 1117004867103031372) (lf 10671579287) (lf 10671579287)) (node (lf 13624729795) (lf 9150566939844758159404) (lf 13624729795) (lf 13624729795)) (node (lf 1826911) (lf 9150621006130030886998) (lf 1826911) (lf 1826911)) (node (lf 3490077) (lf 7969903258232626429990) (lf 3490077) (lf 3490077)))) (node (node (node (lf 79174032212100) (lf 3440987) (lf 79174032212100) (lf 79174032212100)) (node (lf 59926403964965) (lf 8633941003393546321948) (lf 59926403964965) (lf 59926403964965)) (node (lf 12249124497688531386436) (lf 7822257256844736544822) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16577781927) (lf 7969741112153366380552) (lf 16577781927) (lf 16577781927))) (node (node (lf 11879456909) (lf 1053928083772227612) (lf 11879456909) (lf 11879456909)) (node (lf 12550856883) (lf 126456320278586) (lf 12550856883) (lf 12550856883)) (node (lf 14430150867) (lf 9150503897146556252218) (lf 14430150867) (lf 14430150867)) (node (lf 1657386792527921200) (lf 7674728317161321299980) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 1777813) (lf 864791193073483830) (lf 1777813) (lf 1777813)) (node (lf 855786745484361882) (lf 8043591158634331406380) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66526426882121) (lf 1008926169741606984) (lf 66526426882121) (lf 66526426882121)) (node (lf 1941725) (lf 8191102050933888303130) (lf 1941725) (lf 1941725))) (node (node (lf 1843345) (lf 1080983766665396314) (lf 1843345) (lf 1843345)) (node (lf 954875284410613892) (lf 8855256909476329340980) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 122610245099679) (lf 792710508083281932) (lf 122610245099679) (lf 122610245099679)) (node (lf 3260715) (lf 7969930282029413957674) (lf 3260715) (lf 3260715)))))) (node (node (node (node (node (lf 286725) (lf 3522861) (lf 7453367408067613327408) (lf 286725)) (node (lf 2885984291) (lf 1117015862219309152) (lf 2885984291) (lf 2885984291)) (node (lf 56630151012419) (lf 7896044232040197341236) (lf 56630151012419) (lf 56630151012419)) (node (lf 8265145767599913156766) (lf 972854493581082636) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 614411) (lf 3277151) (lf 614411) (lf 614411)) (node (lf 90673421238059478307651596) (lf 1053928081825792028) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121509793849541) (lf 9150422830154240180278) (lf 121509793849541) (lf 121509793849541)) (node (lf 66528037642343) (lf 7453277314084833198088) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1450129) (lf 11543863340) (lf 1450129) (lf 1450129)) (node (lf 6863008549520194945170) (lf 112163071557696) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14430134467) (lf 9150566947541339553850) (lf 14430134467) (lf 14430134467)) (node (lf 16175145137) (lf 7969903243938975268876) (lf 16175145137) (lf 16175145137))) (node (node (lf 32437673631771) (lf 954863185621057590) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362575925) (lf 6863008545114027376684) (lf 4362575925) (lf 4362575925)) (node (lf 12691792317210438565960) (lf 1053965465221333064) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1827007) (lf 7969849208440028119066) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1597575) (lf 3506491) (lf 8560199081786545356862) (lf 1597575)) (node (lf 1315079680977813508) (lf 131951865233436) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 8486466157489704943750) (lf 918833285130944564) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1859683) (lf 972868787232243750) (lf 1859683) (lf 1859683))) (node (node (lf 112710479093893) (lf 3285391) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719399) (lf 105564659515436) (lf 3288719399) (lf 3288719399)) (node (lf 1695823) (lf 1080963973643829302) (lf 1695823) (lf 1695823)) (node (lf 15906726091) (lf 7969903241739952013320) (lf 15906726091) (lf 15906726091))) (node (node (lf 7748434236364146507923) (lf 14630838362) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691307031) (lf 16107044936) (lf 3691307031) (lf 3691307031)) (node (lf 119311307415701) (lf 8265060184905422045248) (lf 119311307415701) (lf 119311307415701)) (node (lf 111830139851395718072385586) (lf 7453367392674450538516) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 8043618171440365453450) (lf 1116994971498381370) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115691405471) (lf 7822284272944942678060) (lf 106115691405471) (lf 106115691405471)) (node (lf 12765696389844703002650) (lf 9150566957436944203852) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3326217) (lf 7453277329477995986980) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483200005) (lf 3293511) (lf 8560262142076933308496) (lf 2483200005)) (node (lf 819750800901554310) (lf 7822230220953321111580) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259970569) (lf 9150503893848021368884) (lf 57729259970569) (lf 57729259970569)) (node (lf 15235326117) (lf 972888578441543754) (lf 15235326117) (lf 15235326117))) (node (node (lf 647199) (lf 3424633) (lf 647199) (lf 647199)) (node (lf 35737416622125) (lf 116560312827956) (lf 35737416622125) (lf 35737416622125)) (node (lf 1827023) (lf 8043744286519220420662) (lf 1827023) (lf 1827023)) (node (lf 15906726093) (lf 7969660049559096819724) (lf 15906726093) (lf 15906726093))) (node (node (lf 12147925125) (lf 94567328710700) (lf 12147925125) (lf 12147925125)) (node (lf 1107989974220062870) (lf 119861129461846) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 103367511432038939215151174) (lf 8486484164185122619456) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986798647) (lf 7305658333195195957270) (lf 7986798647) (lf 7986798647))) (node (node (lf 2080595991) (lf 117657073008712) (lf 2080595991) (lf 2080595991)) (node (lf 12953575601) (lf 8043699245025388494892) (lf 12953575601) (lf 12953575601)) (node (lf 15101305051) (lf 8634085149367948017748) (lf 15101305051) (lf 15101305051)) (node (lf 3227927) (lf 7453340380972290916390) (lf 3227927) (lf 3227927)))) (node (node (node (lf 581639) (lf 3473749) (lf 581639) (lf 581639)) (node (lf 129205167022243) (lf 837755297430192156) (lf 129205167022243) (lf 129205167022243)) (node (lf 8043708269824413548682) (lf 8634058110177997701172) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 108203214755541699262988326) (lf 7674521149379438624776) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1695919) (lf 10470121500) (lf 1695919) (lf 1695919)) (node (lf 8855301943827497320592) (lf 126456051843126) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1008921229322190992) (lf 9150639002936354357302) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1925351) (lf 8191102043237306908684) (lf 1925351) (lf 1925351))) (node (node (lf 14429708439) (lf 918833289358835764) (lf 14429708439) (lf 14429708439)) (node (lf 94905178124558541550665770) (lf 131956831289446) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8191327264458147414166) (lf 963886874261880904) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712122600) (lf 7674737329858134196246) (lf 16712122600) (lf 16712122600))) (node (node (lf 14966841503) (lf 1053958870366240852) (lf 14966841503) (lf 14966841503)) (node (lf 8338874188302428700867) (lf 9150638997438796218412) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690001951) (lf 9150593986731289870426) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227941) (lf 7453277332776530870314) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548875) (lf 3309873) (lf 7969885249331675054128) (lf 548875)) (node (lf 11476967587) (lf 94568469331996) (lf 11476967587) (lf 11476967587)) (node (lf 98531217785703672605851654) (lf 8855274923874838855732) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 193520556818520) (lf 972858891627593748) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 1663115) (lf 3440993) (lf 1663115) (lf 1663115)) (node (lf 95119232770189) (lf 8634031075386093895708) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301381) (lf 7896071254737473241142) (lf 121510062301381) (lf 121510062301381)) (node (lf 1621361843598311496) (lf 7453340364479616499720) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 1543675923) (lf 12214951990) (lf 1543675923) (lf 1543675923)) (node (lf 3557072917) (lf 123158187999296) (lf 3557072917) (lf 3557072917)) (node (lf 8043744303020015894674) (lf 9150666026733141884986) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1085497268139327664) (lf 8560262104693537964044) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 85232590831888008332066826) (lf 981884783385329718) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4094074909) (lf 7822239236948668891180) (lf 4094074909) (lf 4094074909)) (node (lf 136903762043093) (lf 1080990361923141704) (lf 136903762043093) (lf 136903762043093)) (node (lf 3195139) (lf 7674737332057157451802) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335443) (lf 3244351) (lf 8560181070686570725444) (lf 1335443)) (node (lf 12148121765) (lf 6862963500321660567580) (lf 12148121765) (lf 12148121765)) (node (lf 40136939708425) (lf 1008905279020531764) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892579) (lf 909823889604427824) (lf 1892579) (lf 1892579))) (node (node (lf 7526974222789667537028) (lf 3457393) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228243495) (lf 117659287601196) (lf 4228243495) (lf 4228243495)) (node (lf 5302214727) (lf 8043699250522946633782) (lf 5302214727) (lf 5302214727)) (node (lf 15772246187) (lf 8560262102494514708488) (lf 15772246187) (lf 15772246187))) (node (node (lf 46732801187861) (lf 15436144742) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638307581975) (lf 123158993305676) (lf 34638307581975) (lf 34638307581975)) (node (lf 972894631594852500) (lf 9150503900445091135552) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1859795) (lf 7969885233938512265236) (lf 1859795) (lf 1859795))) (node (node (lf 1279055281468424212) (lf 963875882433953856) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 12953575583) (lf 8486367059599694495788) (lf 12953575583) (lf 12953575583)) (node (lf 122610379350171) (lf 9150621000632472748108) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293453) (lf 7453376408669798318116) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074084997) (lf 3342667) (lf 11074084997) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 8855247889082935050268) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745161) (lf 8486457135990288580660) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906414757) (lf 999917872787210328) (lf 15906414757) (lf 15906414757))) (node (node (lf 1187975) (lf 3187075) (lf 1187975) (lf 1187975)) (node (lf 11216124826914795126800) (lf 126455917625396) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62127843418185) (lf 8855401025763917086774) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175177901) (lf 6272568601973985820684) (lf 16175177901) (lf 16175177901))) (node (node (lf 117110136348821) (lf 981879286095626284) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120705079) (lf 131955757547606) (lf 8120705079) (lf 8120705079)) (node (lf 122610110881991) (lf 8634085138372831739968) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712130775) (lf 7674611229068567592982) (lf 16712130775) (lf 16712130775))) (node (node (lf 6375596055) (lf 136348770959432) (lf 6375596055) (lf 6375596055)) (node (lf 5033746499) (lf 9150503889449974857772) (lf 5033746499) (lf 5033746499)) (node (lf 15101305045) (lf 8855491114249139077204) (lf 15101305045) (lf 15101305045)) (node (lf 3162395) (lf 7674728331454972461094) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1630343) (lf 3408215) (lf 1630343) (lf 1630343)) (node (lf 8633913991695749628042) (lf 9150422815860589019164) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634058124478159274122) (lf 8855446060660679245876) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15638257831) (lf 7674539163777948139528) (lf 15638257831) (lf 15638257831))) (node (node (lf 3288473613) (lf 864776899690758172) (lf 3288473613) (lf 3288473613)) (node (lf 3691421747) (lf 105565599039546) (lf 3691421747) (lf 3691421747)) (node (lf 1080987069898653840) (lf 8043645209526441345082) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1892559) (lf 7969759128750899150860) (lf 1892559) (lf 1892559))) (node (node (lf 1237141) (lf 1008905281906409524) (lf 1237141) (lf 1237141)) (node (lf 105015911276699) (lf 136355548954736) (lf 105015911276699) (lf 105015911276699)) (node (lf 9076798001593970114710) (lf 1080980466318344264) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007723) (lf 8560226081394077073430) (lf 1007723) (lf 1007723))) (node (node (lf 15101075615) (lf 1035945571099918422) (lf 15101075615) (lf 15101075615)) (node (lf 117111747289283) (lf 7527091336166825705524) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025195735) (lf 9150621011627589025888) (lf 123710025195735) (lf 123710025195735)) (node (lf 3227943) (lf 7969876238833885413418) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 8560226095687728234544) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 105563585773596) (lf 12013854883) (lf 12013854883)) (node (lf 118211393151171) (lf 7822284277342989189172) (lf 118211393151171) (lf 118211393151171)) (node (lf 123710025179345) (lf 909811795379175450) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 81000833945388945089052676) (lf 3539297) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130303739076749) (lf 8855446047466539712540) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793800333) (lf 8633941017687197483062) (lf 121509793800333) (lf 121509793800333)) (node (lf 136355549880550) (lf 7674728314962298044424) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 10403094675) (lf 12886040640) (lf 10403094675) (lf 10403094675)) (node (lf 12148162708) (lf 136352327729216) (lf 12148162708) (lf 12148162708)) (node (lf 12544308436063486623764) (lf 981890277923422272) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1007735) (lf 7969687075554907602964) (lf 1007735) (lf 1007735))) (node (node (lf 120407194837147) (lf 1053942377423388726) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638576148527) (lf 8633895976193365557292) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101272277) (lf 7896161338824648720460) (lf 15101272277) (lf 15101272277)) (node (lf 3318163) (lf 8191264180520473935898) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1089541) (lf 3408193) (lf 7674755370644922777670) (lf 1089541)) (node (lf 1368103) (lf 8633850931400998748188) (lf 1368103) (lf 1368103)) (node (lf 57730333745223) (lf 1116991671688036404) (lf 57730333745223) (lf 57730333745223)) (node (lf 15772475619) (lf 1044931878828441648) (lf 15772475619) (lf 15772475619))) (node (node (lf 139275) (lf 3391859) (lf 139275) (lf 139275)) (node (lf 1450159) (lf 128654404042796) (lf 1450159) (lf 1450159)) (node (lf 14027448519) (lf 8855355989767643299894) (lf 14027448519) (lf 14027448519)) (node (lf 7584194667) (lf 6124985642184786214924) (lf 7584194667) (lf 7584194667))) (node (node (lf 10182981059645083369476) (lf 16107233392) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 100617327796375) (lf 136353133035596) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106587159) (lf 8634031095177303195712) (lf 48934106587159) (lf 48934106587159)) (node (lf 991349) (lf 8560226080294565445652) (lf 991349) (lf 991349))) (node (node (lf 10537361557) (lf 1008911878976176192) (lf 10537361557) (lf 10537361557)) (node (lf 12819325087) (lf 918828887084433452) (lf 12819325087) (lf 12819325087)) (node (lf 122610245066955) (lf 8043744303011894837332) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260687) (lf 7969930278730879074340) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13221601413) (lf 3490125) (lf 13221601413) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 819740898920677404) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291233317385788735498) (lf 8043744285419708792884) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 129757540286628) (lf 7231790284410349322248) (lf 129757540286628) (lf 129757540286628))) (node (node (lf 1302667) (lf 3416479) (lf 1302667) (lf 1302667)) (node (lf 132504104607919) (lf 102266795671606) (lf 132504104607919) (lf 132504104607919)) (node (lf 101553901283135817486237712) (lf 8634058111277509328950) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175161575) (lf 6272586616372495335436) (lf 16175161575) (lf 16175161575))) (node (node (lf 10256632915856606773254) (lf 1116987274916986924) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 171531867521078) (lf 128657491050586) (lf 171531867521078) (lf 171531867521078)) (node (lf 122609976631495) (lf 8855491103254022799424) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023607) (lf 8191147084731138834454) (lf 2023607) (lf 2023607))) (node (node (lf 1302679) (lf 1008918476045942860) (lf 1302679) (lf 1302679)) (node (lf 13624713411) (lf 8634040091381441675308) (lf 13624713411) (lf 13624713411)) (node (lf 14832803997) (lf 8634085150467459645526) (lf 14832803997) (lf 14832803997)) (node (lf 3293467) (lf 7969885243834116915238) (lf 3293467) (lf 3293467)))) (node (node (node (lf 9740205138888510980100) (lf 3342681) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055131661) (lf 8043645193033766928412) (lf 26941055131661) (lf 26941055131661)) (node (lf 42336231399437) (lf 9150639001836842729524) (lf 42336231399437) (lf 42336231399437)) (node (lf 15504007335) (lf 7305658325498614562824) (lf 15504007335) (lf 15504007335))) (node (node (lf 5436219409) (lf 963856091493089308) (lf 5436219409) (lf 5436219409)) (node (lf 12550840499) (lf 117660227125306) (lf 12550840499) (lf 12550840499)) (node (lf 5704933443) (lf 954865381221662778) (lf 5704933443) (lf 5704933443)) (node (lf 62129722695761) (lf 7969786150348663422988) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1777815) (lf 1116991672695062580) (lf 1777815) (lf 1777815)) (node (lf 104466155454618) (lf 7527082324569524437036) (lf 104466155454618) (lf 104466155454618)) (node (lf 66526426882133) (lf 1053959967663112264) (lf 66526426882133) (lf 66526426882133)) (node (lf 1007677) (lf 7453232287984164061210) (lf 1007677) (lf 1007677))) (node (node (lf 12953297041) (lf 1117010364661170262) (lf 12953297041) (lf 12953297041)) (node (lf 117111747289221) (lf 8264961099116549947444) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101321423) (lf 666609718516678668) (lf 15101321423) (lf 15101321423)) (node (lf 3162411) (lf 7969903260431649685546) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 7674728344649111994430) (lf 1335429)) (node (lf 8338730055520019054755) (lf 117658213859356) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 963883583311200390) (lf 8486367063997741006900) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15101305049) (lf 936838890701586468) (lf 15101305049) (lf 15101305049))) (node (node (lf 95118293082253) (lf 3359083) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062944631225090188) (lf 9150666010240467468316) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707800064226900869260) (lf 963870381587365942) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13355992207901063921738) (lf 7674737322161552801800) (lf 13355992207901063921738) (lf 13355992207901063921738))) (node (node (lf 12013723795) (lf 14228185172) (lf 12013723795) (lf 12013723795)) (node (lf 3691405351) (lf 14630469704) (lf 3691405351) (lf 3691405351)) (node (lf 121510330785989) (lf 1080969471201968192) (lf 121510330785989) (lf 121510330785989)) (node (lf 1007699) (lf 7453277320681902964756) (lf 1007699) (lf 1007699))) (node (node (lf 120409073868947) (lf 1116992772475125814) (lf 120409073868947) (lf 120409073868947)) (node (lf 11732417495893667069982) (lf 8855274919476792344620) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1794139) (lf 8265105227498765598796) (lf 1794139) (lf 1794139)) (node (lf 3211529) (lf 8560262112390119358490) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630585349) (lf 3162439) (lf 8560262136579375169606) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 6862999529118679597084) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874309) (lf 8265060178308352278580) (lf 57729796874309) (lf 57729796874309)) (node (lf 15772442787) (lf 972881981371777086) (lf 15772442787) (lf 15772442787))) (node (node (lf 253963) (lf 3539315) (lf 253963) (lf 253963)) (node (lf 12819226791) (lf 102266661453876) (lf 12819226791) (lf 12819226791)) (node (lf 14966972619) (lf 8265096208204882935862) (lf 14966972619) (lf 14966972619)) (node (lf 7584194605) (lf 7231790286609372577804) (lf 7584194605) (lf 7584194605))) (node (node (lf 117108525670547) (lf 16644137080) (lf 117108525670547) (lf 117108525670547)) (node (lf 855784546461073558) (lf 126458065109076) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 52232641470535) (lf 8634040102376557953088) (lf 52232641470535) (lf 52232641470535)) (node (lf 8121147495) (lf 7453178242589612261398) (lf 8121147495) (lf 8121147495))) (node (node (lf 14832345229) (lf 1116998269764829248) (lf 14832345229) (lf 14832345229)) (node (lf 1581121) (lf 1053936877918814252) (lf 1581121) (lf 1581121)) (node (lf 999920078253867162) (lf 9150548947436481200212) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195157) (lf 8191120071929467584550) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7231862348606289805445) (lf 3342673) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 102815948431523) (lf 8633895967397272535068) (lf 102815948431523) (lf 102815948431523)) (node (lf 129206375243971) (lf 8855401024664405458996) (lf 129206375243971) (lf 129206375243971)) (node (lf 56631493189671) (lf 6272568599774962565128) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1433735) (lf 3539325) (lf 1433735) (lf 1433735)) (node (lf 132504104607889) (lf 116560447045686) (lf 132504104607889) (lf 132504104607889)) (node (lf 132506252353741) (lf 8855446061760190873654) (lf 132506252353741) (lf 132506252353741)) (node (lf 1974503) (lf 7674584201973245181964) (lf 1974503) (lf 1974503))) (node (node (lf 84023517546408279781031942) (lf 864790093830291508) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 33539064422427) (lf 128657893703776) (lf 33539064422427) (lf 33539064422427)) (node (lf 122609976533143) (lf 963882476215304264) (lf 122609976533143) (lf 122609976533143)) (node (lf 2039929) (lf 7305793441184017317910) (lf 2039929) (lf 2039929))) (node (node (lf 12819095707) (lf 963886877550231636) (lf 12819095707) (lf 12819095707)) (node (lf 14161600707) (lf 8634085127377715462188) (lf 14161600707) (lf 14161600707)) (node (lf 53332690034775) (lf 9150639020528540401750) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522845) (lf 8191264187117543702566) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1138699) (lf 3473755) (lf 1138699) (lf 1138699)) (node (lf 59926403964941) (lf 8855301932278463594524) (lf 59926403964941) (lf 59926403964941)) (node (lf 12249124497688531386380) (lf 7896044233139708969014) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15503777959) (lf 7453250292487068925960) (lf 15503777959) (lf 15503777959))) (node (node (lf 14026940557) (lf 1053928084040663068) (lf 14026940557) (lf 14026940557)) (node (lf 12282388643) (lf 128655343566906) (lf 12282388643) (lf 12282388643)) (node (lf 14698586323) (lf 8634031091878768312378) (lf 14698586323) (lf 14698586323)) (node (lf 1657386792527724592) (lf 7969876222341210996748) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 14563844233) (lf 864791193341919286) (lf 14563844233) (lf 14563844233)) (node (lf 4362575931) (lf 8264952087519248678956) (lf 4362575931) (lf 4362575931)) (node (lf 53332287332425) (lf 1035947767908483144) (lf 53332287332425) (lf 53332287332425)) (node (lf 1933532) (lf 7453250302382673575962) (lf 1933532) (lf 1933532))) (node (node (lf 1843393) (lf 1117012563684425818) (lf 1843393) (lf 1843393)) (node (lf 1630279) (lf 7084387492795500675124) (lf 1630279) (lf 1630279)) (node (lf 14967070927) (lf 909804098395127820) (lf 14967070927) (lf 14967070927)) (node (lf 3309867) (lf 8560226092389193351210) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 548869) (lf 3178801) (lf 7674728336952530599984) (lf 548869)) (node (lf 2886000675) (lf 1080992562758418538) (lf 2886000675) (lf 2886000675)) (node (lf 56630687883331) (lf 8043618184630142189620) (lf 56630687883331) (lf 56630687883331)) (node (lf 1843297) (lf 1044912087619141644) (lf 1843297) (lf 1843297))) (node (node (lf 1155211) (lf 3318163) (lf 1155211) (lf 1155211)) (node (lf 90673421238057828838834188) (lf 1080949679992668188) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130305886871749) (lf 864791188845625398) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129454243913) (lf 7674638242969750470664) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1712273) (lf 12080701492) (lf 1712273) (lf 1712273)) (node (lf 1482805) (lf 116561118134336) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 9150593969139103825978) (lf 14430134419) (lf 14430134419)) (node (lf 16174948529) (lf 8560199054298754662412) (lf 16174948529) (lf 16174948529))) (node (node (lf 50031738724379) (lf 954863185889493046) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362575917) (lf 7084369473998944649260) (lf 4362575917) (lf 4362575917)) (node (lf 12691900403601495457864) (lf 1080987063388209224) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 16510599358) (lf 7453367395972985421850) (lf 16510599358) (lf 16510599358)))) (node (node (node (lf 1204363) (lf 3522875) (lf 8560262132181328658494) (lf 1204363)) (node (lf 11611185315) (lf 136349911810076) (lf 11611185315) (lf 11611185315)) (node (lf 44535120453701) (lf 954862082686779444) (lf 44535120453701) (lf 44535120453701)) (node (lf 7181492323) (lf 909820591069544490) (lf 7181492323) (lf 7181492323))) (node (node (lf 112711552835717) (lf 3375473) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228259887) (lf 11543314476) (lf 4228259887) (lf 4228259887)) (node (lf 5436465227) (lf 1116992771199664182) (lf 5436465227) (lf 5436465227)) (node (lf 15906726059) (lf 8191264170624869285896) (lf 15906726059) (lf 15906726059))) (node (node (lf 1220629) (lf 14630871130) (lf 1220629) (lf 1220629)) (node (lf 7986405415) (lf 16643981384) (lf 7986405415) (lf 7986405415)) (node (lf 121510330671253) (lf 8486421113790339317824) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023651) (lf 7674728321559367811092) (lf 2023651) (lf 2023651))) (node (node (lf 8043618172539877081226) (lf 105562176553024) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953575611) (lf 7896071249239915102252) (lf 12953575611) (lf 12953575611)) (node (lf 12765696389844702937114) (lf 8634085144969901506636) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3178765) (lf 7969786163542802956324) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630683653) (lf 3342663) (lf 4630683653) (lf 4630683653)) (node (lf 1035923583015338118) (lf 7896017197248293535772) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333810761) (lf 7896161325630509187124) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906709701) (lf 972891876573773904) (lf 15906709701) (lf 15906709701))) (node (node (lf 647215) (lf 3449251) (lf 647215) (lf 647215)) (node (lf 35737416605713) (lf 117659824472116) (lf 35737416605713) (lf 35737416605713)) (node (lf 1712209) (lf 8265105215404137693238) (lf 1712209) (lf 1712209)) (node (lf 15906726061) (lf 8191020978444014092300) (lf 15906726061) (lf 15906726061))) (node (node (lf 14295408773) (lf 918828891312324652) (lf 14295408773) (lf 14295408773)) (node (lf 9076653868811560468630) (lf 123159664394326) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215151126) (lf 8634058116775067467840) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 7453232285785140805654) (lf 7986667575) (lf 7986667575))) (node (node (lf 4228112411) (lf 119856096297032) (lf 4228112411) (lf 4228112411)) (node (lf 12953567408) (lf 8265060173910305767468) (lf 12953567408) (lf 12953567408)) (node (lf 14832853205) (lf 8855446078252865290324) (lf 14832853205) (lf 14832853205)) (node (lf 3277079) (lf 7969849215037097885734) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1122439) (lf 3490133) (lf 1122439) (lf 1122439)) (node (lf 6862972516324592599178) (lf 7822257242551085383708) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8634004080183119200394) (lf 8855419039062914973748) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13208400238713586106406) (lf 7969669054559328321544) (lf 13208400238713586106406) (lf 13208400238713586106406))) (node (node (lf 7600842271574581133446) (lf 774704907143184412) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1080969475564880016) (lf 128655075131446) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1080978823360118928) (lf 9150666024534118629430) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 15772475599) (lf 7231889365801174908940) (lf 15772475599) (lf 15772475599))) (node (node (lf 14429905047) (lf 954862086109429812) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550665754) (lf 136354877866086) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076798002144061571222) (lf 981901273039798344) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712122584) (lf 7674755344256643710998) (lf 16712122584) (lf 16712122584))) (node (node (lf 1302685) (lf 1117009265149542484) (lf 1302685) (lf 1302685)) (node (lf 1613893) (lf 9150666019036560490540) (lf 1613893) (lf 1613893)) (node (lf 52232909938767) (lf 9150621008329054142554) (lf 52232909938767) (lf 52232909938767)) (node (lf 3309861) (lf 7969786166841337839658) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 286739) (lf 3424565) (lf 7674755358550294872112) (lf 286739)) (node (lf 12013838499) (lf 98966515908636) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821732469624815622) (lf 9150422829054728552500) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 193520556818512) (lf 972859991139221526) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 1155085) (lf 3473761) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 9150539909450900865052) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724033677) (lf 8043645207327418089526) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175145191) (lf 7674701293364533772296) (lf 16175145191) (lf 16175145191))) (node (node (lf 1812111379) (lf 12483354682) (lf 1812111379) (lf 1812111379)) (node (lf 93091568025196665124454420) (lf 126456722931776) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1744981) (lf 918839882200711232) (lf 1744981) (lf 1744981)) (node (lf 974965) (lf 6272568606372032331796) (lf 974965) (lf 974965))) (node (node (lf 85232590957988797898440714) (lf 981884783653765174) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4094009373) (lf 7896026213243641315372) (lf 4094009373) (lf 4094009373)) (node (lf 14564384981) (lf 1080992560946430024) (lf 14564384981) (lf 14564384981)) (node (lf 3227907) (lf 7969885237237047148570) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597587) (lf 3277119) (lf 7969930296323065118788) (lf 1597587)) (node (lf 11611185285) (lf 7084324429206577840156) (lf 11611185285) (lf 11611185285)) (node (lf 48933703852103) (lf 1035926877187407924) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925347) (lf 936845487368699952) (lf 1925347) (lf 1925347))) (node (node (lf 7527046280383705464964) (lf 3482023) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702699) (lf 119858310889516) (lf 11879702699) (lf 11879702699)) (node (lf 6375989323) (lf 8265060179407863906358) (lf 6375989323) (lf 6375989323)) (node (lf 129207851638955) (lf 5534689831825006821388) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 46732801122309) (lf 15436177510) (lf 46732801122309) (lf 46732801122309)) (node (lf 65425170161703) (lf 126457528238156) (lf 65425170161703) (lf 65425170161703)) (node (lf 990909030104334484) (lf 7896161332227578953792) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1859763) (lf 7674755343157132083220) (lf 1859763) (lf 1859763))) (node (node (lf 1279055281468424204) (lf 981890280943468608) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 105015911309471) (lf 8633941012189639344172) (lf 105015911309471) (lf 105015911309471)) (node (lf 121510733439179) (lf 8855491109851092566092) (lf 121510733439179) (lf 121510733439179)) (node (lf 3162383) (lf 7674755351953225105444) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221568645) (lf 3391821) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 9150395794262824747036) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485877828) (lf 8634031088580233429044) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 129757943185604) (lf 1044953869060997208) (lf 129757943185604) (lf 129757943185604))) (node (node (lf 1302673) (lf 3219847) (lf 1302673) (lf 1302673)) (node (lf 11216124835161333678096) (lf 128654940913716) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 62128917192781) (lf 9150548930943806783542) (lf 62128917192781) (lf 62128917192781)) (node (lf 1941709) (lf 7231799293808627335180) (lf 1941709) (lf 1941709))) (node (node (lf 117110136283269) (lf 1008900883859898412) (lf 117110136283269) (lf 117110136283269)) (node (lf 8120705077) (lf 136353804124246) (lf 8120705077) (lf 8120705077)) (node (lf 122610110881943) (lf 8855446067257749012544) (lf 122610110881943) (lf 122610110881943)) (node (lf 16712130743) (lf 7969759134248457289750) (lf 16712130743) (lf 16712130743))) (node (node (lf 6375858207) (lf 954875280517398604) (lf 6375858207) (lf 6375858207)) (node (lf 5570617411) (lf 8265096202707324796972) (lf 5570617411) (lf 5570617411)) (node (lf 15101305037) (lf 9150639019429028773972) (lf 15101305037) (lf 15101305037)) (node (lf 3195163) (lf 7969876236634862157862) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1122313) (lf 3424599) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 864776895194464284) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 9150593965840568942644) (lf 1679437) (lf 1679437)) (node (lf 135805324288199) (lf 7969687068957837836296) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 5435957261) (lf 85771235688476) (lf 5435957261) (lf 5435957261)) (node (lf 3959857203) (lf 12482838586) (lf 3959857203) (lf 3959857203)) (node (lf 1728595) (lf 8265006138411358617658) (lf 1728595) (lf 1728595)) (node (lf 1892527) (lf 7305703363693911605260) (lf 1892527) (lf 1892527))) (node (node (lf 10134659209) (lf 1035926879402246196) (lf 10134659209) (lf 10134659209)) (node (lf 105015911211163) (lf 6862999537914772619308) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777753) (lf 1117009263874179144) (lf 1777753) (lf 1777753)) (node (lf 1007707) (lf 8560262110191096102934) (lf 1007707) (lf 1007707))) (node (node (lf 1286289) (lf 1053959969877868630) (lf 1286289) (lf 1286289)) (node (lf 13758931139) (lf 7822239241346715402292) (lf 13758931139) (lf 13758931139)) (node (lf 123710025195727) (lf 9150639026026098540640) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260711) (lf 7453376411968333201450) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1106053) (lf 3178809) (lf 8560262124484747264048) (lf 1106053)) (node (lf 15235080355) (lf 10469572636) (lf 15235080355) (lf 15235080355)) (node (lf 127007486173379) (lf 7896071253637961613364) (lf 127007486173379) (lf 127007486173379)) (node (lf 15101321433) (lf 999883787524096026) (lf 15101321433) (lf 15101321433))) (node (node (lf 81000834017446539126980612) (lf 3359079) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 792728653582860428) (lf 9150593952646429409308) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130305886822541) (lf 8855301946572114755638) (lf 130305886822541) (lf 130305886822541)) (node (lf 1925227) (lf 7969876220142187741192) (lf 1925227) (lf 1925227))) (node (node (lf 12013707411) (lf 1105992) (lf 12013707411) (lf 12013707411)) (node (lf 99517749035156) (lf 13690830920) (lf 99517749035156) (lf 99517749035156)) (node (lf 12544308434414017740820) (lf 1008911876090298432) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 974947) (lf 7453223277486374420500) (lf 974947) (lf 974947))) (node (node (lf 102814874558611) (lf 1053942377691824182) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576148511) (lf 8855256905078282829868) (lf 34638576148511) (lf 34638576148511)) (node (lf 16711885013) (lf 8265096220299510841420) (lf 16711885013) (lf 16711885013)) (node (lf 3482023) (lf 8560199061995336056858) (lf 3482023) (lf 3482023)))) (node (node (node (lf 872488965) (lf 3522881) (lf 7969930297422576746566) (lf 872488965)) (node (lf 10846928735012479320070) (lf 8855211860285916020764) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933166964745) (lf 7822338320538517733428) (lf 48933166964745) (lf 48933166964745)) (node (lf 15504007363) (lf 891817188078960702) (lf 15504007363) (lf 15504007363))) (node (node (lf 253969) (lf 3424627) (lf 253969) (lf 253969)) (node (lf 11745452199) (lf 131952938975276) (lf 11745452199) (lf 11745452199)) (node (lf 14966989007) (lf 9150503894947532996662) (lf 14966989007) (lf 14966989007)) (node (lf 7315742797) (lf 6272559594774731063308) (lf 7315742797) (lf 7315742797))) (node (node (lf 12147925139) (lf 16107044875) (lf 12147925139) (lf 12147925139)) (node (lf 105015642742935) (lf 117661971955796) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232775721031) (lf 9150539929242110165056) (lf 52232775721031) (lf 52232775721031)) (node (lf 958549) (lf 6051225692985136201750) (lf 958549) (lf 958549))) (node (node (lf 121506572230805) (lf 1053947874981527616) (lf 121506572230805) (lf 121506572230805)) (node (lf 12819292335) (lf 954857684640268332) (lf 12819292335) (lf 12819292335)) (node (lf 122610245066907) (lf 8265105231896812109908) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293455) (lf 8560262117887677497380) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074183301) (lf 3539277) (lf 11074183301) (lf 11074183301)) (node (lf 90068884532267570048622602) (lf 7527091322972686172188) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 113813212455107) (lf 8265105214304626065460) (lf 113813212455107) (lf 113813212455107)) (node (lf 129757942939812) (lf 7305577260705321746440) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 1433739) (lf 3441021) (lf 1433739) (lf 1433739)) (node (lf 106114751766673) (lf 105565330604086) (lf 106114751766673) (lf 106114751766673)) (node (lf 101553901350691461298454544) (lf 8855419040162426601526) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1974507) (lf 7010456379322219577356) (lf 1974507) (lf 1974507))) (node (node (lf 10256777031044682629126) (lf 819754097288069172) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 171531867521076) (lf 131956025983066) (lf 171531867521076) (lf 171531867521076)) (node (lf 122609976631447) (lf 9150639008433912496192) (lf 122609976631447) (lf 122609976631447)) (node (lf 16577781975) (lf 7453340372176197894166) (lf 16577781975) (lf 16577781975))) (node (node (lf 1564831) (lf 1053954472319729740) (lf 1564831) (lf 1564831)) (node (lf 14161584323) (lf 9150548925446248644652) (lf 14161584323) (lf 14161584323)) (node (lf 14832738461) (lf 8855446079352376918102) (lf 14832738461) (lf 14832738461)) (node (lf 3391773) (lf 8191246172719034187814) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1188989884648439812) (lf 3359067) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 59926672416811) (lf 8265006121918684200988) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928551710733) (lf 9150666023434607001652) (lf 59928551710733) (lf 59928551710733)) (node (lf 127008828350631) (lf 7453232278088559411208) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 9731940489) (lf 981870490002604060) (lf 9731940489) (lf 9731940489)) (node (lf 12148170915) (lf 119859250413626) (lf 12148170915) (lf 12148170915)) (node (lf 6107619411) (lf 1116994970222919738) (lf 6107619411) (lf 6107619411)) (node (lf 62129454063665) (lf 7453340366678639755276) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14563860617) (lf 1116991672963498036) (lf 14563860617) (lf 14563860617)) (node (lf 104466155389082) (lf 7822230229749414133804) (lf 104466155389082) (lf 104466155389082)) (node (lf 53332287348809) (lf 1080981565829988424) (lf 53332287348809) (lf 53332287348809)) (node (lf 892989) (lf 7674593216869081333786) (lf 892989) (lf 892989))) (node (node (lf 15101075613) (lf 1008926172627337306) (lf 15101075613) (lf 15101075613)) (node (lf 13758931077) (lf 8486322028001467220020) (lf 13758931077) (lf 13758931077)) (node (lf 15101321375) (lf 666609718919331852) (lf 15101321375) (lf 15101321375)) (node (lf 3195179) (lf 8191264189316566958122) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 7674737351848366751806) (lf 1597573)) (node (lf 1351717) (lf 119857237147676) (lf 1351717) (lf 1351717)) (node (lf 1035941177349128326) (lf 8633941016587685855284) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15101305041) (lf 972867687720615972) (lf 15101305041) (lf 15101305041))) (node (node (lf 112710479126669) (lf 3391851) (lf 112710479126669) (lf 112710479126669)) (node (lf 1062946280693858444) (lf 98967589650476) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8707854109071898132620) (lf 981884780365283382) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13355992207901063921706) (lf 7969885227341442498568) (lf 13355992207901063921706) (lf 13355992207901063921706))) (node (node (lf 14161207443) (lf 14228217940) (lf 14161207443) (lf 14161207443)) (node (lf 3691405335) (lf 15033172040) (lf 3691405335) (lf 3691405335)) (node (lf 117112149942421) (lf 1116998268757803072) (lf 117112149942421) (lf 117112149942421)) (node (lf 811091) (lf 7674638249566820237332) (lf 811091) (lf 811091))) (node (node (lf 6862900449933387776138) (lf 864793392096739386) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11732412989545260630046) (lf 9150422824656682041388) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 52232909840411) (lf 9150548943038434689100) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227913) (lf 7453232293481722200100) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1409392645) (lf 3211591) (lf 8191291228506517274698) (lf 1409392645)) (node (lf 100617059360931) (lf 7084360458003596869660) (lf 100617059360931) (lf 100617059360931)) (node (lf 44535120437257) (lf 8486421107193269551156) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638225093) (lf 936857582399258694) (lf 15638225093) (lf 15638225093))) (node (node (lf 385035) (lf 3252619) (lf 385035) (lf 385035)) (node (lf 1433767) (lf 105565196386356) (lf 1433767) (lf 1433767)) (node (lf 1695947) (lf 8486457137089800208438) (lf 1695947) (lf 1695947)) (node (lf 7315497005) (lf 7305577262904345001996) (lf 7315497005) (lf 7315497005))) (node (node (lf 117110136283283) (lf 819749699509993516) (lf 117110136283283) (lf 117110136283283)) (node (lf 1107989974220161190) (lf 128657088397396) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 52232641470487) (lf 8855401031261475225664) (lf 52232641470487) (lf 52232641470487)) (node (lf 8121147479) (lf 7674539171474529533974) (lf 8121147479) (lf 8121147479))) (node (node (lf 121506572181645) (lf 116557292929096) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362592305) (lf 1080958476085690412) (lf 4362592305) (lf 4362592305)) (node (lf 999920078253801626) (lf 8634058127770183745620) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3227925) (lf 7453277330577507614758) (lf 3227925) (lf 3227925)))) (node (node (node (lf 73735) (lf 3375445) (lf 73735) (lf 73735)) (node (lf 129204227498147) (lf 8855256896282189807644) (lf 129204227498147) (lf 129204227498147)) (node (lf 129207314784459) (lf 9150548929844295155764) (lf 129207314784459) (lf 129207314784459)) (node (lf 65427854647335) (lf 7231799291609604079624) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1695879) (lf 3383707) (lf 1695879) (lf 1695879)) (node (lf 864788446912544912) (lf 117659958689846) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 132505178579089) (lf 9150593966940080570422) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175128751) (lf 7969732107153134878732) (lf 16175128751) (lf 16175128751))) (node (node (lf 12282159251) (lf 98965106786356) (lf 12282159251) (lf 12282159251)) (node (lf 34638576115755) (lf 131956428636256) (lf 34638576115755) (lf 34638576115755)) (node (lf 135804653068439) (lf 981896874993221704) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121032793) (lf 7453367393773962166294) (lf 8121032793) (lf 8121032793))) (node (node (lf 14966579355) (lf 963886877818667092) (lf 14966579355) (lf 14966579355)) (node (lf 15235342531) (lf 8855446056262632734764) (lf 15235342531) (lf 15235342531)) (node (lf 53332690034767) (lf 9150666042126304673878) (lf 53332690034767) (lf 53332690034767)) (node (lf 3490079) (lf 8560199068592405823526) (lf 3490079) (lf 3490079)))) (node (node (node (lf 106507) (lf 3490139) (lf 106507) (lf 106507)) (node (lf 26941055082509) (lf 9150449837458353291292) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124496039062568972) (lf 8043618185729653817398) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 135805189808295) (lf 7674611221371986198536) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1187977) (lf 1080949681804935196) (lf 1187977) (lf 1187977)) (node (lf 12282388627) (lf 131953878499386) (lf 12282388627) (lf 12282388627)) (node (lf 14295916739) (lf 9150539925943575281722) (lf 14295916739) (lf 14295916739)) (node (lf 13577312604388730732592) (lf 7453376395475658784780) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1777801) (lf 100064618414134) (lf 1777801) (lf 1777801)) (node (lf 4094124085) (lf 8633886968994110799916) (lf 4094124085) (lf 4094124085)) (node (lf 66526963769429) (lf 1053962166686400584) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023647) (lf 7969759136447480545306) (lf 2023647) (lf 2023647))) (node (node (lf 1008911880251736208) (lf 1035951068926492768) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 56630151028807) (lf 837768491569725492) (lf 56630151028807) (lf 56630151028807)) (node (lf 14967070879) (lf 909804098797781004) (lf 14967070879) (lf 14967070879)) (node (lf 3375405) (lf 8560262121186212380714) (lf 3375405) (lf 3375405)))))))
set_option maxRecDepth 524288 in
private def p35505 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x478646687cca3bf0c9456b51dd822a00ca84bc04d212d476e0ea80e6a3b3057c092517ba2f609622d0c5a120f51ed63da80c8a367018c8d9407b8046007403d51d7821212d407351d382121f1625b80e68f67017c064805f0f6622fc3e291d302a947562298b1ca3a70c6c12251d1907a1e6a41fc7cf107d473e0028070a39b0aa489451cb81160abc0734469811a11a203ac05f01921ebc466879b00ea001489551c985b6039a8a8c0c922a2055a236c08d08d9471e03582b101cd47161909128a3870cb489a51c1894e017c1e684330819216642c84d48f731ee406451bf8f5e0322895d12b047122d646a88b50e4946f602f803b00e146ee1b08398a37345d4405513580be456c44387f1046e003c0029134a2b7017c3d187c922b520be452882ea36f1c2c17151b584de0b7a8d9c111038a020c1b0832d031646948a987d0a273005406491390f1946c644387fca27f022c89f51af841a0a6a423c833108d46b638282e6a357221c3ea47b18f62032289dc361019244ec0c550938192424c26951a98192135c849d0930f5d469e8ba87aaa34b04440aa425386c2094a8d1c4f70bba169288fc06b223d46860418252903f235440f519f914a1fea8cec1710681466e12a809323331ff444387aca32f03ec14782dea32b04b469a5193810e03ec147916ca3230ac4122518f8ef2230c46a88d2a31b15b40ba85628f331e64433511f8562447a8c5c4ed0c1921e646a8878a313454c3fc48c5918e23128c3c7b70191218646a8860a30b050418a50c78fea431c165518381f2448a468c8d10ef1460625c80e6a2ff0c34110517d81ee1e528bdc0c922721fda8bcc8cd0fe945de45f87eca2eb22fc3cf517180c645c28b9c061019245440ae481d91be20728b8c03900e145be46787a8a24f449c166507b8e4a1de483d88b291af235c3bc516d80a602aa8b5c08300c6081c8b182550fd645a646787f6a297018c8b14795810e0124055478b8fd21fc43c587950f3621148a551678f6603228a5d14b00e9210645f8840a2cb1fc44438844a2c7081c11c5161879a150c209515f96d2094457f515d809a42323c8c06101e203243d787b30f161e443cd87c522b701c40018154a2b3013484a515781260b2c3d488cf1011455604684b301cd453e8a780c8a2a722fc3e251518f8a22fc3d9514f8f6a453685d8154901b1e54406514b800e1032891c0870376448a8a4c8cd0f81449603880c9224a1e6a8a3c8a50fa545161f38654a26344c43f45143838a05528a0c8cd0fd11f3e46787cea27f0834136483d919a20f289ec0c922771f3c89cc8cf0f61068e04481a2a26f1f1c45287eea26b055403891338f8244c6466879aa25f233c3de50b3811a42ca896c7950fe1227e46a889ea2571fc406487950f6d44a61038236a24f03244039125919a1eba891c0510155448603582bd223f082c122511d80d60af41058246915b1bec3cbc7971159446e00f803104654466027908c834f02240d351178eb6059c17e8340a1af160c268868b21ad44562e985288b1b16343b35113842a085c39947998f32232a888c1670685443e39e86890ec144360c381aca217050488351098e8610042a2510785e60c5287bc7790c1e43dc46951058e9e1d9a881c211006544063a685930ecd43fe0a090fd85ea0c5287dc60b21f3218487bc8d5111543d627d858f21e717540a1852aa1e30bd4877c149062943b62e4877c916f22dc39247d98fb2218e4638862a1d721fc449882490ef237c43b50e9820a0b7a873c54510be21ae46f886aa1cb0dd41bb830104d1203e463880ea1c70b7416a80e6a1c3086c15d8268a1bf0ae413350dd856e09a286dc5d30d9e0fcc24c50d98d8a172422f8498a1af1d8430584ed918a231c44644e389c6034c27650d58e6e15cc2788512a1a7006c01783faa1a3083c1068378a19f0dd41bc90cd8116083415c8268a1970e9c1ba456b87b615aa864d0c91d5210c474f50c9a1823aac21a8e9ca18f233440350c58982078c2ae8604a187233441450c1888e10bc75050bf80da107c3ab841ca17b210c85dc8a50f8d42e617a8312a16f036406f80328423083c1088732a16b01b425d841ca16712f423650b18e1a0ad4857c4c501cd42b608c850ca1571c9c3968566a15312dc853c1d90c09220e4668882a14b033406d81fea1471b4c3be50a18e921d9a84fc619213b12dc275509b85ce426607081fea12f019c080807aa12b019c03d5093919a21622b5c08d097611922b2c56b0e52159230fc61f0ef9424625a908f80da0f4c20f508d80ce040c03d508b80ce12d420f5089896a1072843c5050a0e1cc41899085846208a401950838da642062eb877ca0ff1dbc22986b70b4641f63bc887720f7237c46850798ede1afc83bc28310071de440188af11b141d636990738b9e1df2838c7310e52076c0ee8340a0df1dbc22985a8a0db19f482d506b824606826e3d06b1b8e15d46eb506b8af215fc6dd506989fe14040195065a0ca419e35c8b68a0cb2adc831c22d15a1418635e905f85921bfa82ec77105e20e4c1be8364a0b7084c15b824ca0b31dbc2ee84f70b45411e2bb84cb208d415e35d847aa0ab41441a6905395c615e456f5051961215e4586504f869a2ba2826cd411aa215dc68f504b85921af414147618e6a1d82824c4cd09a236aa823c401089d) (ReplayFast.packedGroup 6 0x1a7e3b6869e8d3b1db434e45a78ede169a2d1c76f0b45062e040818a846f018c11b409780fe025a04cc07f013109560418254831b02040c6419181020642207c065081d1036032840c812701fc049440b80ca102a209c065082510460328410847b018c11e423980c608e211dc06304750576030815c82af01840ab415980c205620adc06102b505560308154812b01fc04a48a5899e415a187c739061d146639b85188a2f1cdc28b45158e6e145212cc08304b11156042845486cb1dc41b245a98ede16a22d2c76f0b490da63b8836886cf1dc41b345138e6e144a12bc08304ad063e040818e91470e1c825489d918e22da437c8c710dd205646388149127235445c484f91aa213a400c8d510011f5e46a87d68f1f22fc3c747e5917e1f923dfc8bf0f7d20e646691be8f1323343c44837907220da413c839104d204e41c8812900b20e440247dd90721f720e8c89303a12246449889090ff224c43f4871912621c2433c89310cd215644988548fb7224c3ed43d1915e0f4244dc8af11452266457889890a722bc429484b915e212a3c9c8df0f25225e46f889c90eb237c44b4833906621d242ec83310b9221e443889a9037221c40d47e7910e1f9a442c8a5110921ce45288729033229440c478d919e1e323f1c8cf0fc51de646e87789177236c3bc48b991a61de2459c8d90ef11c9645e8724907722ec39247df91721c923c9c8b30e490f4641d83d083a31f7c0e840158f2600523c7c78f00291e363c680148f131e2400a512986c2071c1558398a1c30ae436b83a704d9437e03191cca1bb04440309142a18f01ac8c850b58ede468a2c6c74d0b19427e04590e0a113022c86e506d8116437a835c05b2129416e0369088a003041c84f4465811a1192059c087016502be04380ae8fef01ac836424580d60912233c08d08cd11ae046846a849b01ac126424980d60922123c06b048d092e035824a84db022c13642678116099a134c08b04d109ae045826a883f01b420f416b80d205aa056c087015902ae04380aa8163021c05847f5811241aa0d0c0890341067e044819e834b02240d2442180da1082211c06d08451076036841c8fdb0f6c85a47e980d6416a3e6c4930ef91e560438795015a41d40ff47b78dee3f643d7c2c1230103263db80c90f5e3f123ded0c704a91ebe7f482071f06020480082a502da3c843d78ef701da09d401f81ab23351ebe7c1816d1e42043c7f482070102400415280631c7638e404380f902e63a34078803922e21e6c3ce88cd119e1e243f487f50f7a00548b1912904aa18a43a2831d04de09c413982771f52014c05587a983521e7e09984f520f51326367877c81931edc8a687cd0fda1fdc7be8ee902da3c6c0d58fb91cfa03c403181c7010200e415391710f361e743cf88cd119e22fc3d787a91016032404a84c923d20b3a264c46f094a1bcc26491f11fe51fde0b682a701061fdc7898f751cd63b64103827504aa20a63fc88bf0f3e46ea3fbc08302da0a9c0e383611052081c3fb8258a39f39640d58e529053020c7718f1904ea043c0d582570fa6062a3e6c7cd0fdb3e047df8fe501020d8415682070fd91f368a687b70f9a3df44148e7ca38b18ec01948299f7203c40e382a702da47a478d832122e21e6c466882907391fc6362877c8fdb09643fc88bf0fd91f3604182a7229a1edc3e6820702da1fc445f87f904b20d847358f13237644c48e247ed8fda471603191c4a37703c48b851a58c5e1ac28cfc4930c3d1f3607c8083054e45343db8e771eea017c07881c706c205b478c8039021e01c43cd88cd0f9a1fd40c581a922b545360b987b690571b4c14c47fd8d8a12623fbc7f9117e1fc63f68063054e47123eac32123751f0604181c706c2467c0c547b78f821edc7e290011fd23d5c7c18111038a0a940318325225245343f747c784de460a3dbc7b71f023efc7f28f530102071c1b082ad040e0cb412c87f7119e20ac1cf47b7a3c61f543fe8f7d1e9603fc196916d0f8e22943f791ce880703b40318067040609fc02082370fe21fa444388cd0f6e1e4c3d687c9100e032400a809702ba0b341e48403099214cc7f790891fe51ff61538083040e1ff48d28f3c8ffb081c0418063054e0cb43fe832d040e020c03182a706c247da3feced904ea47d412a47d5854e3ee47ba8f471dc6020c0e38361022209d412b87fd110e1f540c581ab02f23c628f1c04901ee42528e7c063054e08dc10191591f41448e103808300c603dc89487f10fda221c45f87c90ff2055412a810d04de448c78951a586c209643fc88bf0fda018c15391e5225145b60e38063065a4692854c61921511f063e091ef1f051f068f18fbf1f7239dc7ba8f4723ca1f028adc083010e096412b820504de45b47cf47c1838e03c402f8361054e46943e088cd0f36017c041915b110e1ff48e78258a3c747948f151f38c4213aa8f1c2ad23e639ac7c08f3d01e2478a8f9c2ad00c602048f98361040e47de12c91f58ff222fc3f69128a3e747cc7f2442580da10928f9c2ad038e3d2c8f38e7ca33f09643e9d19f0fa547c608384e69063221c41851e781e244d28ddc2ad00c6071c8dd91e7225146ae8d587f0a3df3f148008e8d1eae0a9407891ed838a47ae1929134a3d30efc7f251e78fda22fc41651e586420c8c7a351e3839644d2426c8331099)) (q (ReplayFast.packedGroup 6 0xfea792c44900f13c5e039800708153a6e2a1815c9c3712ac2f381e51fed216641c88589c33209c3924dff82da466a6fec207228245e43d4c23704b20c9e18d835907750c7e07891bb00e200dc7604015863e0054078807f040e0a8c193816d233609d401b91568f3f11342258f050c423c0a193c31f002a03c403f820700c60a8c041914d0f5209cc13b82751bfa37fc760810f007246ec3cd879d22ea45048bc8789225e08dc8a582590c520c9c18e879f0cb20f242528405083e3bfa3cfd167030a1e7a3d4c207054622dc12a86590ff245d43d447d383161f4c12c431f802a01fc18f80c8905345d403945878986423a18fc0f903ae03c410382a30b0e014c4149183037605b40bd826f063e09541de87f922ea01e48a68f69233e112402348298b0e014c07c80f1040e0a8c41487eb225a45a43d18255237601e4792826f015e45342478f111e5e05d486048298b0e014c0eb80f1040e0a8c11b914b063619648a687a90f361e8c8bc880d04b2458c74d47a9a3761ea40ba8f108f5303c48dd80791e4a3cc422484371e5e42447944587a2c2075c10380630546020c8a68f4302ea05b47d888291e2e09bc1398277021e46ec01c879b0f3a1e843c49141225e21cc11b914b06361d1418e86290f52006c02a816b1f5614cc2888443026a0d2c2c347a99c36386407c87a901553c9607891bb00e200f4792512b8ba21df2860c4491e6120a607882070546082412a88291e2d010e46c87f8802b01fc00a80ed0086394c3dec17323350a560b68ec08087005407a80e900fe010c75187bd00a60a5413780ab015e1fee0de87cc852b032403f80430f7a081c15182550ff21fec8bb9147046e0c6c8a68e6302da396408780f51d46075c05b80e9052a06a40f8818b1d370d648a1429580a602ac056829521811ef674d87bd1cb13a6e8958e70808705e402480f501d201fc0218173008e3a6c0de877d052a124e24980ae9d3705cc0238049015a1026248914d2331011e8a68f66808705cc8a68f4322563c4200ac07f008e081c03182a3010645ac7298275116e095432c87f92362454c3d68f6302da398c0e2811102ae461c2998409094a3a6c21283c907a600540218e929ec7394c8e78f631cb146fe41b8778a2d705e48b551a38fde20641a8516b82e6466c13a916aa3374534768516b840e0a8c12a91b10f5a45347888ed1212700fc0d58092a117130c0734f63807e024a023c07f008e1ff60bc87bd82da453473145e7894a3882023c07f0192179c72c912b1ce2014c07c810f229a398c023826f015e11bc03481d7010e018c0ba8ea50f7a1ebc75147bd8546020c16080e7094a13142618ea71d360724304842f2125011e8958e7101f2081c151808304aa1ef43fc83bd0f7e45dc11b83490ffa06a40de8131008e466c74947fd80a603e40eb81ff015602b42e791708bcf03e403f82a30092179c137827122fa02bc0d481bd22d6043c0b9817f03e245347a18f690ffa468c10380630106123c7af80470a2204cc3dd91410f12452c1e483cb0cb2422c7b147fd85921ff28d1d06b09321b143658b688ffb457483587fd162146663e68f66a2d705cc788914d864a388e86f913721b9388616080e68bcf03e4064807f040e0a8c04182550f7a1fe43df9177046e179c19283490f2a043c8958131008e05cc7a1906b1ebd1e560b98f108bcf081c04187bd077a012407c81d703521e5229ad14921b90ca68ba8078863f0a8c04182cb0f7a202c002914c859b112c8b54209840a00ec8ab404180820814049919904a9025e024909480ff179c77180ed04ea0a8c04b8f19035600fc03f80930f5645d410480711ced08267718f19007e03b40d580930f56454c3df810f02e604c47a3834921b9025e77180ed04ea388c71082a302f239dc01b816d02f601c47a38fdb0f361e743d181c502221edc8a4917922de203418f832902ae095c12a8097059a14d41ae82090d7641ea8cfc0ad233e07fa8cdd1910ef90f661ec83d70e6546460298295092e02ba8b8c2950ef9458e07c83bd03e20b2c13780aa8f6f01c489990dc8bcf478c73b80f101f203248b08f9f00a6179c78c81bb015a458c0bd807100f23f6c01e84491f96123c7ec45e79f3e014c07880f9010e075c087803900e21e743d1912f101a458c0d481bd0266179c7a3806902ea3f6c2888fcb0f6e09bc05784970ef91ede7e58f9f05460b343db916b8c963f7a8b1c7a3101a014c07c81d7054602ac056826f052a0b2c1de907303fd179e01c80f100e21e74897810f02620c2c09987a3101a1e6c8f0914900be388c71082a3010607140aa8157107206341a484f10bce0b3c16585a30d7a41f28b0c0f1054600ec138820522af09543fc914da2ea01c28a1c2c1077544ae15182712193011484d50c189221df284dc205061a095411087e50ff1415e0d588d4a09b22ec448860aa09744b43d1807091bf041c27248dd90aa22ea46dc4f307d6144a46cd17721bd235608787c0868b05cc19ec33d0e560d12469c75f06a91ece03587b28f7b0a8c3de407f80fe455a467c06322551e2e032878a8f830aac3e042538106094a466c4af22c1231e34190c8917f041484d48bda0a2413245cc06d23ad22de154916a915f1124860407180be01c203bc05f00ed01ce02f807280f3017c03c46a18eda1a82351c76d0d45) (q (ReplayFast.packedGroup 6 0xad438282e29e33081c82b91b31e313dd604782a9040e06ac7a38e8d239e0d8412c87f922a645b40b68e629e8f3d1c0bc8f209e8f0aa4103836104b21fe48a9916d1e3305cc0bc8f108f830ad40734257856a465a04bc2570192081c04b8e8d0f8246cc0878ee39cc605b472c409784ae032410380971dee1f048d9810f1da205bc7604e7782e63d5a3cac2070f8246cc08787948f4f0c8486f425782ae06a406482a9040e020c03182571d1a394c1b081c7010e09643fc916922a61ec48b684a51cc609ce03491da84af0324154820704ae3bdc1b082590ff2454c8b681731da1095e154820722fa09bc12a87f922a645dc0b9825723ca437a12bd16b1ead055e15a80148193005413980c91dc6055c12b42cd8e121df2148c2910ef9055e7ba8e77078a04140ab82b301d600dc166840381d600dc03842cd8f3a45bc8da809282af03ac01b81ab02ad095e1398e771f723f1415580c91dc603ac12b80411f3e00dc7ba84030f3601cc3d38095012609bc7e88f19059a3f6423781c700be020400a81051f96039425282df0f6a20bc7a34fcb820a139427387090c3d0b3621f82cd1f953f4620187bb021e415c098813304020c1c1f5823300b63f2a12bcf751f7209cc73b80c91dc603ac01b801500e204140d58f191f8a0d84155879b22f2430c12b826f056a0b7c7a3c3bd225205b48f24883a32206fc3be47c78ba61df22f4c4030f3601c400180050f81100e1b082ab23c245e4441800f04b1032600a80fb010e09cc73b8fb91eea17a40648fc505660f140eb87e51f3e00ec7a380b901e63f6445c8fd1080606ec78c91b52135100e01d820503fe18847ed843700ee1e6c20191791e321f1c12a47e5878a0acc8cb40c99cee1f940dd8f19021e00e43e08883040208143e88f9f0f7e014c064488386c2071c0c545e9802a03ec04382731cee3ee47ba81a923263e7c01d87e51f8a0acc1e281d703fe181c7a380b9016e02ec0798fd9117218643108fd11fba3f6c21b853700ee1e6c8bc88830bd2456a7a3c03b040a01c420181579e3205ec0b68fdb02ae3d1a201c4030f39055e08881c500e21e6c8a481570a721e147ee47e59cee464c7cf803b01f60aac1b0915b0ff245d403880f31fb21f9478c918300a24304149877c8fcb456c3fc87e5007608141124fbf8d9a0a727d2c101012d0e961d280e69f030a448d24f53856607948e94f1d80920acc0809193051e0b8c0578e858d96420236cc1e51c4117a60c385e884e7005413983c503ae05fc7ed82b30202019c17387051fbe1dac3af8b6b127a179e36c80e684e73ee47ba8fc506c205cc19e91e506ee2b52064c131051e0c1c1194015802a3e047df80c904e6179c7424ef1822605aa2f3cfe5229a3d4c2f380e901e603ac8078ef1010e0c7a2f3c20701020aa403185e71de200dc038879b0f3a45e48b7912f04aa09e40b68fa51e3a043c0d58789026602541e4850f08de0fa48028ff780b60fea2f3c1e100d2081c1548063010e03e42f38e212021179e07c8087010207242f387b1107245a43cd825500e209bc01c91831e391ebe01c8070863f078403487ae84e700547f28fbf1f0245340b98f5280ff0114186813080973ec41b2401580fe00547be82a5009603d40788ff31cfa09cc0e890dd0f9244b411b820322ba3e82025c0c900fe00547be804b063e3ba485781c90f0a3fda891c3d3083942be73e803700e21e74897916f0f36478415291ed1e9602040318391107205d40b68ff51e36043c0d5818d031604c40998095012613cc1bf83090a221afc1b28823104a214c43f847b0956168a18fc01500fe0a947be804b1cfa47b47a580690192075c04380f9063e07247108ff6844b0c341124f9587a21f7a710c2c1215d386e26091a28ff700d4028805300e23c6c7d0879d0406100e18687e304490c7e07c8087054a47b47a5806903ae0204031816d1e3646ec3cd85e71071012e00a8f7d063e3ba402587fb0805012e01a804b009a3c6c7d0810f035609fc186809302621efc3d54403802a0c7c774807f1efa0204152817302f23d2c78d8111064a43740d5803f08061f0c3e48fa122de44bc8968093026208dc1378307040208ca18fc0c900fe00547be82a504e60c7c3fdc1c503a10c7e0bc8f1b021e021c07f808100c61fec11b82031f42386c8b39153063d386e70d915d1fe51fee3f790bb063f05540e84273864a07460b98f4a802b01fc10382a503a209d412a87f922ee45d4047801521be0c9479e816d063e05cc73541d180fe005476c8207054a07448c1826f02da095479e87f9064a23620e8c0151db201fc0648f951cd645847b880531c42031405b80f9040e0a941c88f1323761e6c3d2914122f2217486f825504b20c9418e826f04e63cf41b380ab015e209423781d10ff63e440ba8f93089218242694f959c42467c0e687851f2938861528e2102f239ac0b680f123d63cf2710ce2101e2448c7354e219e2603e40eb808701060a9403191231cd646ec3cd91411072437c25283251e7a01a471051a38aba108a891d123233f05cc79e5123854a0c948914f6b9e863d7c3258f6aa333468c86f516b864a4372020c2790081458e1778364a2af174c295407f9eea01fc7dc4e1b9c3612a40368feea18303f40df849101593ec640e88d09ed337f43cd4f3187a6153420e4f2987a6) (ReplayFast.packedGroup 6 0x24c13782b3020a0f1416f4095812a3c6c0dd818e851f025478d8f7d0352063c774803700e21e6c8a4816d1c29063e04a8f1b1efa03ec3fd9193015602b47d0826f0526080c01d91bd0f361e748a487e322d608847a5830702261f1c0a8409587223df4161810f007201c43cd879d23c245bc897828f030a04c4099830b06120d6c7748093012a1afc14187ff103a21dc1b2818b031e072427985a286b73df401c80710f3a44bc14781850fca3e82147c03900e21e743f181a903563ba407d87fb232602ac7d0826f040645fa13ec15700823df406480151fd20ab48f68f4b0f560ab4190827d1f42071c71382c3021e00e4038879b0f3a47848a0916f046e08041478ee903560d6a147c03900e21e74897810f0ff60a3c8c9823303520c1c09847ab82da3c6a1adc0930316063404a835b20f109f610191bd226208da0abc041019200540ab82b31cfa040413e83c505be05e47be8ee91c2609bc78d803f01261eac0b991531c2b45ac7a54e13835605e478d48838986107a3d4c2f306251e262eb84c882af01047f480151cfa04047be80c9064209f40ab87a91f421e2416f87d582e60cf47c08ae68f1301040648f7d1fd23ba419087888f530c841568203046e1fbc85d916d03a11e260f8817302f20cf478d81ab142113d619082ad040608dc3f790bb103245b41a88f4b061a05bc78d4295a12e3e8213ecfa51cf90616087807e8083032400a8041030a0a5427a8ed9006e385470983910552081c038879b228245e486f825904aa0e04178836704fa3ec227ac0fb052a13d43c4879b237a01c47b8803d0072464c7c388831e251e260e182b305521e2227ac0fb010e0acc27a879b237a1f947b844f58552020c03191411072437c252832509f23cf214ac29509ea07140e481c305660aa404387a9078a37f43cd807100f200f41e880691c423d4c3ea87b09c431f947d947d581f6021c159844b08663dac27c87e51f6613047d647b18fca3eba3d4c1c305660aa48de879b0f130f146fe44f589ea0a5615982a9078a075c6fe879b00e200dc01c8295233513e603481e101cd13d615982a9078a075c7b481d7078a03ec04382b3237a1ea425280e700d20f463f28fda830b01040c280c907a23e0c76c803700e21e6c202d1410f4d0f467c182a9040e0c8486f87eb225a45a43d1825500e209bc01c91831e2508263a985f30f0d061600a8105030906263d2885d09ad061602080c90552081c0418063002a3a9410481c71c7238ec2028ef7006e01c43cd879d228245e48b7912f21be452c12c82550e8a0d8c0c2818904f205b404a87891f523c84314813309ea0fa43ef901b07a2196c3259024880b071c71d8e390552081c04180630586023c71091831e42043c01c80710f361e748a091790f1244bc86f914b04b20954314874506c60d740c2813309ea1e4c3ff807f1f520a248c986b307ff06f43be4209802a03240208ea50552081c041806304120ffc12c877106c20d8c71c8ef7006e01c43cd879d228220e48b7912f21be452c3a2840502da3c82202d1e108090ffe154808300c61fe48b4917522ee1ec403880792296129401e803707fe196477c908f1dfd082600a80c9008213e475282a91c42082415a82de8bd31b1435844f98552081c041806306c217a412c81a90ff245a48c9917522ee1ec48de807100f2452c252803d07fe19647d5908f1f5908261de82a9040e020c03182090faa38e471d8ef7006e01c43cd879d23c2450441c916f225e437c8a58745063a05b47908405821e06ac3c4818d012a04cc314840509f20fa47ca4209877a0aa47ab87d51d4e3ea48c1826f04113d5e0f891929e871b148404ea7877a0c643ea8f211f52043c01c830d237a1e743d0817503fa44bc40c9023159604d42bf83569d4b0aa41038ea71eae0d842f4825903521fe48ba91bd00e23d0c01b8ea49d4f0aa48f64ea5a3263b42710c26f051e08247d44041819200540208e211cd6467c1e2810105660aa41038325012f437c04b87ea9d270c9486f4e21820a3f1410382a9229a398c0f0806905660f1471082df04de09548d887ad02da3d8a710c3c50566021c07384a50f5207247108ea68a230f140f082b3055206a40b681751cb2473c752810f232639c4022830d1bfa426c3dd826f026a02ac28880551d253f167e88fc49fbf006484a4fdd8c5e193a7edd14d1e853f460b983c505660aa4103817905be09bc12a87f92362454c3d690931f9745ac7884fc582e63f123d4c2a9040e020c0319167230e45dc8d887a89f8b075c1e282b305523f140d48f191da206ec3f28f111e86043c03f8dfd0f753c660eb83c505660aa410381c502221f4c1ac83bb06363c6486e4fc5878a0acc15481791f8a3b44788919322fa3d0c13790c89f8b0aa4103916b1e331f0c04bc2df22d209bc12a4041802a0414064801500823e0c04b8e6a8f1b20c41ce4097812e1e348cf8049064206ec78981bd03520aa410381cb021a05543e1912f22d201fc12a8f7104de02bc0f8906b22ba0ba43658498812f025c3c6ced9233e0cb40e5878d1dc705e4789478d8552081c0418063007e04340aa87c30f9242ec3c6912d0f6a0f2411e84a5080a196420f8f8a812f0aa4103917d04de095419080428083032404b82071eea0104746905723663b8a020c2a900823c648ac8fa89f3f)))) (q (q (ReplayFast.packedGroup 6 0x1d3c3f24f7d8a0616f27bac115033d1f5e3eb888a9ee313f42944f6b8b961fea7b4c3db083d3d9e368877c9ec71b243864f5f91661e5c37f4f5787aa0fea7a9c72f0ca93d1e43388ba9e7b1d343b34f218d26193a78ec5c709fa14aa78dc2f506f13c6627e852e9e2708b418b4f1185ea0c5a783c22d06313c0e1f9852e8d43234444b86a09dff059c77cc75b0ad93bde3ad83409dc713ec2964ed990c6144a768c803050d3a9e459889b0d453a9639686510c9e016c1eb83fa9d4713ec2954e8d87e6195273ec75b02ce0d0273bc26106f139c62e4845f0b7539ae2e58e3a9cc71f6c45d4e599116182a729c75b02ce163c2b34e3b833216f271cc6330065389e43185149c4308b485c4e15899e1aec23e41578c66055a709c89711a137fe27e85ba91b31ca42dd48d58b8a1df245cc5cf0ff522de16991c88ffb1b8c07347fb8d921df23f3c2c10de11a9637886a50ef91f9634987648fc32344177881d06d11f568c787608fa7214c43e47cd85ea0dca3e1c2ef06d11ef615d87bb841a09a23d8c14d06311eb646288a08f571e0c1ba479f897e1bc23cac4f30b51198e0318845108244b48b3800b047117b604380f901cd16de00d82328a2317242e044f58cc6136644c87de89270154056448f86c20e7a204c0f301d603c477943e9879a10e419343dd83b2041c3e243d180c2150c46690bd02b90d6e01e80f1088a01ca1a9c03d085a0c9e20691d100e50c2e185900d0886400a185c42d086e4022024c04901590a5615a870709721bc2149c5030b75095e0ed811b033d08962db87f483a30c8c0aa418f82420bd40cf418b82020616027909482af18c401941358a0617142f685ba826304540e981b5033d03be1928f6681931b0c8d240b5833e068c09185ba812f14e40ae407f8c7a4712037c6730cf21cca022c5d50ef9010e1ef83dd0e65010604182ab227500e604182ab06c245ea00ac0150192010407480b9016e010c0228e7d01e603ac7f98ee900fe3df401c806f1f4100e678d8039010e080c05a82b3078a075c45c8fef01de3fe438582e50526025c30f81a903fd03be21c865b00ee44c411c40b584063c6c01c810f1fd202547a5830d064208dc3f587ef225a44bc40c87a3026a0d4c03b858102ea3fd204ac32d22da44dc11b404582f203240208043008a3ba47be80b70172005478d81ab012a0acc1e281d7052a025e0878203030a1eec8f0914103160c9c11b409580863df40228ee91e3606ac01f80410172032400a81d11fd2043c196916d0f861f24897912d026208dc183820104063e8402687d5046501160bc8015019201040218f7d01723c6c04a8f1d1f4201141868097035206143dd914922d6074204bc20302e645f47a5826f012e45aa04acfe906423c6c04a80b50352095c7d08203030a08dc8a087ba816b05cc8c9917d1e963e84137916d04060114186809784421f9c3e4409583e20ef48c984f51f41011e24881bd0159010e02080b7017203a40648015012a03cc07580431f223b640238f1300ff01440ab4047810e00e402382b3078a075c45c8dfd1f161e6c03b8439085a10dc7cb8f871f261c2c247862109c5011e7c18039040e011c79e832121be1fac89691690f46095403b826f00fe025c0de82b5059a0b9204bc0ab02ea01547c984431f0d01fe1de9199061a3dc4037d19300a606f40774047865a043486f913702a9010e020809501d603cc05b80b901d2032400a80431e0637fc760810f06163bdc0eb83c5056600e41038dfd0f3601dc8cd804703521f4c1ac83bb0636025a023c1d7078a0acc0ff81750f3e3c147838443086e1c2c77c8eff05ca42441378659116d010e020809501e603a4064804300a206ec0b680ad0812011a021c041012a032400a80430566021c0798207017203a41e281d71bfa1f8405a8039044a01bc18f83d080df0acc0eb80b9078a37f401c810f0f7601bc0c781a900fd063e0eb83c50566021c05c80e903fe18840c084f909b2063c0584225844a1ec205ac0871e5e453418f8f1081330f641fd40438082025407980b901d2032400a8099008600e418580b500a63ea484d826f06b60ffc38481f105d102d605c80e9016a0ffc8c980ab031e3ea21adc0b109221f32021c20700863c82147c4b5083d026610380432041025602080b7019202547358ee301320c948cf4099a1be1fbc85d81731e7a04340aa40958082032400a80950ffa026213ec4fb0a51055e86080ef8efa02d6149849281330acc10380b70172055c04c8e59239e394c08780ef0fa63a8c1ac83c503ae0eec18d88d9051d02660b983c50566081c05a80b901d2018c16f826f04aa1fe48d887bf22a61eb47e5810f04fa03bc0d5803f1e3204cc3c780991ece0fa488c8f5e84fb45ac7684157817203a40ab827d1cb10a3e05c80e90ff20954137870705c909f615983c503ae1f947388dfd229a1eec73185110309055e02480e92129025604a81270192010405c8f4704f902560648207002a010405c8095051e055a185c20700850a3e3ca914d1ced055e74688d51cb102560d4827d1eea02548c987bc812b09f40d48f75012a05cc0ab427d840e3a34021c3610642010c12c41579fb6055c8cd804522fa063e137909a82af3a34731832d1c4502567a38e588083010400a80c902ae09f404a8ee9006e01c4147879d22de) (ReplayFast.packedGroup 6 0x3b3647c82f10e6a01f4043808b13aa02447a78a0104a23b347bfc323009520ee41d88670a25206e0f8881b11c939be046808b0d7239ba76dc0c913c9260e35f85e0930307c4475481b920a0e0439a87710116022440d8fb12046261c46889b510ee263c0c390b5131626042c789831efe09444cb4983810e02242c78edb0122260c8bec5d30fe13ec640d890500fa3ec28bdc3c701220b0c1424fb18e6a021c0458f4f1f622794787858313813ec64da893105e20e0439a808701161ae41288f0f10b2160c0c389c69e9f023404580c89037241403e881a9e1f0e043b886b91f623c3a40dc57f07021cd43b8881b0ef2209c486808d0116032439a808712623c3e178838104a2012c1b483231d9a3d3c0d5817b1e1d45be046808b019224c27fac72f0625206e046808b0192206a7c9c08d0112049c18a860d0e62176c2e14f8f8b8a3b5a26ec6cb09b92546046808b0d6e03244a84f85810e022c16c88229f0717342c58ea29ef323c40c389d29e2b094442c44dd811a021c26e849e9daf023404485f10b7d249e49388fc8bc3023404586b90bc1384622985a2936b023404485c7136921a64098868936b13f42e0407d80fa45ba4aec25101922822456c8b30f2e1be242cc771011602241b48e111f61208e366829a872f226c411439581ae032c1714331915a22ca03ec95d066201f41ca80d5004e05ac1c880cb041207fc1c880d701960b8c1e3439580fa24444ae833111ca05b448680d5004e05ac3ca88590dae24c41cb83950052035c06a802702d61d4c1c886dd049a1e1c2a78209011602240b98f79136a09441908f72936b253c2c1894480fb01f476b89b501aa009c0b5895d06620e44065820903fd3b5e06a802702d601f419883910ea61e1c2ab8ed687d312b41f44ed78ef6022c043829d01b2035c04680270052032411686f1060a18b43994e139c261a7a198c95d06622392737c0c911f926d63bd808701160b6414d404b8ee20e04025433182da0cc24d5c8b312fb1e5c37e492b811a022c35a86bb0bc303244eb433181aa009c0b5891106621782493c18713f117862f0879507061cd43b88779104e0d9c42cc187124d1e5604680890de90cc603e877b0f2a0cc4043808b05361b5c42c433186621e5436b82d910b3241440dc6b912611e5603e877b011a021c04587950536032440ac815140e1af44a848158d6a1ae44a9479580fa1dec06b80cb010e022c171829d045a177a198c90d12ba45ec06a80d7077601f44ae8911004e05ac0468089066245f437ac5030bf2170a198c38305e2009c06a816b011a021c04481871dae3e0c1b3882110c60d3423b85910b9a173c19889ab1352049c27984750a2d01f60ba807c8bc30bac17882ef062a25622efc90d0696242203ec0d5004e05ac7fa892701aa009c0b5895d01ae01f41dd820908ef035406581fe8663009c06a816b06620d34104897c866345ec0458089030e3dfc7c2817305560e5c7bc407d83fa01f2095c6bb117501f61de80d5004e05ac0b68ea312ba2444043808902e623940c3807d130e26d478a8edb1cde04b409580eb06a201c40d7c81b0f4501f6472892b0e820bc40c38383004e05cc06a816b1d461cd43b8815300fa022c0448f8f06ce20844128827118a205443187db10fe22443bc8331035e018c48f84f30afe1e542d28f7f1cde1d84289861108ee17842ef82a901d6111437a88589f1f009c0b980d502d63a8c1ca83971ef215fc48f4f7981ae0234043807d0052022478a8f931db639bc190803f00be03ac0388f790f36093441c84ad0cfa3e3a4c0c583130146464138366a31f3ec41b35023811a022c35c9022a2ff13ac24f517d931e0d344d8517b869a23b27fac08d0112140c2e0495d9222009c06a816b02ea45bc7fa895d01aa035c0f883baa04703244cb495d83e225727fac08701121dec0b681c092bb023487a808b011225740a083150efa07cc39785d70b961ac4811834d12fa26a44d88ff51371408e046808b0112261c4c88983131e265c2bf8ff588a63fd481183611f2526d64c3857f132125f64d5857f136925764ae897d069e25624aec34d069625728b7c02701aa05d40b58f3d127945b63cc8514a2c3036406584ea9c4f389c46b515b9e8e144a8a8c2b70426091a16fc1052276082c863875905620b7c11983c505e60c548a6c16d068144ee15890c0a25f0154057508f82ce13ec29485670ad21304847404b8d72094402542198432086c39951298e66086c1bc50c981060a8c8c350c18416091a857c10909d1426e233846d212717247be5079810a12bc41c506b855a073c8b3505783ba0dbc0cf5025820a40860eb80e6a03704140ec80e6a023130c211500f855e0a2c806c20d04cd40260eb82b3078a0eea802c5031c753fe67ed80e701120de27f9c47308e23af27f7c79711913fa608380f91d8519ce1ef8673083d024e8d380929fcb224445d4fdb81160ae40734fd18b960702086c10d02223ac27e5c06122a13f1602d80329f6718dc7d7c7590e653eb616b86d301420a6a7d5c6550d9e1b4405942558546081413882549f53076c08d816a9f4b153426084229ed312ec7b44fa183ba0dbc15c83ba85d30dbc83642e185d203441704f9787420bec1b94f958ba23d9a533ca67071233aa7a4c3231e913e4627885710a293e2e2e6877c9f0f)) (q (ReplayFast.packedGroup 6 0xbc400a8771011a021c013808b00520324368888112620a7418289090c4e1904399873906fe13bc83d48e79f0a24e22efc93d002a22042ef48b5802a2206043808b0da208b414e48598b2e1d9a40ac8930f2b1c7428a4015802a24422f0c86b0a8d005600a88fd002a07dc48285e112aa24043ca85cf102a3b5c4fe481592aa137450586bd070207dc48082f1030e3d3c78a8a088f2b023404589db01222574043808b01123b540c38f8f13f913262e984c881df1d14313907a802b178449e81f1002a2204478890500fa03bc4da858d0f2a23d2077c01511021dc407788e711f223d41c0874d1e7a1d942b788f30e6e239c737904d11de134434988fe81df005444088f1120a01f407791010f2b036406a808913d2181449340ef91e201f4043802b00321e543a4894b13be1d944e2881513a202441f583fb01dd20562e4896481df3b3c1928ee0802b220406c80cb011a021c01580190112176c00a89b50f2a16fc45a894b13d623d44ef85c907f613944e889c501220fac2658efa802b2204482807d002a03bc880808d011603244f740ef81de2054880894a902b23c4045808904a2440447a81871ee60c9479d40efa20227a200ac8f1120a01f406c80cb011625442eb8f4f0fca13a440a801501de25344fb89fb13a609442678f4d064a3eea077c0d9019613a40468859129e254c4a384cf08a603bc7ec485985e20234045825110b23d2c1928fb890b309441c0859f10b1005606c80cb09d202340458089140227e400a8a0713ae167c2678f3f064a3dda3f2c7490fc925463a48765011a022c3be8701019225424b0c4cd0df1254606c80d70d221bc245ac08d0112172c2df488183e21d243b3859711e214cc06c80d5116a1814482807d0112220447989e313c21774493c1871e820c947bd488180fa241445a888107021d9447887670ade14cc06c80d50c0a0bc4046808709e2249c4c588f913ee061c4b0878712ca0e444a8877b06ce127441083e71db1262e39b83810d061dc42ee89c70d2627ec4c1c6bd13031344456495181b2032c4a4c70309d5249e03e80d70196021c0458089128a25241928f7b1f7a094413a89271f821b5c17149498196022c7a882751f3e3d524a2ced3064a3b92478c0d700520912440c53301b2035430282f10112253c4738949129a0e0c0c384f30bba16947a083232322220245ac9050ee2023404489b50e921d943b3856f11e216fc2e085db09de1cc44b288b5129e239c4a48947128a0e0c39b8951127f133c82648b58eca1d9c4b280d901960234043808b09ca22d447989e3139e270404884cb13023baa45ac96513060e043b8893f1169259606c80cb011a021c367869322fd22d639b856f0e8e0bc43b8808d0116272434889ff221221b445a8627232d25864e4873707021dc44c189d507d6456a478c9b5010e00ac00c808b0b920fec47889c9129e23e44f189d507d602447a78ee704a228024a2c69312a523c62e487490ece15bc4da89050ee223c44738949128e0e0c39b84f112a222ec433851307d62512478c5c90ef61d243b3856f136a1d1c178877100fa0234043808b0702260c47889610e5a1cc4358893f11e6279404882511bf23c3a49fc7371e8e24fa478c5c913060e044da8771139e1cdc45d886711e23e424b0c089011a170c2ed85c913060e043b389b50ee2021c045896111e602444b28df91303094476d49658ade22ec448860b099627024b0c5c913061d9c2b7802700521cdc278907b1176189443387331f220c1409385c91306023404483150e62170c2ed8e1691e31dc41c087370b92260c45d889111e204b47c98964927f13c42b88f910a26049c18a893f025a23c41f588ee927f25941f58960920b17843b8808d0112267449f8381204624144c88981131e26d44c387371176219c3ca898b132e3e442ed81270b7e170c2e5873111d60c540968958932f1dc481183810e6e15c470b4981932e260270bcfe50c19265e0c391011322167449f902307021dc406c80d5011218144c590b50bba21fc70b88ba920b17844ce88fd8e92206e2cc87668bc3241440d81f10bc223ac4c888fd1f1e263a47ed02307021cd43b888d1112e061c81183811e9e265c128885911ef1c8434f44dd8b9e13722f0c07d120a206c0f888f7136a3b2c47e85e11f1627da2f0c2f107021cd43b880d7005202240c385e10ef2209c1b383210646091479c45e1811a021c35f85e10ba60fcc25048fd920a206c03e81f111ee23f47654ecd89f617cc3a9856691fb26d439a88fd03fa27da47ec6b305e20e043b88087003202240c3877910b2209c47e836704f20e441908323078e3ce416f8f369d9707f447c48f7920a206c03e81f111ee23948b78ecb13c6094435c82f1070221640c38ed713c13b2e0fe838105e21ae41288859030e1cd4043808b13ee1e544f585751e1d23f61788ecb06460d9a47bc2f100fa241440d81f10e6a02340458ecd0b8a173c47e82511ef223dc47884531efe3d2a7bcc2f10e6a094435c83810ee2012c3bc8859072220148bd8f7891fb241440d807d03e23b342e785c50ef60bc43a083810e6a1dc4043808911fa3d3c4eb892701223b2c19186bf231d23f6046808b1cde23cc47b88fd09e61ac4312907a9d9b023404588f91d9a17244fb81871f62465e0648a009f630bc41c086b91e29) (q (ReplayFast.packedGroup 6 0x496e92d8d34a4d73554934c34919c5499e54e812d1ba1499639a873718a5280e1a78a02a4c7016c14f52619bde497e1a78d4ca4bb0d2c66d4ea78eda3a9a92dc34f1b9d496652683831819495e2be857f1b2149561c6838514f5489e9138bfd070628fa929d253071a0e145395253948a0e2460a4a4b94960e2460f52518ade47d491d524f89a23d7a926cd6b1b7315dc6dc524b8afa15c46895249949e491e1a68a3aa48b15f42b88c28a4870b641e347d78c221f5c0d6524184260adc136523f8f0e1d443c5523d8e921e1a91dc57d0afe15c46bc5239983e31d491bc34d17f148d66108bfb069a31da3f0c37f0ee21f82919c37f071a0e145315231869e2a6a917cd57245b0d2c64a4c0b8ee21db4605522b8afe15c462f522787120df451e46a18eda1a82909c57d0afe30d2901c4f101dd479e5f5834d186901060e380408073071c01c51e5885a480a4fcc0f313f1274e15389d2a0d7018c8354f938b1e3e4a1e8c1cd07a1123e155848e812b0ab404a51cd854a479a886c4c723c93f061c1910c821f1b1c8e6403f821e00fa7bbc4391eed3ef67de8fc0939f07244e749278b92249a04bc1cd012d40961599024a36f04248db41d183960742129c2ab04a5233603288cca36b172c913509f8b8e484a802c1df23693cf62eb8f3c91e31ad44784ff18b964012023c0f9008d08960ef82249fd71aac84f4e7f9fe23fac2168e7e9c7711a4233803107c238ec13552298e3e16a2913c1990b7d48963bd9223833216f43988378a443131490fc2bb01cd3cc62608f30a43b133c305521b897e119a90cc7390ee20dfc45952178e560dca90ac761118a2142909c19923b5484639590ca850b200c142520f85f60cfa906c6911e29482e1058248a4131cbc34052078c5e1b0c328520581e20c9a901c3cb007a0c9403b879b107a450420680c70475412e825823aa4030c944bf51ff8e620d0a8fec2f506e947ee1e5840ea3f303f4058478b897e0aec35686f0864f0c9c3c551f7840608da4e3c207138d47d63a985030bf2158a8f8c5f91ef947be02b815094cf299c1be838314e547b61c6838f170547a62e6852aa3cb10cc8d24f79964e1a1459048c79ef2231a7ddc3790516433a457cf791d5622bc7564f799f763de2049c0370125478606380c5046e44de89b815a81ef080c1568236809303dc02451db89fa16f28ebc73307b2473e31c8032a11319ac44140eb84264222049c0eb012601c28e6c261053147261588246a3530a9c07a86f7235146460349191085a10cc7b051c58ba614ba8e1c4f30a2546ee430888b0c213b8606f8025090e3b827f2cfe50c2146d62dc81a08c37186c3be51a184661952864d1a1236243227d0c31b1f4146ce4b4840112dd469e2868732a34b469421f844520714696814844b2059468e01280170b9214841fd449f8b92127a099c75b068d00fe01f81ab02651efe3df87d0a33f193c8cdc72d0a5d465e036806b0eae1a028c8c06900ce397c732c4271cc93dde2188f76a31f3fbc37c517b8c5a193a8a5c25120b91e663cc8760a11f1cc4395856ca04703c415288391f961e6c00180709fb310d42208e909f833f04815844d20593f06221844520793ef62168439086e40ca7ddc437086610e48224fb9840e233a7d8c2a922953e4e3ad908e90131f8c4044f819d4210a474c4f7f8d9a1df27bdc7490ed127be0cc89ee9da71d547694f799ef21124225903c9ef340dc22690388f271e4c4604f7788563a527b9c62d0ca13d5e39687270ad13d5634a862d0ca93d4615691c29e9b174c7514f4ba29205527a0c4fb1e07174c7814f3f8d1e1d5c7654f3d8da602a42514f3b81be009479d4ee78ea63b9a79dc6cb0d82119a79cd0f90a310c9e0098005064d37e66fc8f149e471b243274f1789e244226fccf171bf1395e219843f1e45395672b84271ca93cde36587c69e2f24d44944f158e921d9249ac693122e134449a4f0f89e2144a775c74f1d990d4e1e583529dcf01b403484fb0ad137e66fc90a09dcb08f489b815c9dc31b0c2334edb81be033427586cb09c93b663a787649daf172c3be4ed380d601a41d882fb068d3b3e368822d1ea60c4a766c06b00d20bcc1a14df98e9215bc2cb85930eca1a446fc4ecb80da01ac737c62d0d0137e648b8929124224744968a0189e24424305886b111127fe348892c9293037c066894893f701ac03483a9067927e63d0884308663c5a3c5c78b047127de13689ef85f60dd24f4c3cb0852102a414c82910b5279685b841e93c312244ebc3d508c9063608781ab03192756889824493a70efc16749d18156420405749cf8b3e0642088c1c5022205724e4c3e30e65271e154823c938b0fe402b865493830a6c14f822704d926763998997897e1aa41f184668b17162c7c1816d1d992646412887f0b4921f644d887c931701ac123802901cd259639e876092bb1afc23d495389f625463ad8732929f059c3ad894a929b1d541d487869297140c2dd8f690ad9251e0eb8fda926322a437f48ff871e23fa493c45f09412416328864f00b63d5a47fc6bf012223d64598853090123ce17c813f062d229646e88a491e3189c34e47d983661f6428b48ef8b2a3c72473c0550165177e00a85df11ce23c43a488ee91e30234043808b0d661ad414d829d1f0224c2477c5df0eca243449787451222) (ReplayFast.packedGroup 6 0x6d40d0525d9f2e497298cc8d110ee4c644a99272a68f0e141c58baea68b050c298534390de44229a0c38d071628d299fc5790b0635d2992c4f70b454c561c58baa84374c9410d9314a67b0e2c51c52eda5da0dca99dc38507162eca99cc7590c721cca917d22f1aa14cde1a48d48a66b014407d80aaa66717543fd533196fa0e1c60d532f86f20dd415c82689e6f132c305495385f6254a3eac7350fa9086e79b821aa65b111c220843520514cae3978372a6531b24316868f0c9d4c9e1868288a64b086c991c5c70ff54c863ab8732a63f15bc2955283a50609a298ec2d5078d4c6e17d837aa63337bc6ee90591bd54c5e279917189e2374a46ac4bf08d1086e10d86c9262e45c446a531784364c563708468a61f1a0c78a525b87c24c3a51fd25b14520e1c51f5313870a0e341c58a2ea6230d2c656530f8b26158a941c63325054c36279915aa2e342048b8530b86962e4a5c8c34b17210c26184907aa6130d2c5c4474d8e9a1cca46ac8d5244b12fc236421b8d92086a71dc77b244a12fc71d5307874e485a982c0eb067d086e876821aa6071ca43c3530186962e1a97fc34914b938e632b865107ee38e297ec34b19794bee2c18c26a5ef1d641a1515b8e6e456a979c75b02ce159a978c2bb06e54bb6075920e8437086c46a921aa5cf0d2469652e3869a304a96dc053016532a61a58ca8971b0d2c5c649c987c22722948c34b17152356018801f11a949de35c86b716e911fe048847ea4b70e3c1c48b70a4a70e141c58ba4a4a30bec1d08374a4931f740d94ed181223b42790c0911176215423f48d587c60f548d0472187f61952350c0530159086e046821b1dae1a8439088d50efa16cc1bc872f1e421b842338025116e039c14d80fd0d261c32790c0e308ce0f5479048d591aa4b84973924794c2314c91cd2db1a6d29869608bee91ab1a8490b92e125ce235491c922d24e9235676b88d525ce4b849238a6114fe49dc51f4a619dae235492392e124920d3c53052478eda1a8497387370436491c3be85b306f20bac39786e108ce0f5432a821f157e04b41c6830f10261de435b8b04a48f485c1da92e1244602341c4877d0b660de4175872f0dc2119c01283d5116e195414d821f011e491c096830f10221f6c0d9524787121db439b924718de311461a92510d6e4b7a923c34d157548be1a48cde9d4f0d3c5b0472181a2039416984670536007c05646a1849e086c76b84510dba4b8c973877d0b661a84390925b189d1c8692992f10e721c841a792f28e4334cc94c8d208d434a44350872124ea31d2390d2e10d4248bc91b46a18e6e4b8436e824f08a2491c35087211d4e2a2a390c7210d6e34b494ec349196d1a8694e86a11889491e36e92e1049e114497b9247069e29c49768a78a48f491c51f52f7a5c2093c22892f70e421adc1a792f98696322297bd2e1049e114497a86a107122afa97acc13069a2fb2979cd9b2532372a978d265186e4a6462651bba3761462977c34f16214bb639b9299070a2852753ca7f15320e1494c47218e6e0e340968ea70e3e1c82975c62d0d1e1942350c6b70e6e1a82974c50b033a16f2973c3a70efa1e1c2d99210a5cb023c14f52e38e9248f43be836b0b5e2672970c3b10eaa1e1a94cc6b725313d1e7a38518a5bf132c7f252dd85f63eca911c3db0976119a10dc5c90436488c8b8c21b242e0ed410d91710efa173c245829b05b607fa96dc349198529861a48a60a42f485c3c3517185b20a6414d848b22e1280e1b981dd034126ce50189b2a5b31d4c39952d7896613aa959c0d101a64aca96ac4b30c454b4e47887ad255d4b461a58a10a59f0d2c57352cd88da12cc25152cb82724762945d28b1aad495630684ed89da1d828eec08d0a5214ac1ea91dc9497495452552c98ede37aa91bd237183d43ae87583688e431db439b88d71d4e203c43186250e414b1e157826c9cb321e472c52c5870a0dfc67952c3805a069a960c34f0696322a95fc34b191d4af628280328437420410d4c1d869a307295dcc5317df30541a68bee97eb2fd460d5289869a2fca914c1e701cd1a8e91487110e261a8c43e85a8a453234475388772451086e944821b25730aec136421b8436083432a92b7890a1df295ac21b041a1942959c26d006211b2958ca4907123072957c68512c94ab63458760a5570d040edc1db02360682954c34f1a654a9e1a58c968e431c841878517254b087c8a252a38692339a950c10709d52fd61a68bf4a53f0d345fd522f869e48ba93ac3b124e948fe1d3923ea53b293c1c48c22a46348c453d517b8d2245ea94dc4d11fc9227e44f88a90df14a663138ea6a52f0ebc1a04a7d871a0e1453e529596260d245745289897e4a226b2c5790b063592949d2450ae6315a463c5070e6522be46388aea5134a24876846d07c60f84949872b0f020dd2949c73306d61e1a660c34919814a463c3928f8e560dd2946c349199d4a2e1a78b6aa51343b4944488990ee2222944c46d005e074c0d050e1a1c2490a943c57f0a311f0e1bf87c293370d244cd51bfa37e0f0a942c4010cc1228644e88a10d454a0e1068654a49f1ad492752818ae204b48dd8f90a4ff054c2a3527d8ade1d9a93dc34919b549e62be85711ae949de1a58a52a45b0d3c91652759aae49ce1a48ce4a4e329341c48c20a4df0fdc936c22f0ca9))))) (q (q (q (ReplayFast.packedGroup 6 0x50c87a899d0bb626cc92f8de70ade14ac2778ce517b24cfc2bc858320fe35c26f3c5d5244a0fcc4ce89b30bb61fec1c284870e720d3c9668e169bbb034c30249b38baa050c98c87fb077a48941f9848707f20fc41f389b324c24c9c3b6925d1aba0d3498a4d5d9aba37924cec5d502864c6487a87fb244a0fc41f9846b09c60fe4986925f1bba4c9c98181970066267429584ef0ff60e142718739268233926eec3bd2375336e22988a4933b37ac912851b0ade1ce41f985d50ff6138c1c2930d24be050c98c90f507e211ac24383f9004600b4180899d06ea0dcc0c1824f19b61db49a088d110ee225c34f871f0c4e4bb46f34cdb877a336c6ee5341877a336a6f5d22507e617543fd930d24be43d40a183f907e24d041808deb06de4c0a9a0d319077a11ac27181ef225e07040cb80332377336c4cd4deb8766489428d85d524be050c98c83f9004600b41808633133a1df4326824b0439377696691bb1bd617746ee530da4be4c32993c301060600ca98cc089010e070298ac34f19bd4c361de88aaa44b175493a90f5090a489497fc5d5249143961bb808b21c948963c492ff0bb6497c91285d50ff613bc93483a7261a4c548288c958696325298ac7392676355c6a4907f1a594c3639c8385069e33961a48ce4a5ff175497f9248a423484490d530789a2418264acc8f1912323464b8c95260b133c93d52ff89fe1e2423585d50ff6121c394921b09f61cc4277925f244a1ce424284e32606060c66d933b259a3394468834910ee4bfa66dc34b069e48b46438c8f1912323464b84d108a6336a981c1430baa070499781ef003a02ba97fcd571a924bb683790b51b3d4b363b7876d1bd5339666c8ccf196e33942ee907e9a8f1dbc3b68d46a593134493dc4531795496e96684a0a44b175493a85d5244a492291fc2af04d11f5e0ef87d6a44b489493483a724b648fa912c5d524921ca490d9225247f48fc242922ea4d313ec934523f8baa48fc93ac4fd249143961d390e505760dda91fd0f50baa492491f925b24d20e9c42b52698e620dd40ef84c50c09496e398872907624bb291fc5d5247e49260a1852e9fd70dcc7f58732a47f1ca490d922510ad48c61c29314a44b0ec4981521b874e1e1a8ebc7310e520ec41a051bb97aa1ce46f98db117ca133c1c5904ca07f0fcc1ea84669b9b0c0431987329abb1ce46f88dab17c23624229838b099a23744ae4cdb8bba40fa242c5d509092f2e2ee8e5920b1121e24386b70d721ad45e54cc1899e132c6c04c91899e48c25ecc5790b0643d46ae4bd599b61ae435a8be6975f2ebc35b86b917992ebe5f286bf1b611da63488768951b1ae435a8b9694bb2f6435f8da0946b1ca428d876891f71ad435c8bde915748bc42bc34b069e3242428c241106b1a04402c4c308391f5e07081e521c91e7e1088232890b165c9a2447d85f60ec41ba421b85f60ec41b940eb81d6086c23e83d50f3e297490d821b13a20f541f3848509060fdc40287d7151a1af451a8bbd025a13442be91ba8faf086c4e893410e720234546922525d2054441a812d10a2346c26887d690a304b439c834910a24b84651485189a215f47058fe4906b23ec51a8a8514f600cc268857d05920c04319834f15361d2439984ef0dfa144c43188aa900b34d49708cc08faf15f47058f468f3f11f41ea878924351e563b7930c88fb03ac10d845123ae4d044e88a5d0f3e488c2438805151a1f5c096879508fa355c5d7874910a212fc43184671f22496c69e447d825a488c228847d17922f942678749250212fc5ea925b08cd11f6164834910ae48f4970839119660f0c23e884f1069215e6d8923f0122492442b4795825a1ce42bf834f0f2a2eba546cd5525c249a2402c487268237345e88d99151a34d423e80910592215c3ee8805264e06ca3cfc9d10d9e1e7c367927b1aae49d41a48ce505f60dcc15d9282a4f748b492fc2fb24bb0ec43aa92ec975f2ebc23e8d28a47f2f946d8847d899e024423e479590a2214c4318795116548c62658d8ea3af475c2e581990b7a1cb439890cf0caa1b3c71d51d78f1223528cec76f17b2351c6d082c9099e38c27cbc6830ca5336e6f986bd17c92f8e17d874f25d926763a891d68faf274453d92e125fd03ae10d80eb14ba1f5c1f983d524351f5e10d89d1213e4d042e384fd0b7a060c2978529024e15bc66d899d24622f8c6f98db1099e1f5a4cec749247a0db44ce4cdb8b8e13f4294856f0a5e049c10d89d1213e4d042de81830d9e1e7c9188be31be61f5c2688d9097c714a4297922d05f60ec43aa919c94bb274466d448794ba36bc35f8be281d7086c075848699b73534970927a890f121c1f983d508d5121e24388d494bb1aec35e8bc8890f114436789d1268e29743cf8df317ca121c6ab86bd08da0f8c96487392631297627f922490f71514437887a8f3f45ec91e83b30f3d274691f9306890f174c29780d30966128c02889d081d703ac39c821b08a24bbc264846908d6039401882691f2e0d2c6598b9519c6335426786bb07161dbc45d885510fe11f482c8091199643d452e40eba4be49742e980eb090e1df2075d30508da0f8429785290696336c7cb83a102e203ac19e530581c64c14297834b19b6494409c814303414c1639487310696336c7cb83a126094976234846b01ca00c4134925c836b) (ReplayFast.packedGroup 6 0x66442b847d24e503ae07585be99674a8c6ac48158c16222c430881497b7215c46d819917b532c625e846699530de41ba82b91f5d215e46d81990b961e240cb87fb08fa215c960834f19520e2c9804ca98afe121c39c92a725f2133c916876d1fc9215e46d819910ad1e6639f879921a9328e1f590d497d74a7c6104be588fa2fd25edc47d245d2f46106923e972318b4329485788fa215a5c4c6c925d52976364865691b71e2446d899d032e3b2c5658a5d188a30d46298c6918ea13cc5e84a5d91b61e240cb925f15963b2c52e8b8917e60d340f88c18971b1d4c90d4b89933a2e245c68beb069a07c46084b8d89e60fac5c8879508a607c46f34b8997da07c49714a5d91b6065c92f81f12575236e92f8789032e2e3446d8a5d0eee0e2c5c48bdb17ca2f345e08c8b89e6114c5e1c57d17230fac2658bc297130e2c5c8857f07161ddc948834b09e62e245ca8bd187d6132c2298bc38a2611ec429886494bb065c5c688db0e7229745d792cd112622ec44588671786360c66c8da50afa0fac26590d50c16374c2ed875324364cda5e1cbaf0e7222ec43f819709e62f0c6458485244a495c2be875320fe176c90d8bd0991713cc39c879507d6329c6c8907f20de176c0c1921117a30d2468f4bc389e62ebc39c8893111636c46b18cb70afa0bb43ca80ef07ce36b499487511b66412430585db24364b9a52ec7390afe2f0c5e88a5d1b42222c461834b0afe327c265910f0c16334c2ed8751069e486c6474bd1978632cc279876f0afe1ce43ca88bb06960fac43f8ca320de41fc0c185db24220d3c6434bc3a62232cc3b7857f0e7222ec459889306961e54448879711862e2c64c83e7221e32c43a89329196a134434590610c16322c64448db97a2369c5e388db1b5636246f78cdf07d61b746ae48db9b4e2f1c46d4b8d832e2e345e14c8b8bb6486a5e1c19724d22f0c661834903e234da5e1cbc31b7e32a491d87391126230c45d88910696326c265910f0c1632fc2ed87512436322a659c34b19661afc35b8b94996732cc35c8b8a97a30e2c9858be091b7484c39c88bb10ce0d2c6578ca111b633425c6c38b171a2f4a5e1cbc30d7e1adc5e84bc39b321ae45e15269a5fa37224ced277133a2dfa930c1c101f202ba099c16702654926279906e9f5f4a0c1348de1803a00c41fd4da190c2224c3b7871d0eda36842894da78ede1db46f04bdd8e32456a5e2c62d1f5d297652e86b70d722f125e3cbdd0d6e1ae45e34bdd9b4e1afc5ee4b3d967a1a2458c4da19b420fac6bf4ff18bf23fc283ec3ef0ca9322e1a78c8a9bdb2aec1a68abe9b7f1dbc3b68dbe8f271cd439e86270f264aba66fd2cd0e72337c5f08ded20fa37bc176838b01dd48ee2c1834b1935489666f857d194d48561a58adca4270d2c2bf8db6a2ff0d2c571509f8e5e18cc9974deb9bd634c283ecde509e63722765cecb186a31bc2be8c529d973b2c90992fa9d9730b42c08c4a9bd7160c6884db7997a16046504d7395d60d2458a4d65869e0d2c56b4c5f869e2c1a444c087011a032c06c917e890b222491d8d65090930c699383729113317c618888898bf36dc6e4857b1ad130c62ba85811ae52f660348067030122266c485731bb112166de85771add065e2ea819717b21212321c5d50286165c295872910b1065e76590f5090a0fcc2ea86430ff6065c1f384871bd641f4632924903e2060c444909f24ba30c463a8c6924f6317a618c1f1213e121c92f8bf1186248926f5cc6118ae30f46358c6f18da30b451a84530e7e15ec266921508f5190e2ea8642986330c43458deaa4bb133c2688c24a49317540a181ef225e0702444cc3b187213dc444507da0fa160c2bb8c5ea0fb30d4672c579185122266208c4524ba339493b873520f9121624288888faf1d2490d84c50c0a03543eb509f98ba310c6338c731866114c2658bca9a4b42d42ee8e5891133b2c2ea9275111122f63b088cb1122182c2678c730eda22f2444d0f5111122f65fd8d25213d22262ea88bd11124922912cc650ec21f544618de710f240fc912905908a649765ba8387182548965bd8387183140fe5bc8387182d22f62ea856f268922262ea87fb032e22243c4925f117a40fa8ddc6270d3d22f645e8c7518d230d463b8c452592317a45ec73109de2fc466d873518ca121c3b088c3117a060c9814c658ede1db46324bf18e821cfc5f848898e520e9c934921a8b4f182c44485a6a13f1d043ea503f97ea31ba638c68b0d0e31c2765c2f5029a0c526f5cc2518524c146154de796fe0e1c60f4d4f957e0e1c54f4d2597020e1c6104ce5988230ec85a906f1871336e568868b158130c6639868b186128d6616868b18d9267635f8c40917b21e444988bd070e307c609906f183122f65bf8b7520de2dea0cbc5d5244a065c321c4fd213e06642fe903f0b81065e91283f907e217543fd88bd0e921df432386431ef628d439985251b9a0c0c98c90b7133a065a64ac08901160dda4cec0dd1d961bc24aec4c5214d22f64ce85d50ff648941f9848707ce1ce487a81f11a8e22f44ae8c95267635246ab8d5919b634b264ac1f10ff6497c64a495d890e1ce49188d471a9a350c6928d4f1756345c45d8453099a21544ae499da44a17544ce8bd98efa191c78a49b389f64b620cbd3270066065c997499d8baa0e1491283f30e72)) (q (ReplayFast.packedGroup 6 0x397e0f1833c9cb304742b44e439d4e2c3271dc207007138762658e1c9c5f38bc7af4e2d8d761f526b9cd651ae5357e2688cc11abd38761f5857d205d35ce6b98ad29bdb1e043994d659aca37b21d2c3a30749385e04e82d7053537a6284846698bb31742bd8c329b6b34442bd8d2e9acf359c2c085751ae1359e6da857b1acd379e7b08e5f08663d726dfc1990b8136ee89580ea9b5f4a2c63a4dad8e561d9a6d2c3d3084136861a68b8a9b3307dc0754d8d8be239aa2d2c5a511a1064e1da819306e9357627984f71b79355e1d992f08c6f1d5c3998637239d332e42f851499534ce40194c7383320dd2635cc570af630b262dc3ed0a5d17862f088c0989f2c1c1a68adc9893176c22885a298831d6c8884c3b8d96128a61bd22f18dd306660c834f2511306695f8c1898430a8c8644c1f8696332a60dc86b11811f4e3e9847a97f348f45bd8604975b133c7f24b7f8286165c2954b7da2524cba5bdc4c524792de625f89c908d921f643e869c96ef01b48454b758062143247dc3b305761f3245ec45308f52256021842487870aec13442e586922c320dbc2bf13a9065e327805b046503ae0cb80eb036e06641e182e5175a312a172c3c3036e03ac0cb88bd0b961fec628819917b647c460a8c470f121df417285db112a15dc6134895986e133c5bb82c9189e1ae4305883792fa223a1e1c1b70b96066407583c3117a20dc8f89293185920de1e181b70b9622f43fd80eb18d623ec3b6819917b647c49988c570f1213c461e915b07d630b22a3c7470a8d0f0e3c480eb16ea22f45bf81b70b961fec6398199188211f45ed91f1099e2fe460f8de718b61df43a382c90ae213c417285db0c16223444a886f106e151c19183c296eb1e2445e81b70b96066407591f1248a172c3fd819917b647c43be82e50bb62dec5be8b7517022de426784f10c16222c430851307d62dca5bec99d0eda1cdc1c38e1696f7304c6108c17099e13c4305888b10c2144c1f58c10917b06dc0cc8bac85cb172c0cc8e3b0b7d06de3c482e5036e1f9445e47d781c613920dbc2e50ff6065c17a81b70d9232a2172c19701d6121c87f88bd18ca0b9461e8c4b18da1cdc3eb8b7d183626ac2668c2c85cb0b943ebd1010fad0b96632848705ca31045bf8c4f18e6307c267873713550b9646a8c65090e2dec6248c1516ee30dc62882c908a6133c61d8e431c5a42bc08480e505c930ee61b84cf182a26ac5bb4b7b98ca121c39b8d5718762dec6338c19099e26aa6abcc65090e355c5618737099e322c60889ab16e5355e2438c43191630ca66fc505210932fe10690b8996f229c3054cb38a0a4b624d5c2c9070e26aa648c8a70c212f2672c85a2978f141439941b7836e0c5242bc86310ae1452198c2c906612eb617a90cf2171169643b85a4974f052c118831690af049c18a40eb860e215c0758f1491630fac265857d107743ec8e140eb917a03ac41d819917b5229e44888b090771a4c3488749074e1f5c90d860117c503ae45e8f151966172c0cc91f1117a065c3c488a7178e1ce434880eb0eea0e2c1c29253268e2e1c5d18ba7175a2e8492582ed09e21d1c31383eb107503ae0cb8bc70f1232cc7b585cb090e06648f8873901d62c443b68b0517723f949258d110aee34ba5dcc4cf09963472075c197178e22f43c48cb31ed6172c2718683090e06648f888a70e7203ac5e4876d112622a465b8c91197e3f942be85711aee417c5dc4cbf899e132c1a48ca49923121c44988a919223f9465f86ff05922aaa65fcdbb0aee35b2648c4cf099635b25e4cbc9197e32447249279249932fe6b08daf1b3215f42688e4881d7065c5e388bd0f1232cc7b585cb0efa19243488683090e06648f888a70e7215bc075876d1fca224c4548cb7099e132c6528d8d1aee35b41769202996f32fc65b40eb89c6121c39c80eb1792176c59f8b31192238741868814996722f43c488a7178e065c6598f1499b3176c2b64cb38d061a4c348848709c632cc1c5838524a64d1c5d18ba119162ea2659c4870e7232cc3b688931152336494a8b0b197e330437c4cd98e721db44688897252a3364582845311e22c3a66cc76d11a2225c44988a9197e114c26788f120c22aca65fcbeb155132de1a48cb499670b845e4876f233a37a25e4c73924d62c44243889311522f24648906115692f265e493071ac12fc61f5915a97df114c4784beb85921bea5f2c3e722b52f1e45e8749178e0e9c90d8f15098a1a4c3488be38de20ad41e34bc7917a3c549188789178e1ce4341869316ba2d7c5f2876d0661229e1d88be290eb21d44534be59562236e1648b0c917b065c3c488db0b9606647b5848710ae499445e8c4518a631bc5c18c7518ee133c3b691f117b648ac61183871fc922f60cb88db03321e247b5885724ca121c84f85cb17ca47c423e8bdb17e22fbc2bf8cb30bb648dc3b68beb25ea133c45e8fe50c161a0c81f888b09e2218428a8513024e0f9c93081c100a6194a659c1990b9616f42df87311c7632a25f2c8db03322f6c46d819917ca215e46d819910ae2f6e1d390e490af1ce40cb878911b63dac0cc85cb10ae2ebc99d8bdb23e211f491c8cb3196e355c6968d410eda133c2b88fe4996f1e2446d8199032e3dac42b8baf26762f6c2e5873923e211f491c8cb3253a133c65b876d1fca15c49464cb791b6) (q (ReplayFast.packedGroup 6 0x60c127894112fe26dc363895e92ff1ad437c495f8d621e14228905912be26ba4a0c9bb128225d635e86f892e725ac9998907069642944b8c9fb121525be2e391da8ccb27cc332834b13f626224b5c8e9120e01a40338021002e166c0c0815103e2244c492c34f1275199633289f291d3248478a88e9122e24a44a4806d00d601a449a89ff121610047b283251fa523a648b89072142165c78a891d124213a4035806906861cc49a28df9125217744a485db002e008c49288e9126a25ac94083eb11c6246c79e86cf234125ae036806900ce379c2a1902892b7165c850495790c22122474c0df01ba468c6db85bb0e961a4c22f86f0914b03c403947ab8d762292332c34f135914fe395872903321eac73544e989d214fc332874912ea1d544cd46658e9226f229fc4e90a7e0d3c1a6875512ad14fe4ad834b0eaa25ea274d357125213a43a988e90cca14fa4b4c187216914fe3a887550a7d23a63aa89290af223a229fd18b0a7d259e7bf80ea8ccb13a449493570ea6176c3a8875512ce15e42ee853f118621841a5898d0cca26142e389690e52036c01085c70b7616f43be819f02863b8429749698e5216ec3be8f3b13a1259e3aa88e892c70bbc1bf83668a7f14fc9a8495f8b8e16f2474c34b131119967c8812d03e223a229fd10f069625fa274c92926ae1d4c39480df019a01b403489690af21d444b78f450bb617744b5866509e214fc29e89670b8e16ec3be84511e7625cc969897108be258c27484cf1ec919963a9896912523d142ee896b0eaa255c3a8896f26ae15e43ae873b00da01ac4af8689221e100446488c1113221ac2a483251faa19942cd86270b8e25c47adc6c30ef93d163aa895700da01ac0348f5b23663f5c7e18f44a3671d4c3a891b312bd3d6e3aa895700d21dfc192878106423d6a7e1c78306463f0a9acc42d20614d5e3a4893aa6ab171c3be53538b06462c88753518696264a9a7c12d0a314d360f88150a6971d4c03680692693140c2fc856ca68f01b4034872f1eae05ec18a534580d601a4397872706854d06278916da2da1d823a5c62d00da01ac3a5533b8da2466c32a5313857608644fb52a38cfa44a24fcc4a913f1123e0e3848ea39b0c948e64dbf8b9636fa5bfc5d516fd28fe9898a3ea4df1b4c9374e8d8d9e3a32493c6c5124d453e36892a29ee3171c7b8481b8e9e206a077c76d01dd16863b785a09bfb01848a7449d855237f224dc49d0ef6126a99bc2a7230e20344e95331887e00f403953158fde1e84038800504714c460269102a61b0b5c16880e6a6170b0491e5305845a0a7a981c05907f54c060b582f906294bf608391809aaf0aec6ab92fb86ee04840d052f98b2a47a23fec6e10ff938b63428e2ca5eb4b9c3c392ed878e4bae15a901aa5cf0eb41d580e69be74b9c6f986bb1b614b9e35a86b71b654b8e14f829d05a209b296fc2b505c54b36043808d09414b26044808d0b8149367de8e97249a3ab2961c169258315a48058566a45f473c91752bf82be0d0a5fac63107e2193a455c8ab17e94aee32b86510c620fea33dc67b0e65145e27985169b6f005c01283fa998736dc66152a789fa14040d350af83de42ba951c633044e194246ec63311b94a7e06680df09c94a7628283e4978f1d6c5e34c619896470c63042d3853a0a7c169826c827708c409d52938c960f9291fd23f16054a46119820b18813ece1798fb285070944141528d86fa2dba6dacdb50aea1604689528b9582160c565528380ae08ca93bc6c9225549d65628ac107d62b0a7d3c3f109fe14ba7d1c20d24e9231e3ab88c697870224045837891bb1b2493b447b89962f0c23d871d11b93bd696182669ddb1afc96f4edf811a4a0a13fc27f1fce3bd413c8fa684ff3b7c138827f1dd93b7e76f82751f4525462818950a51309441b247d7819e1f5a0cbc72f041e065a2dbc02d0b6d4a0e1ea8032a4ef00740188720a4eb0394133527385b20a7a8b1c37f22c549ae15c826c98eb31d45c1526987c21192932c06903c2047c95e816aa4971cc418a4db79b6e160c9255007a00e337e9178cdea4af1ce49324ef782ce310477b9253857a091a805c4c1083d401e17989509d0f3a1c803842d201549362158e9ea2e335748b88dc2832b06542de524b993632842bf8ca6a407480c386413ba10a484c09d52458eb2473c399523f869e2b0291dc8970d3d48e61e989e4a46f0f4c909523185de012a87dd0fb1611317e62f8ac498eb303c1288c74827704ec18a522f8eb6231a916ca9f069e2a927facff50ca148a6328872f0c6218cc18b813b006548965dd857f176d484e17b82f90065473e17e91ce8aa72f045f0857d17a5152e2a9854b0e653a9e2818ea6a40712e427251cf85fe00ca8cec4b709c944a615f8246a2233ffc81383611f39408e0319022a1f70d3c56350e589961842864c34f157942be0ba89470679427e479831705ee00ca721ce431595322e35b8c8aa1171d6c28382ff0e6504f62ea9069006604f4295507f9d960d3c7bc41e78382079c0d3506f82ce4bcc2b28505083d417e0b3833ca07f050418c4faf8e620cfa3f0c7390fc1330e9128cc29ef337ac68f8d370afa35426f5cdeb0b0215fc68b4e5f8f0a397a08bc11702321cca7b5c11f068d1d2e348874b0d013d860f79228902b1cdc40a4f5d9ef22c92753c5cb0b75) (ReplayFast.packedGroup 6 0x42ec8968159001e08da9f7c325040647dc8f087f3108e27a29f6c2c301fe019c1fe82bf0cda4544123824b218205fc75b802905fa3acc14b8ec502e609c4757853b155a159436c8e7ca7d71a5c12a8eb6a7cf23a48d4cdc70a764f8a419c0f300e516269f18407a59a03fc9f28067095201949f7800d079a3b049f384bf27d6196c2038eb5057e039c0e181d903ae3b1c75d860923523ae49f687cb0ebe20cc2c453eba7ca12a49f58410a7df4f9425493e708164fae29d8dc6a7cf4b3407f93e500ce12a44218845108242ec896885b27d64fb475c93e727d14fb607f8067056a4bac81280e704e63b1c75d81d31d5e04341918664a7d7210c43993e5098a3b1c29b86090ebe16229f4c0f50dee135a9f3c6091d8e076407382a105760afc75b8eb5040e196c11c53e5886610bc72893e382fe3b129f0c2bb097e1ab43c5846708d200c42d98f7f04d14f7e25e83e0a7bb058c1a050dda1ba3ac27dcc0831f714f6e25684a91d823b0c04687c4a7b3120c75e4dc782e63aba36fcdc716d901d632c81d9098201b433e866b1d6a3b2415292cd0dbe0f740738ec301fe3944225807527b23b0203ac085094e01d29ecc4c103b201b43358ec9259a1b7c07380ff1ca219f475a87ed0aba274e8e68eae8dbf19ac764867d1d6a196416082bb0dbe3aec75b8fb122ee202c8008ec30dee274a9ebd1191d794f563688f54a7a7050c7ba50f38a5643cc7ba53d1a7a23a5c219902ea7a3109c2168ea89a071db46814bfd89f64e222adcdb707020e1c5fe45558aaa156c889518984a646240884f2f8ac21cca0cac5cb032936de1c2838b06fe2e62681c76f0ee2340a23cc5d7093111c62388f2f08ea3b0a238c47908e23b02414c0f3105236da9e7c53b02b54f3602c81509b6f11c46db53cb840602529e4d15122760a729e3c19b23f94f161c48fe4a7870de40ee8372a783077c2d681a2892303f4248919ca77f04840cf53bd8e7223fa532c38906fa29929ddc433084e3a629d6c43d206d4b3696693ad0dba24ba9d6d3ad0d1224629dcc34f12113c1622980911e094ede27d93209fa305347e853b58752417a966c919275a1a2c49c48ed91da250a7e8c5d52631268e3b8876d134527ae04380891fa1277e4ef85750afe27aa4efc9df0af2278a774c089011a17242df808720021b3c24f49b9899e18424d8c233171126a627885750a29268636792cc91db23b44dc89b11352268476ac251011a021c045808901223ba476a8453030e268a966c5d307e64b327dfc08701163efa8dfc37d237d398e7318fc0a767233445a523b8bb6253243ec4530d6e21f42d147ff8b9a1fea141c28304a248ec3ff53b18d6a3d3c504505d903a4172411c0870116208a8d2c683087246929d7c3a9078d4eb63418f1512794eae06b80d5002a0eea904c72b24113f7e0658fdea7530bec5e14f1b992a4e5a466c08b01123c6a41fc8cd107e273a9d3c5030b8538e63678e38a74b00c40178304a7471b3c327519b8ba60fcc8cd8e8ca7431db435b8892a34300bc2848511234216ea936c6d107f249b2087c261021e4e7e14e939d81f602b29cdc633044e3a329ccc38f11254e5e7c28014a72b16e48535393830e300a541cd69025a2a0a9c8c0a1053d4e3e0799330a71b2a5c0968dc8a7172f0c03e5389910615b2976c3a716f64bb491e538786e208947f55385813a0a7a9c1c4cd1ebd4e062e182570ad90f861f085b508d94dfe1d383c685070e04141537d80a202ca9bdc6d1045a3dca9bcc6d10ca148be9178032a6ef0ea44a69375878e4bae26292eaa36b117c8da52858ea6180c3c352698a0649a2897c44f12ae470a404c6872509125e1ff84970da244ba110c0f10546081401d82710596202411052cb89fa0bec0ce92caa6e713ec9b8c75b02ce15a29b7c5c50ba206829b6c77b0535394e27d8e52a6d7016429450e79e1e13c4873536989ee38429b3c16703014016363826106ee0dcc3978121200a1ac29b2c6cf0cad4d8e2ea852ea6c30c848fd535f81160aec97e51fb855a08ea8b2c23b22ca47ea7d7c7291f5d4d7637884c50f0d4d6e25a84228d471db43515357820e188a9a8c73711251e7e026879ea68b086413352d583ba0dbc05a52d3897a275a902c59d0341476e13a82a3059546ce8a981d0a3471d0439f8c9c86cf0bc41b351a183be067a8c5c3f100654536018802f060a0f6285ac233214b1b443274fd78c5a1a443284fc384260adc1224f4589760f6c2124f3b801a004c4674ee18d9a0a62769c5c50be216f2609c2bf049517be2f792d50b752fb66098c89069e2fb2609c34d0696304a74dc5c723e139ae2ee860c9b6f129c26a4da1a42600cc09b831496631d541799107075245324ffcda117450f8e39685bd0b820f8c65849f38e621cac2b349bd8e560c4a330d06d078d136626c86609377118c2dd49b78a0e15a24d7cacd113f0d2c572469d913e1a724d6c05b1dbd269e2fc8ea6933f0a94902499b8d762cc24bdd0f90a2525ce131825b01d525c60e9819e92d7082c122495f896227a24a0c4a90a7627a23e2c10300ce07943e248e9895a0f342054665839a3a6a274c4e911d224ea274c90711d219944b584e9125201ac03485790e7e0d3c1a5897112f63b4c19e93450686267c1c88731134e25cc4dd868b255a134446188c9103e21e43cb896322c6)))) (q (q (ReplayFast.packedGroup 6 0x9ec32c91fa8e0f1c1c27548d3843209b2443c79b00f120b67578f511d751fe60eb8eba8fdf1dec38647c581c6033c275468d81e20dee0078e5084f701c403b80f3088a10e47618ebd21223afa10ac1d503a6437475741b388463afa086c1d51d5e1a340eb8ebb03a6043475880e301c2036c06a8df51bee080410a820b04263acc75b837b06c23d840f58a1315da0e240d987dd0ef209ec12991b30ff11e3601d8eb28d1b0384123866d25463afc070824502c63abc346854303b23b1a346c0e1048a058c7578ec90636091c32c81c302b61f2c85d88470f42003c728843900ee001c20741d18f3645240e8458985160b8a29cd1231d79101e0828eb8873b07840b54345820a09ca0b9c03b08961f14419407b89861bc2008c3231d5d003e0078ec900f63afc0bf8ec5086a025c4168ebb002205cc757832315b100460078ec902fe3b1403d8ebf080e3b0c88c8ebd012e20b475d92cd00ce0c6c1a28eb31b8e072c29d93cf00221f2c75c88470562257c1ee8ec6868b0c6c03d8ebf001e3b240bf8ec5080e3b0c88c8ebd012e20b475d820b02e63abc0e593cf0f92221c1a28659225101ee04b807b25450d16220875f0d19025e75a83451d7205fc76285391d7e130c1ce8eb7040e0a940078ec9259a03fc03381731d5e0c9404b823701ce1fbc16088191d760efc4694539801e3b240bf8ec5054a101c32d84351d86446475e81731d5e14ec1929164868b05fc75a878d0a720f141a245398f1a0c6c7628067001e3b2496692eb1d8e0ad407f82e721d21c1c1378ec30b123afc261839d204a04041398eb71d76074c75782071d6214e48c4478d9d8a019c0078ec9259a4bac76382b501fe05cc75785390f1a0b9c874870704de3b0c2c48ebf09860e7481281011d6e3aec0e98207065a4624758478d9d8a3b243b583c51d760c843af8aea801f03fc8d48ebf235a3aec0078eb9056a1c147cf817f05ce3b141de91f71d6a0ab419081731d5e072c9e7878d0f9147de33686d1279146a607f9095003e4222007d1a9001d46b68d480ff235a3ae4007c00f1b8d46b616083c5235920b607f9095003a0af4123882d128f19b4764482d857a0074123804f009a1a0c5c843998086107a04bc2a3038607640eb81d303aa3b1c75d8eb11d5e0efc1b08323021a0e644169153012d0e7626180ff00ce022c4a382bb1d76039c13982ad038607640e98eaf1d8e0cb408680970f9220c489691f71d664f8c1ce8eb8a7c70a2c0f590e8812f025c9f153f185824224261802b01cd4fb61b081909dcb00240058ee4a26f456472847e39d5e196429982070fc60b0475d47e38542072c196913704791e767578223866e3aea102c20501fe3942102c2050cfa3afc3368ec901d200ec21c80730f3a04143f18eb904e2088a9f3c67d1d7d4f5e2a191e0a6bf19f475a51d1840a0aa411c40b78a66150c05b4a91839a3abc0b98843908639424fcc83d229227e418d833702b63aba4fcc7f70fd23afc32c866d082210e476448738aba3b1a3ecd1eb1d69185634b826c8203019c08080e68a6f10cc21b8ec30c2a3b12088c53702210f061e08ec68b0b10cc7f443c182ce01d441e8fe903de04140fc81fb02ea10cc75c8ec50c1214dc54889f91a7227a4205887307820f3c3ec8584a26303a403c504b81d246f49eb49c7887210342dad1d100f102ee04182ab22cd01d60b18069063612940b98e510b6a3b149f680751d7e12b49f38ec11d6a023415f80e680eb059c252842300d2059c0b985b500ea3b0c7628e510176058c18d865926be19f43358eb71d6a3b244e3844d226101d605d80c50952129c2558ebf1d823b1c0468f4525d601d475c45b582e6394405d80c7094a059c18d85b51d8612a42538ebf1d82448c7a28ebd0cb219f49988eb50f36450411d45b582e6394405d80c7094a059c0b1806920963afc9f784b1095a3b1c760861527e202343028eb50eaa16d419a82bf0e66039c4cb86a90cea137c9ae504b8636448c9ad841d1d7a19643ac8043007a0cd48258eb4a7e3131c0b1831b00d205d47f493e71d894fbe25891e0a7db059c05d80c51fd2041425484a709563ae475f8ec11d8e01d47a253e78176031c2528437095a3b0404680e705763adc10393db846e44c689880789f8b0f647e2403580d646f40388eb3006a082c01e803307b23af29ebc64b1d6547863c28ec692831e1475d40f5854a03d426284bf1d8e3b0404284a900ca4f949f3884122ce07346e34843a7ca3ae407a803b00e61f163cd883d098a12fc7638ec111d2150c29b8eaf022305d476240b782d63aba03dc0ff00f500464a08eb5016e004415080b90186031c15182a702b63adc75d90bb04261e848de8e5123c23b0c21788e908223b0432c86ad049a0ec492040b79086211c85d87a5022205640ad8eb1000602dc0e581cd011201c475d8ec71ca20af49f687c51d921624761401192823ad49eb8e5101e210dc8de879b229205640ad8011018a102a9ebd3d727da101c76453d79d86478406284b102b63b1c3e482bf27b620c475d839d877e0e728f0c9e927ad25061528325040647dc8f087ef0fe6450485d88470f3604440ac815b1d62004400180b703960734044840b00e23aec76393e51ca20b043e28ec2801f4fb475a80ff02fe06147628ebd054a0c949f78eb322ba3b0c4a08843108a) (q (ReplayFast.packedGroup 6 0x3c728825300de112475c87c92176018c89687a11d6a01cc002823c84a700bc20e81591d8e1534762806f217611243d0811e82b303cc017841f0cb21074283853300723abc05c810b039a12ac8b980811dca3ac475a81210c29047e346807880c700b41588062823701cc002823680df00e4757810b0a660562031c67d048d004601c801080831f448bb8207065a08da01cc0b9021600bc08d811d023e3ac4040803900820ad416082bb057e3ae475d8eb71d6a1a341b0806300de094c75f89f71d8e32c476089cf095e44f2129c039057e3ad41608ebb05763adc3d38039057e3ad4031811b1d620b0475d82bb1d6e0d8410382b51d721a3402080e5010202e4085802f0fd645dc8b487cf22ce09640c884ad0d2e0ab2037c039057e3ad415d8eb7040e0ad475c868d05823aec072811b1d62047c08e80b90cb201bc75f8253235608e2156c59d08da3b02020c03901a2046c7588021004e07240e38ec70db23aea01cc0270042025402080e701d200e475d82ad1d6a018c08d8eb10102047c08e80b9021600bc01687810f0a1ccc76381c906563b0425790790b3e1ed48c387b9100e451c442912d109a273c2f583590a660cbc1368eb71f72437c32c831b0de20eec37983bd21c60b3c75c432f8d2e18d422a8421079a3afa195c6a91e5d010602082ab89863afa020c2ab1d860ab475a867b00823adc10384a500c6046c75880810172042c6fa8df7098a12fc7638ec10392167c9f283cd0f6a459c3dc88cf228e2104426865d0cbe273c474845506ba0d8c29e869920f50aae06980391d76009c18f404182363ac402081c9098a3b1a020c4a5055a3ad4031811b1d62020405c87b50f72451c42684a5021600b426184c5097e3afc7638ec10b3e273c1e682aa80730ab475a806302363ac4040811d0172042c0168391038e19ec33f91470072129426184c5097e1ee475f8ec71d8221342cf89cf079a0d8433b8454807319fc8a3867b02363ac41c882ad1d6a047c08e802d007219640378ebf04a6010475b4253838e02e4085802f040e0d847dc8fb1032212b43f5859d1d8245a4236869704b1010637286748073009c010809501ce19fc8a3867b02363ac40e38391055a3ad408f811d021600bc01687b7204a00e47608f250cea42cc75b859d27d900e601790250cf6046c75880810172071c1568eb500c6047408f80270042025407387b7230e46c433f882f228e0e44085802d1bea1aac33a8eb70efe081c1b08041091e094c399803903220e3c197832b0c4a1ae42d046ab80c61a5c3bf87330d5638ea812c67b02363ac404080b9038e0ab475a8063005e047408f80270042025407387b70f72213433f91470722042c0168ec7204a3b042cf89cf06c23adc33a86ab0d2e1ccc22a83cd1d7e158421050259d623c94797c46d08ce17242de4f2580c61a5c3568e3b9c763ada3dbc7b71d8e12c42578ebf1d8232c6210909b1e5d1ede4fb8ebf09523b0c3db84ad1d811ede3db84df0dae32c24fbc55d084119fe33d811b1d62071c1568eb500c6020408f811d017200bc3da867f1d8e27dc25484a71d7e3b042ae806f1e8927de08d8eb1038e020405c82ad1d6a018c33d87b5004e008404a84a5107f3fa407347b78de21e3e354877f0e6519fe2588ebf00de220a33dc021004e025407480f301ce12e476146778d2e3adc33ac37504d90ab60af82ac8c2b19dc33f8732855b00b412242ab88aa0d6430a40bf9d86040c728843900f102e605c86e5017e0a84102c02d048d0306155815c817302fc150810b005a02e425c84c3098a12fc7618ebf1d8e3b04060824d06364f941028eaf0a861994155d0bd11d1081601680bf05420304126811b023e0cec19b8ebb26263c92060c6ed017302fc06380b9054200bc00d8021004e00b404a80e7018209b475b82a305563ae475d81011ca2091c32c866d0cea19f41028ec91d7e3acc88f831b248a0cdc4e381231d5e001c3db8eb08183009c1508021017e00bc00d802d264e030412382038cea19ea060c02f004e008400d932706b202fc150810b005a047c28581231d5e11b47588ec10182196433e8ebf06ea20fc8f040c1849a0ec44fb931a817f00840138eb5055a0a9475d8eb9204a3ad425f8ec109863afc1e684c51d8e0aa475b82a51d720ab475d80c1017e0a84085802d0dd209a4136828b06b20dbc7598eb10406273c3e8878f00760dea86ec7810d561cca84dc4bf0d52426a7efc2b50ffa039c1738f61898a2532792c2ab1d6d371e03180f30642437c8bb80bb03963abc0ba895f9e4a3b1213dc2af04f511c607984c71d8211c425384d2905b042404a80671fbe1fe615a91808e031fcc8a088470f361034003807687c3025432c83e11d6a0ac4262898a87c3003c7288659095203cc0328095098a0ad437887850d2e3aec10a91cb01ce3adc044820700723ac210ac2ad00d2070e75781cb23d5043606884bd0e021ab41f0877f04320a7c1344097810609c48934095812a3b0c079810d1d6a070c04b81d503ae20b472840f381e60dea04ac37b012a1fe207bc0f71d81025604a81d51d5d03de1ed9088812b043475a832d042a1f24896810d1d6a0cb404a8ec9038603847a880f721be03c47598eb71d7209ee14591b6812b043475a81d503a6075c7578eb11d760cb410a80950f9242ec002912d0f42) (ReplayFast.packedGroup 6 0x394404a8159056a3b0c07380f3094a130c25f84c51d7e3b0476391c1010a2114420912d0dda0fa401d8eb322763ad48358fb11d763adc374900f06de0dac7dd40f590e63aba05bc19f1d61019675f8eb500ca03d47594065854a019407984a501a6003404a84bf098a3b047638085079a4f9408891871072459c896879b1082102c05b831b023644da088c1cd1d5e003c0888e510b6a23a207ac2c301ea210a04bc2c3097e3b042628ec727ca0f34042820100ca03cc252800d012a37d46fb82350416084c7598eb7054609c45488097230e459c61086f72362210412a840b081a1a6c05b85410a7a150c27a8eaf06be088a0adc1cd039e1e72091c4c3020a02544c5411f812a130408f82b1020a262a08fcfa51d8a11242608eb902461094299855d0aaa3abc08f879b22920924123831b057a056c0e58eba824700c48944121812a04148e3410d9d66034c0688eb9021a1bc43c593ea821b3ae475980e901a61bcc26b84d50c1211bc7638467021a4faa085c68d065104061e993e921123b2205fd0911d7902ee317865481733adc82b8eb080e7041c039403980723b242638fe91d721c0c25c809500e63b1405d8bd901ce022c75b80b91d6a19b47a786f081733b1405d868d0e0612e405f91410f36003c05c40bf9f62437c32c8321064a1bc475d8eaf1e9e13e205dc68d05420b0415d82bf1d763adc75a8321077e437c8bb914110161e6c16582711d66457405cce5100f2110c21b8ebd1d7e01de1e9908880e71c0c25c91f280c7274c72840399d921c0c25c810900721964416866d0cd6394475a8ebf09ce13ac03186211d89018e21b80631d7a120c76084ad079a103438088471f621e9475b807704f61e32031c03d079602548f280771d5e1e6c034883d02b20044206404189ce173c27540399d9212e408482950e0600e427384eb0d8a186a01ccbd9052a02547a78158802300340148019005602349668ec11d9212b475f866b13c9003601780631d7e010475881210246003425284b1095a3b1c76085b90f1e11b2006c00d1d8e00e43468011056a3ae201cc0391d5e003476380bb00e63aec00691e080e700e475780731d6a02e4085832d017e04046fe40bf817e020c15d8eb6817f00e40ae8eae80e70afc0068ec700823ac4091812100723abc05c810b005a004403982030202093418d91730177072c4a0407386f6018c75f80391d5e14ec762853301760034763801100823ac405c810b005a01cc3d981cb1d76185c05f8ec1001a3b1c0208eb10246048401687830e66091c0318ebf079a003476380110cb219a44e38ec8817f12f49ca407380c63afc219800d1d8e0104758802f012a02140008ec100e612f42dc84650f4a1814237885d0c0e134a05dc00d1d8e008401383dd1d8501863258ec880230084013809501d203cc07384b71d8500360208eb10022003418d802d017e3ad415e824d02460484101400d817e3ad400882bd00723abc0e680631d7e150c0208eb10246048405c810b005a19943e5884700c245cc0418085001a3adc760841306de1964920824d0d5e0ce43994061805a02ea008c0bf1d6a00b475d801100c21a3475c82b10177081432c824680c33aec0318ebf021600e475780110cca1f2c4239153017e3ad40e6854300823ac40908061017200b48b980bb001a3adc20982b70cb209343aa8340817f02fc75c80391d5e07340318ebf0a8602e408582b50cf63f2c080c0411d6200bc0168083010a3adc0808ec0817f0dec34680be820312fc356826d033a11b205fc0391d5e02e40e691ea80df198c79d8412808301040378eb500723abc0e280b9004e025415a867b017e04048f58e50817f00e475781c50102018c75f80610172129425f84c509721ee47608ec71d86211c1e6854327ca102a020c0391d5e01bc75a83251d720104346823d00c63afc0108027012a02fa020c68d00de3ad401c8eaf038a018c75f80b9021600bc07282c105763aec75b832d06c2010411e8191095a167476086eb08d9094e8e08ec0840b018c75f80391d5e042c0108027012a03a407980e71d8612dc2598ec707a23b02037c02d00de081434691c91d71081612980391d5e081415e8ebb064608f2102c06f0409094e0318ebf0042009c04a84a91d860afc97e406f80c63afc016806f057a094c122831b27de08f2129c65900c63afc01c8eaf02160084013802d012a03a4079868d01ce3b0c75c84b70966431c7638ec106360f42037c06f128d08f601c8eaf010207140aec10b017237f2037cebb00c63afc0108027012a0afc03780bf894a12a441f406f8072018c15f867b0cb23abc0e280811d7e018405c810b0042009c04a91870f7220e43da8831108e1e6c85d80110cca3b1c26280e7017e10c420683cd1d82123c1cf8eb706b21ab4920406380c600e4757806f0cfa00bc20f8063063600e4757802d01ca0934037c3251d69018e03184c11d8e00e475784a5039a12d476180f3021602e425d8ec1010a37f2031c01b00c63b0c037908d1ca101be11e8eb9005e1074299841f00723abc085806f0a9a3b1c0e6815d21761a3432c80b9262a4d7a037c23d1d721a34017841f0cb2107405c8ec500de42ec3d093151d6a19c4764844d00f108f60318ec30042009c04a815982121fe2031c02f083e196420e80b901e60564763854d1d8a))) (q (ReplayFast.packedGroup 6 0x12a432c84108017004407480d1019a032c0078e51001a02540b5807500463afc0318eb900163ad419b833b066a3aec15383bf006a1e6c3d190c3101a0b2c0328eb304163f1475e83530cb24302032c26f077e0a9c18d801101a209c475b821304ce0d641cd400b80c63ae40118ebf001a02540b5807506360044074800f1ca2017c11a82a500ca03cc761843303de01e4085879b22820f0411b800b0f0a1d548b38ebb241e071c05b406580c63ae4152800f1ca2008c75f800d012a05ac03a831b002203a41a9823b02363af48a08ec90f36412a031c105002101860308ebc804705d40088fe90022101c0078e511d8a1124006809502d601d418d801101d207ec0fc80790f421e9440c885d0046182476390c51e3a1e1475d83bf06aa00e62bc857f1a5d008e9f481011d923af43358f4508e100460318ebf0986018c75f80971d6a01940088eaf03963aec04a806d1fb63adc011879b22823a4a008c01100c63afc03680971d6a003404a816b0636008c3cd914121be3adc045921e8047004401c8ec300c63afc0078e51271e14e2008c0391d86018c75f806d001e394401180971d6a1a3404a806f1d763f6c75b80110cb23ec48a0879b017e15444af40bf812e3ad404a80631d7e01b40378ebb1fb63adc00880651d5e071475880890fc6039a008c06f1d76019400881211d5d004601c8ec30022018c75f80230d1a003c72885510aba3b1476384490c123da40858ec110b6134c0808ff280df01940318ebf0396073c07a406580ca3adc04580631d7e01b404a921f00c60aaa032c0391d8600440318ebf0046025c75a82a5001e3944346805f01063ee48b3865922ea4e3c2c38ebc807300440318ebf00da008c04b8eb5054a003c728868d00be025425a8039259a039c15d8eb7010601948b38fb922ea19641ad80be80cb018c75f806d096a025401c92cd01ce0b0475d81cb039e3abc7638e1b0dba4002008c06f1d8e008c04b8eb5054a1a340078e5100ca070c75d80631d7e01b400886d880df008c04b8eb5054a1a340078e5100ca070c75d80631d7e01b404a84ab095e3b0c76082c122a901960318ebf00da003c7288023012e3ad4346800d012a01d40b585510aba3b1476384ab095e3b0c7608039002245542268079063e0aec3cd8ebb080a3ada031c00d012a0194062806300de14cc03a816a80cb025c75a80651d8603cc0078e5100460a94346811b007101be031806900de12b42588ec101823b1a037c0651d86008c04b8eb5054a1a3403780f38cb600e2060c0651d8612dc0078e51012a4554060842d0a6e4f6427240c180ca3b0c01180971d6a003c72880390576196c75b8fb10fe64504423879b081e001c45240638046025c75a800f00c501961fe8023012e3ad4152800f1ca21a3404a8065086612a40608eb701160aec07380691d5e044447080f28223072c0908eba8183025c01183fd00ca030475d82c10222048475784f901123ac40e491e0824307348f04111812e3ad404184a9001e39442198023054a1a34079c05f01e5030604b8eb5040e0302079c839110d03060078e510866008c04b8eb5054a1a349ed809706423ad204bc2bf012e3b0c0358039012a4b348c0409780d6008c346800f1ca2017c04a80f31d924b3437b844b01ce129408884c31d7e025c26284bf049a3b1c760831b02b602140608eaf066e4cdc75d40c18a8603044748003108e1e9410041119d924f9c32c800f1ca2112c011868d097e3b042da91c081e719b40798ebf004602541238097131503ce338812080473ae40888ec9004603cc75a82b10ce2048a079ceb9004601b404a823d01e63b0404687c081e703cc75982231d6e3ae40ac8fb122821e6c11e82031d86008c03681111d92003c7288095094e371c75d82b301ce19ac497423d9d72130c011422384063b0c75c802300da0444764800f1ca202548e5823d0c9612ec3798ebd1d8200f421f882881e7080c7618eb9004601b40ac809501e61e6c8a091d11d6e130c8e540f3801e394407991bc8407080c75c4023822200e4011420589ce010485140239d7e056476180231d82003c72891c1108e1e9421980f300f1008e75f8ec30952003c728843301e608140ac8095011a471c75a8223004608541248eb6842b0abc1734023840a025404691c71d6a3afc0798159001e394415a80e70046094c75b86ad04da0e9c10a8eba84a712a40078e51086603cc124c2a9064d08f61578588844704443828ec8840b3afc0888ec9040a06440ac811104463ad41e28ebb26c21fcc423800f1ca200e425f82531d85088e111877b279204444a3422382223e7c76442058222056475f8ec9001e39441018ec31f3e12fc76091c1108e1e94100803b05223aca101c11100710806219883282b304447648159032106262248609031220ca0c8c70502bb0ad4173415982223b2438281111d923e7c08882d100723b0c32c8ec90d2a056475f83e1078a48f20acc65902430254261806d01ce00ac20f4111801e394404a92cd022219640c88eb500d6048489d8eb304023afc0ac815c84030ac4091419182224b3404a865b1d7e0ad45bb41118222003c728806d1d7e10e44e5811100da01ac034868324124bdc088806d00d6003c7288ebf08723ad403492011d5d05ce889824682bb05cc761411b88720c9a088d2cd001e) (q (ReplayFast.packedGroup 6 0x20e041902a83671c9c39781b287d31dc48df43e1829201d21eecbdd02190f462e58f66879f172c4b343cd8da201121e5c6cd00890f2684180ea878317248f843a1874e438c1e3439f874e490a1cdc4ef24fe02521cbd15106e5040635d810086f7090410e436f8e6e389a1b1c5e10ec10d860ed837486bf1d5423e82fb07624aaa1aec1870b490d6e3168e8c86ab0e3c35e88d686a71a549d1433b8972001a19cc5910ac90cde2bd87d48107020c81b43338d223b62197d35709ce188a0d6c12d03590cae6d792ef159d0ca691a8329192e0d3c673432986920d2c6ac432789721c1a18fc6e901cd06562fd819485130e3c048880305110ba608e830485971afc9cc42bd8c5a4c8215bc2ef06fe0c3a156c199265d0aae1a08343057a05ca154c6c90ca10a9e6d6831281730ea405c42a3a6ea1e1a150c2f3200d0a561d082fb1cf90a461d39375243502ee36180ba8183059c88d80c1239e4a42141c5031ce109ee12887c284e313c439f916c84b315dc2ee904c84ab1db4927400f8c5e008c36780bb124e0834029828d001d094e97392850ff909363368c1284930924517837d145909261c3838114c508f61c78389175508ee1c78383173d08e60369236846f1cdc7a34235833e06940ef85ba8447010c20e421389461724236849a840f1d443c34203a2861e1a0e0c05700a60702100c1d703fe03441dd41d384a2018208cc1192579074634f839706c9073e1798fb31951073636693548397055c116803a83930e0c73141c7822a06820e1c0f9036b014405641b3808610820c4c22d00df1dec0378f53062d056e285850921090566909873282ab22ac61b41239abe33046d141218d620a7425f89e0823f347c65383491869046e01881118576099a086c57f0fa9042e36382610539040626786f881ef4dbc3be40f582c60bec94b40f38d9a0b6438640e98db6179a063d213062d03161fa91c481871c6438a8e268183015c0268180817f0bcc62040bd8da60a7a05cc2f30f52441c1e3833f00ae0b7a05bc3a90411025e5e4860b0e3213b204ac7290e620d02042c4010ccd020e9e8843f1d3d020635b84530fa64da203cc6e103f6039a009c06b002501d62c78ea280df0fc41fc8527213d01961c786bf1e41018e1c786bf1da1018635a91ba80bf1a1c37c403b8da2195201ac6c704c21ac2011c45f0bd10046115814f062d003e05580d101fa4364134400d83a63bd487e81150369002e3978727067d002635e86270505001e1609020800b03ec02980af2102464a001c2b1223e082c89d82e32652016c88382328003000400881051d720a9c75d82a31d6e0a9475a80c70186001c757800f1ca2000c75f80050f364f5c4fc400580223fa40078e51020a3ae40018ebf086644c2001c001054e3aec1518eb7054a3ad406380c3002203a406980cb001e3944006867d0fee0ccc19c88950a6600d44fc879a8003001c757801101d2003c7288001018a3fa43ec80031d7e003c72884ab1d8e19f408f4003802212a47f4400180c600240008eb5000a001c757801101d2003c728805f224a000c01d8dfd1d660c6c0114005801a0254041808501023adc7608eb104260dbc1749241034e1b1c2d9877c80030024005800100ca1e6a000c01101d2003c728807100c200040024065a28245240038eaf002200340fa8e9322d602e2005c009000e3abc00581210009018e0038eaf039a3b1c3c2800880c300440038eaf1fd2073476380e9001e394499880791d7a4f942248ebf1e623b12002c0631d72001c757801101d2034c0078e5100be20e48b3912520461e6c8bb80050a6601e411c84010cb206ca005c0071d5e0044074800f1ca2020c04080bd1d6e3ac47d0913480130044074800f1ca2001c7578ebb039600247a88eb48013002c0078e51001200ec75980238416004406882448013001c7578ebb0396003c728805f002203a48928ebb000e3abc000800903a20044074800f00e23942005cebb00163ad401180611d7a00340418eb7042602147608011019a26b475980090636001c75781cb01d2003c7288155226646f2030c0230012001c75781cb00223fa418d80071d5e3d2c0078e510f364e3a011c0071d5e072c0078e510636018c3c88eb88027082c7e2400b800e08d419e40078022041400580071d7e1544762800f1ca2008c22480131d85008e00580071d7e157476385511d8a003c7288eb9002203a4085885b00263b0c255860909a604049f48ff301ee3b22009c1070021001e75c80231d6a0a94005853300c21e6c41e914100ca001c07982390026103a003c1751d8a002c29980610f3620f403288e91d823ae40118eb5054a003c728801101d21e9442e914122f20344066800d012a37d46fb8ec3095227a44cf840b1d7a196432f865d0cb60f240038013079e3b2411b810d135a08340fc8eb7063a0c843ef8ebb11361e1424e8ec711e20622032c0610f36008c75a800b0a66003c7288433086e3b0c76280f30a9e01947634061801e394400880e9237a01c403c8eb3007a10e4030402380160044068816700463afc2ac856113a9008e0058167002203a4068800f1ca2008c3cd91bd12d63aca011c83d0016059c29980231d8e004406880650cb2092a032c4b1107a00440078e510b0a1042011c00b0a66004406885570abe444c7f493e5049a) (ReplayFast.packedGroup 6 0x863679072801f1f84007401780da01a403391911bce1f8c7b2400f802e1fdc49d8021002e245c0338069030215bc00781f10e6a24a42748319062a12bc398877111c60e0c11689031dda3c0c48d4021802e1fdc00b814909d1005e03680671276036c093801708ea1f84494859b122e020c45783e70c961a0c48e928710c213a43d488c30f91005e48b80db002e01b403480670042020c457864b06261cc426b402182f6036a00bc00f0042005c9a640db922e003c03380690fc206042cd8929127627ec007806700d207c447181810ade036c010890b0696241c87e8315268e067c3f985db0fd64d4c34185ae8fd7176c39a935324aa1d044c287eb1325200e216864b1f991fae2ed934b131a13cc3b786e5132a3cfc3c2899923fa1ad43f589788ff31a5432747f78b1e3b9a3e4c7c90ec11fce0368069211d1fae1c1835c86cf0e0c1b347e3887e39823f0c1fd001d1f7e17a865c8fb317643be47938b8e3c622d9c6b520f502f605480bc8b5f465c49645398eda1e4a06ec37d0a7100960a6924b26c5003e01280dd001d11d623a85810af6277223ac9c30aea26fa007c91308ea003c49d4475869a242a06ec7551d9900964838913124a003e0358069001e3bac3a78405214216643ec400f9e2a1a4478a86932142164c78a80dd01be1bc431786c3019a1d2485080db00da009401080170b2e166449489491bf2176c10187df0fc2054417a90b90e6616cc3be864b0a1a02ac2d7800f122e24b449089351236100423a47e1828213a23efd0fd09d11f66036806909d233646fc47d3a20213a23e8ca55069629023e7ca37071a2e02148c3a7192a0a423e4c73f0e8226223e0c1871a491efe1c0838314711ede3e090ef05f21cc43db814906321efc297805b1f4e00ca3dfc7c90f7e43bc397877b0a42193a252c4a51d564d6481c47cb8e7a1d0457247c98f8243bc39588590f920eac1d681f901ce1ff437686948f931f04877872b05451a060a48f06836f1cbc3958731036e1a023e0c149220e43c445a47bf8292441c18c90f117b21efc065807d22b206023dfc149063243bc398852d00b60be43db918a8f731ac415d934485730ae425d44af83fa43bc39881490f8214bc2e3877b0a5a163c2b791c526c61ee4878910712221cac42c82f90e5e1edc18c82311d9e193c05987bf0d061f2457b8af50e7e1d8446188790e5e1cc4257905907fa11441f247c9990a33dc67d8a6d1a0234145cf823b09961dbc2ee80910d7e1f2470082588f93138c3eb868f02d6482c8548944894b44342528ea08f83052418c805b21e2244487782f90f6e0fc43dfc90f00651ee68788af88f6f0bdc87747b5a2a2483a3d9c6cf07e6174c8cf479b871a1e6a3d6c6bb12c11e9e319820b0ca11e961dc92848f47061c3f0442b88564eb23ced033207a109c822479ba69e04b426a479196062b041a78b268f1f4ae414d44759e0240d423a90288f1b0224838850b038d1e0e1a68aa08e431d6c2b48f570e621c02383d0690a5d1c065e3922e8db72b7c584834d169d1b6615f82448d5b12a429646ab83460492354c2f30681142e39985098a161424019469f87120e0c576469b9422289c1a68a148d3315d42bf8b468d2f2db455c82c91629188e3c3833b0c451a368f793cd0ca919fe3a788588cf715d42094677892a124a33ac4bf006916ce01a82610d8e39dc9e1877d0b661d243fa87328cd30e0c1bf8a4e8ccf2ccc0488a248ccb022c910436d83ba0db49df4663878e07e4003465f8c7618f4254465d874e0dca030d2af0f5a01822a0c5412155196e2c0857f177519661bf8a2c84eb3ff478582752029188697587868c37075c1e282b307760bcc3aa83428213042427546158ae643544ab844e8c271d542f887868c1311445e4421d84be18f410e45fb8d2a481a2f7c6b501762a6a2f5c76f0ee2301a0d6c8250fb606b20e4c7710391179e1ae87190fa9178626786fe8b731adc11b45b589f601d42c7845509520f4c29445a58eba3b2a2d0c0ff22b1162626893c48b0b0f9c05d455f897e119229ec53d14d915763a985f30ab71e1c0eb82028ab30e4c1b345578d6a1adc62145558d6a2b3a2a7c02f003e05422a0d00b1ead0d9e0c384f313220d9a29ec12d19fd14ee86993cc8a730e4c1b34537a6a2222c265857d0c2113e639b8739182913d639b8739158913b6582834f1585139e5678a69025a33f2272c5030bf247c43a982570acd135e395856889ab21a418744d38a0617e48f887530f0e4b640ee93be8983252c2a782571ef912ee395873111a512de92c837f071a29aa259c2350b8112c660f8ace895f1cfc27b85dd0ec2306c2a244ad998e0d2c62b44ab89ee21ec9b440818bba132c04044a98272051c01944a78d7a2faa19dc107067506b61c681ac87933d0c1e444a588624eea22dc45b234103b607691da893b164c9b344918b8a17ba193c109064d123e36990ec8907184c248447b84de156a238c5d318b511be16c8ee088ab163c9b944398d9a49ca0e1c5c71bfd06ee0dd81c2886f1b0c7ee442585e6337a209c73d1c590ece1d98d568823019c988440f8e6e11ea169c6cd05a5103635e89aa88171b24390418d85fa4ce201fc18d0f7e00fa203c0572205101639491fe8107020c9e88437085e10a474a408381061014221843b1d39101681484491d21)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4bf241ec00f1b411ff600787fc9073003c8574837801e48a2419c00f1dbd109600784248277003c09d42a1801e0a821d2c00f074904f6007813c9063003c909482f801e473a416c00f264d20a60078e38902b003c8ee480d801e22da2f6c00f0bd9202e00791d29013003c8714807801e42c2401c00f21091fde007908681cf003c0734033801e00ca3f9c00f20d11fc61a791e68fd7003c10483b503f61ff23f4c00f05ea1b8410486e3076a07ec7fc47e18c7632ca3e9d1d516451f2617d83b11cf91dfe278857510ad1dd62f88ed31bd216fa3b9d2230b8513061be838314dd12463a984c109c902d605a85be865f17142f885ab065e1ca4248474b85e6088a360c39112c517d61c0837f16e502e63aa80b8894f1b4c054829c879f0e0494443a1801e4dda1bbc02d16e90cb62ba916c84cb0984995803484c70fe44e2852e833702cc47380510a5d037e73891b50e5a197a006c0df0eda066c132832d0e9200346b5837704c648f42ed85f10bf236141e79279150a0e8456787cd23fa16b47bf938686ef09943b6800d1ad60cb40cd8263247a17c42fc8d8524f20034196826316f60ddc90686f086ef1db4006819b065a48f42f88d850bb609946b580df057623ec56783a1150a06641bb400d865a1d2493e86d7065a09940cd800d01be17d42ed85f10d821b0c3c28ed7200a1d2c06684a70efe35b2253c265001a1dcc3ba84a70f92343c5378bb91a2204b440a47c98ee61f241d0860d1ab62edc44784cf059225f23e4c77314622a0416484cf106e4872253c32d04ca003438e8d17156235a4541851510ca1e5c98784a68e974c3c3a5477f9b0e0e84543474b982230b46198b730c1a229c25343a18e3a04b41d046c1865a1d240cd80df05ea098c639837506e640149c3465f8b92117c01192d50b7d17d61968263247913a62e287530b550cb63b68b230dae1b942fa819b065a17e43c2869509d10dc634a8436865b197c317819b01be0cb428191f525b23da41b885c2865b17d413280df04c64b843c392170fd24a3c8088fa90659197e2fa82650336166c3a985f90cbd17d631786c304ca066c2f885c50bea1b9413187870e5239c42dd86a78d2a241232fc2630f0d19760078509137600ca2fac5c50d821df2132c00f01be066c13290f109fa17d431789b50b8e14bc1fc8fa7264e1ccc3aa8f1d0b2e00346b945f584ca066c78e8597001a037c3b68d1b1b220d3c87e8ace84cb256c132407f801e01fa132c1490336171c27e800d0bea09942e0800f033626d400681490bea197c06f84fd04ca1974399837186e2032232ec19b04ca1dfc0e14265801e066c4da814701be118c254932704ca098c1b945f58eda346c567834f1b2116ae00785f11f1e188a2a1c58f1e39098e3b68b230a86037c1d882630dae150c06f83b10f02066c85087650ade1a0c2d58349001e037c3178f4f15820bd4189815b0e6516ae0668ca519321b0c3be85c51942133c64881008a87003458143a18a2a43e4306426395b20d34593419b8ede2c72006c0df0eda1dbc0cd800d0be217d41318d7e801b003c0cd80df0eda1dbc1d08d7f0a86360c14882630e561c9c3aa80e50cea19748658c9f001a0d2c61543a18336037c2fe83a104c7003c1d38c9505224dfc395901b04c619721d0c3a1033617e42ed876d0e2a36142a18d91267e49522a1c00f01be0e9c64a92ec8743003c06f83a10ea20a421d0c00f01be0e9c64a92ed033617e406f83a70eda0e846c886d70d0613a21d0c00f033617fc2fe85f901be0e9c64a83a10d061db42748d8b0d0a363a274c0df0d86481c21b877d26aa016c2e585c90b5a16ac242859b200a138c47383fb23fa39147248e050a9e11cc7068c251ab604b4540419b81be0e9c10384e90a8603dc0cd4543a47a1db43b78d7f1b0635f436b86851b0113a627481fd01be4b841d38207242e1fa45c692111f52404491e876d0ede0cb40cd8d7b1afe1b5c35387c70245066e06f83a725c22e3491e8207202248447d492170fd20cb40cd81c30e962742196c4850b36393471e8e251c82383c2a1832d19391d2e00780df074e32543e944e9801e037c1d39211171a32543a584e903361f243e9c1f90ff91f2690d8729074e48f45c689d10b76070c2e484850b36138c72444e9a47a1db438a87730ede35ec6bf8d711b061b5c2bc84e88e97037c1d3923d171a1db438a87730ede1d2c07b8d7f1b061b5c6b384e99b02463c3b040f7a4361ca41d38207242e48440ce819b0b8a16ec27480f68e97037c1d38207242e48443b6876f0b9a1df43538d7f038613a64e886cb27c108562e58f5a81bf1dc457740cd8b921fc2036c5f90acd019e103839111ee0d9200bc1050429003e3f0800f00ce005c035c2a700d305ec18c40678fa6003a00bc00f0fc24404274800f0fc2440477587c913121d2c4f680171e2a1a4c0074017938624a406f80cd00d227c427584d10d0e019c19280170c963db2033c06d00d6019c7f08fd3100639e23f1c42d1f991d2e3a5800e8f93003c3f08f150c9625240078eeb122e003c6fc80170a861f24192890a8f93003c494806d00d624d47e945af8c4e202226bcfef0ec112be38a871d22d911d6278836e81b708b43688ff4801f003c26380df019a24ec3f08929122e13ac76d929f0b061df42468611111a231488793291259) (ReplayFast.packedGroup 6 0x1b8400241e38dc61b5c36e87550f0e1b840f143478dc61b5c36e87550d063d841d4894d068e27b44ea924322350d1e966868303c6016c1f7882f0f4d078e36486831e460d1c31881e30009216e4fb8ac08e0f4b3434186c90dc61c1c2fb86e101ce13845ce4707937e1a0c52e82a90c661b8c36b86c910b64aec02a899f07720ec41698706933f1b744d54707a59a1a0c38390e911be3d8a42dc6830552267c0af86dd10b52dd61a78b02937f1a0c36e82a90c661cbc3aa83a9137d27461c3837d1545216e397872d13a1120e3b8876d19e10a860b38b7510b6205436487550d062e642c38995259a1914150908b0e620bf42418ef896eb216c40a868316ee0aa2548c6e30d921a0c4f6864e93571b8c34189ed0551216e42d92cd0c5a1b748458cdb13561ea2155c72f05550ce60b383388247138c3b78da7024639224eec50713b9267e367899e93a31d54155485b90b61a0c54889d090b72a4440a8b9b0b0e1b2418386831752378475290d31dfe120c5ba82a889071b8c37087a50dae1d54966805b0466216c7b38397101a0bec25d848326d92ea654888150dc21e9496686e301ce1b2434184db173b04143864b9b952220545ccc6831e462dde3198b758e5e3bda002d2cd0d06136c1cb870d000a084a516c3f114592dce1f993a295ef1db45b442938bf20a4a548d2cd0dba2a1e1a783a114d12a16183838b0f9d2a0e1c693a08a5f4b3434186530cae1cb431886330ef612a429749d18b1e3e4c4e8877b17e92a0669586bf176129d61c5837f0f9e03ac5ce49f98fe627e2535ca6b0d162a9c591825115dd29ae8af8ab694d32c0c3458b12822b04548674a658da24c12531cb130d0a2c3a52acacd06fe2bea158c24705620a6251bd067156d205640a875d1eb92056345868916c91a6634c8814945f24bc40148518c5a1d64966868317220fe41f8885112c128b631683f912c127e625492f8928b1a0c5fa92cd0c9e1cb43938944929727e44a549fb8e6a1a245598a2311fe2cba4fcc6890af62d224fbc689159927c62bf85751b3927be5d4838f14e91e9e36487a7137d05a60b482aa93db18cc123800a93d34b3434189bb02be055a3d3c7a7067d00e601c8d390aea34c24f2c15f0b42278608b818093bb1d6c96149d58d923c8c7fb865093a7146c39949d189f64bcc8059370939f1a8414d4063954e285c0318b1693771cbc4dd49cba59a1a0c32b865107f2055a4e3c5210ef926b6966868313592716966868302ae216c79149c3824e08da4dfc33f263a091a1a3c6c90c9e1cbc393863322520d1a4ddc727132926b6019815707de3c8a4d5c8030c620a824cfd2cd0d06195c1f78828933316840c0433ba59a1a0c079c0f30676490a4cac34306821e9c9294993a59a1a0c5fa83f30f66193c31984a8932318c42a044db89be136c073498d8d122d6a0ffc0d301c607fa2fbc755077217da4c4c5ff0f0d26161c6812d06dd25261a78c5882670bec0994397a59a1a0c4a44133872e04ca4a4c6cd101a1c32124c24912920e0c1c78b9892fb02540b944bd92de12f44bc41958a0606524b5c96b07160dfc551497989fa171c25981150b81095e7538257274d25ae55e8381153d259e27e873292c31fcc423495f82ea0d0a40acb370af22cea27fc1630679053e4a38814827f053c09f43f58ba60fd4295852907da12a21fac5d309fe1fcc25483f50a61252e58d8575163125261c482488cfb19f42b24947a6d614aa3f7c10509c21fbc9ab4945880e14ba4a0c4510385001e0fd8006927717cc31149358d7e0a2209fc13f006516ae2e285aa925f0bfc95f492d876227ba494c6bb175914561c881d089ab13c409684d50a292496417873292432c0c1a68ad8923b13c41c7836e9237046499049178a0a18da489c6cb21d923be0a488ee91f70bc412888fa916b086413545f5916a17d45ff490f85f6077c1ba490b83b60d1a483c6050405240e9848b729143094445048fb88a613dc0c390eb0b5123de3a985f90f0d23c63a8829091d31dec14f48e389fa3c740988ed2892317e424844c194ca130467447f181a2426208fc7f1023d238630080e68c430f1431048cf87524eac42045f78bee1e1a45bc95d0f0d22d61bf838b173522ae17d83b1032631cc5fc48a785ce0a5a452c5dd21ed1fc63f88c870696304244ac0a903cd221e14c829d01f60b9a442c8310629094e370825283d30e9c64a81f503d21ff23efc75305450abe1d38c9505ea1f7c189937f0516083415781eb03f20c7c13443038eaa0a42112c38d071e2dca0d0c22503420c0c7f540f78be203da058c0fb01611c1e06987fc801f003c3834665801e1992390c00f0e411e36007878c90f7003c97a450b801e142a284c00f0a110a4600782908c47003c3114701801e1c02356c00f0d59198e00786628f6f003c3db45b5801e16d2203c00f080d188600786208953003c254431f801e0c7a439c00f25d9030600780c08677003c19d42a3801e0a8a0c4c00f0311031e00780c682b7003c0ad41cb801e072a08cc00f023118de007863680df003c0374159801e05620e7c00f039d01e6007807881d3003c0744253801e094a434c00f27e12176007915490b7003c7e24857801e26b2426c00f1fbd001e0078006908f003c9224157801e055a422c00f1861210e007930c9083003c973483f801e)) (q (ReplayFast.packedGroup 6 0x1f3e0b089908ebf273c14c468b817a0a7c05192ba8beb1a244c68b63165e322c5a9433b81ee216c07b89ab000a1a2444f40f7867603dc341937a86771d74002833b0d16047a19dc68b01ee0cec4d58cda83ef03e414d40f781ee1a2c48d40f783ee1edc2fa81f301ed17d64e980f70d161b7446f800d0e6a03ac2fa875e81ef07dc3db80f6844b176c4a040f7912e07dc345822513a61a0c00286dd10a218b446f800d0e6a234440e87510dda03dc3e782250696240c3e88acf17fe30ac1b4c2f104a2061c1b448978d161b7411289d311be003439a875f91a222ec40e889711221d4434181f70d16001436e885111be1d7c1a5890305222b3c51a8c33184a2ffc4e2921c93a71a2c0028ad893a325e478e49c393862ed435b8bbc93871ae435f8d608f8f1b4c3e347cf8b9a27420d0c5f103411a2e34586dd138607f43e749d18be21dd44b381a186da1e1a07bc751074e2f6c07b921b03be0682428c62d16e51f3e36e868b000a1a0c3e7937b10a11f3e3e786dd0d16270e002871e8f9f23c43e749bf87e20bdc09f47cf8dba1a2c4df868303ee18b45b987350f9e11042bd84470b06375c5ef8da921ea23fc54a47cf83ee1edc36e868303ee18b45b9868b000a07c43e78cdd069628d23e7c7cf137e121c39a889311a2222c40e889713860d2c5678b811886303479b89c584a2176c03349c399c62e5c5fd8a5f196a320c13d8f370306061c2ed896f19ad1a868d28f771d2210f474e43a581fa1a820fbc6dd03ee1a0c9bd8cdb13560014345834b15d107de0fb8b1903ee1b743458b4083ef07dc1d2891b800a24821d2c1f103fa07dc4e283a51386285c39a800d154e08c4114821f0dba18b43ae92cd0d062c7c2bf883d0aae018c58b80b309c629ac04884cf05ea43f4784891b0b35270e00289c30749271636e8b2503ef1b74002868b03ee1c7e8278b1283ef1c7c0fb871f01d61b7434580050e6a4b3455b8ae916d22bfc178804b07221d4415149c38d062e4496683130632016411c81b68e3f1a0c36e83a5060e1a2c4e181fd0e3d270e35990651ee51c7e34583a50dba1c7c512838f156d1c7e2c0868b0dba18b496686830e3e08a41188af716be14dc599855710791c7e5c883e721720c644df89c2874b1c7c1d2871f0dba00143ae868b065126fe3b8876d1a111c7e3af86dd19b61c7c4d5c005133f0d2c56c499587220a8a4a2c3e717211c7e36e868b0e3e1f3c4a28b810702366460649458f9e07dc53a471f83e21a2c36e80050d061c7a391d14d07f51c7e3a8862d0e6a1c8c5678b810eda1ae44a282910e3e3032391c62d0e46087c7b986b313291c8e1a589450e461db467149959ee61b3c1a581fd19c632d466e894b8eda14da46fc8df1b1e1ae45df48df8d6a1af45de472391be0d2c3918ce3172e297c35c8984928b0f9c1f593a3196a0d2c6214225844a28c41c58a408f9f1f3c542838f1499237e1a5879b14bd2146574834b19b51c7638e8512909b0e3c1c48aa489ab0e3426a48358b8a12ca3f7c38f071628f238fc38104a2456c38f8e128e0f0e0c1c08a0c874b00141d245ff83f2094a1d2c75d023d0a860fc83a4832f0f1c0f58808800b1d541508005032e1b0c36b81e3102904f61f8813c83c718b4966868317ea193c41a82411459065e00292cd0bfe065c0f182f3045208c43f98bc51029078e0f181978bfe00143aa86830d921b745fa8197259a28bc37bc2292251065e9668005093e1a0c3648bf50dc61b742ff8755032e453c11783cb0fe612a441789c50e66057c32289ed024a1e4c1dc83b10345127e37185f700f1065e3aa80050bfe1b242db8683032e1bdc37086dd05421c1c1c883a90762127c42d47a78c8a274a383c755132a1e1c0b186048def171c4b38645128917fe00282a10d0614bc1fc8851102a1b244f482a88aaf0fbc9d1401387724f72002c005002620521cbc0fb0369004e9668013068f1bbc37685f703f6039a009c00500262052158c0c90dd21192091d1510561004e37283470d064dec0028013090e4b341d082e105e62f143ae82a10d321cd42cd8a691d4a138c3d4815b0c9a048c1cb83b707621eec53589d11fda3f9c7fd88d7087a1bdc6bb877f16810e5e15087550f0e1bb48534013868e0bcc341862d05424b343aa875d0d9e4e8c2cd83971ee6279400944e186fe2bb224fc75d0e6a0d3c1958aa524622bb2208c557159d0e5e3168e6f07a620d21a3c00503c7336c9668a86800b00140f192cd0dba1d54114912904620bcc4e2802f145d078e3d480058e0e078c02d86e1259a1d540028de104660d1c3c383b90ffa0e5c27088de868f1d540f1870700b61b7400280991bc208cc36491291cbe1b5c17d86e309761b8496687fd072e203407e829a83c70d1c3c281e2868f1c1c96686dd000a1b243418ea503c60ee4791872f0eaa084489487fd068e257c3f743478e0e4b3436e82a112960d1c42d80050d921a0c75281e307721ff43708f2303661d742cd84110b6e0e5c081849e88230a8496686dd0d063c8c0d986310eaa104424fd24d16e9078e36e8a90800b0a8496686dd0dc61b243aa8683000a191402d83ef105e1ccc0f183b909b61c34082884c83c71b8c36b87550f0e4f7c0f1850d005a44a47b541e3a59a1a0c2ff84db0ffa1c3407d849e800b1b8c36b86c90d063c8c31881e30772) (q (ReplayFast.packedGroup 6 0x1d743408f78938714643ae8155110b160c08f4519869a04fc3b6874100c6270c52f8b7516e222143ea874100c6273c12489d30ec2230c430887913de14643648b6293df092417a88cd0462433c0c1924913de06745c0c80316ef055c659488596e22dd44e1813f0b1e05241f085c71dc623b41f883f911092dd64e18a5f027e1db43a0806301d643d45394b719386297c3a08063133629863b687d4938735943408a610e82018c39a87611386230a530caf7027e29843ae83d102aa2fb460c8c8b023d2dbe7df880d270a039a530d0f514c12cf635b87d4827f0d3409f4519919a3c440938145026e14640ab9144845708b4440822b1e2204dc0e583ef0066123c59e498d8c5a26322bac5750b0215ec6234575985215d46134a87987215ec61248df9b2e15e46ca4501a3c6062c14f418991be311c2bc8c4a827f1db43a080630eba1cd45438189027e35942808b130db61a6c58386b50aea1d843ea88c3138621325b1ca1514d21db4583884d26a114062ca88ef0b9a052400891e91f4e14c4398850107e623b4401831694cf15ec78249f993424e6c1fa413f827e06246da874100c61d743b088c310c2248436d8b07194622e4582413f827e359223fcba11a2a343c229847e91e72fd44fc413f827e0622476c8cd11d90626543874100c635940c490510e6a1d8446188f313872184440822d1d9e42e4189831907ce0be417b8127028a00cc28c83ef14ce4e8469041899aca2a1c3b6874100c605248788011031209244e1494387e61e4a0c4c0110d72297c4a180c480230624440822d00223c4c7d383f910612cf6180825d165f0de49e181c6950f07cc5434a9586d6200c4144a918d9e3d549b24a878eda1d04031875d150e00e458687611186218454a8a91160e043435c8d73063208b45524a958e822a1c3b6875d152a35cc57bc1411e0d2a563bb806301d629ca548c12702820d2c60a8f91182d2a1e3ae80251ae52a162e28f7e818b031418a4a8390620c4a53ccf550cad29d6114831294e72c345838aa515da129e1c0810c817b02f400b84a6804b00947e883f1027529c614e92c7053d23ce3b68735142a23cc5524a6b87e220c23e6d1211f861f3216dc6cd01a20b6c25dc4bb053128ee1c48385147529760488a5c94d31ae435a8bb094bf1ae435b8ba294bb13342404a518d7204324bfc4d112fd293635b8d2a86d3350c1b48cee947b11444d348e18c06238241bc8810da219443978836946b1adc65a4a338d721adc5c54837974e20da518c38906fa2942515c389070e28aa479c6b92731004647981cb00761cbc0084673898619ca4cdc99b147d26463168990921f1ce454143af875e243a49dc7531275233e1d388ce90530dac41441a18e5606823f7c3810fdd264e36789928aaf1db4567445b8b92116a1b5c6310aad0ae61b582b886bb1dc41ae4a2f8eda384a1eec57f07b909663b7825881871c3c0614845a6524f5234ec6b50d390ece07083b2881f0fac20744258e5a109202fc6b500bd196e95390f2821f1b1c087449781f2125a2a9c65b0aa506264408188839722040e545af992a21120a5c7430b5d04ee09d814a93f72e3c66684cd20c1196e912865b0b062f3a4fbc62d276d27b6529838f170d08f611e8a7693d331e41c18a5293cb353469a8f911a792756367865093a72e941c78a72939f273c538838f1745273e1c38389146525e62c882090be6450c0f089f2897b25e423380e31eea12f20d0c73103423b4a4e2c6ed10f5147e39983d90a3e4c0a4e1d0550fa911c603187d4827f052492592f8818b1cc423882f7027e031441849ad9ffe46647f148e391c6340a383c70714260e3c55149ab9a9e0e2c1c28aa4933703ac23d498d8ea2142a4a0c1491f05246e3a08ade81ef03dc51483811479216e48d885b1979246e2bf8579197112ae2ee84aa920704b44d448df8afe15d462b48a18d6a266a3f3c7e70411227e958838d070a29e244bc1e10f0d216e2ba8cc690a348cc913422b84560514788433b86762b5241fc7710eda2bf23ebc7d706962b323ebc00515c906560ca85f9040504d639e81348fa713cc70847d18fa20d2c60e47d199260d3c5fb46898d121eee1c6838b14191a26507838f153d187e1b681dd0beb3dd418a414b86260c640a5883083cb07940f085648ba317441c3837d1709174663c8381170d11ee6db847b251a2dc21d1c2f521721eec1b9433b869a2bb207bc38f07062dba032c34b153d018e03180f71029018e031927700c60cec03280f70d1203ac3fd85cb1d0a1cd458b8b2316422a9c57787d304a20e0494c428985e22282031c06510a22c5c50b806306761a244e187350d062a9c364800d1fea087c14482c30c3e3d8a031c06510a20cec34489c3000a1cd450b8b171646248455386c9001a4b343418ff5043e018c144825105862bbc7b183c707461f5c41f406586761a2403288510ff617542e885cb01ee17d459e46898d06036a09ac73f0e823322032c0650d120cec07b800515ca0d343db8b0e80cb214444b868901ee1cd459e8ab314462cbc3e88b6310b60fac3b686bf00ca1e548ad845116a613c409a8b48912f214434480f7167a26345598b2f16c6216c35f894a90b72acc1c78a2290a31b2c19d92cd0d063fd41188229135a00bc41e47d1888e11043448b630eda27ea345c6d10d15) (ReplayFast.packedGroup 6 0xc6485c87a90eda144c0a2878d03fa121448e89650c8e25e400a88b5107a0fbc473827f178228e45e98be1179a2e7c1c1853692f30c640a290b90396299414c80ad01a2234a4b2c6950c5a3eac4228a91116a09fc5e08bd317c238745e6491d8a621ea4153831305ee1cac85c891d0c8e07e43be867725c63e7a48ec695108a23ba3c6c53100d11d2e18982f7063242e43d4814503fa138c337ca9103960fbc00a883c8a630a9c1168bd50d2a1db40fe84850b3625941188229045a192c298866f062a060417c81eb02d519be0938311026e19bc0418d79151235bc48e8bc08cdf19bc111c043216e088a298c62d220e0bcc3ac8bc5024e04dc277878d24a21d2c0418a891ade14c467b474b85e61d2c02190b692cb07f43094941845a1a541578b310ea223be00a86208b7319bc02142a7854e3c52204c22910ad0a9e20482a70f5242e434885df0b710d5e1ab8e78910b1cdc0e444098d2222121abce73084e39d20d7c357035e102245cc0d91389221611688b9110923b611688b9820a3e7a3f1c7e3087e10cc7e447e38fc63f4a442c229078e494c442910505e61d3c4af4885906a05ec8504835a1fa0c542ef872b0b721d9a350ce81084e3a0a252c6a109491ebe21f842d1ec9016602c805b063100f601e8efc8813102420187af00011fae7de8f808fd31cbc1f247d1966a114c5ac47758d0e2d9a38dc251145d1a8e9ce8ecf0da208b46f090b914e11a7e1288bd28c2712e495045f5899636ca2e8ccb70dfd16e63a482a307563c5480886f1097e05ec18a83190e621cbc17c92931005150e15a86f08a631dc41c1836e8a2f145c6ba8d6b0ae2361228bc51724f215cc6ea45179b723712289cbd5039637ca274c17b220d13862168f8c88db1334236447f87d61852236c3eb08021852194c2c9155103f63b686b50185014e8cd89a107e6174c3678fa724b6014c007939b0156034c07e846d21b502d62fb85c5065217c405a84bf08ce1dd4017819e86530ec4309431785f6116c41742db8e7a1cfc69d40c381861f5211ec73f0af21f5209fc4e1157d004609f801115cd06567f8819480230ca46b2823d00220b6c6b2801108fe08f216dc5910ea608242f985ab09d21fdc46693aa847b04fc11e85130652150c34f80630eba1b6c490857b14c108f66b2869f06520c5c008876d027e018c39a822d03963b3c18c831321720f9c6f090d3024e051439885d1106620d416d823d11761f544338d670a2e32e42bd8c9a85b70b6c05682d2865307cc008431780221db409f80630eba1cd42ca85cd03e617d46b280c50d0223bc4a0814914663e9c298846b11ce0c5c44988a906521f5436d857b12410ca639f8135234632ac36e89fa862f32346448a53170e321c5338c8e847b1ad451a41559342466c7468139028e055a008c011027e1d746b280c5198605540088d65039604fc18b8063047a144c1948ae28a271ae4550432983961db439a87d50e321c6c39e836f024e43f4550833b15ca012c36e83bf15b2095438f423d827e2b5a0aac0111aca0314351411f847a4cea008c13f0eba00446618329002204fc3b680630e6a047c51988bb0faa219c38c8155197a32bc2dc851282ab04fc00883290eda047c51981550b722b6a351c13f15b916e609f8add07d62b6208fc063027e0044194811f0eda08b4767831907ce049c3518cbd0b7232ba351cecf07ce1db409f81550d6e2b6a0aac13f00c60f7456e411f8eda1d740aa8bed248e1adc1ee83eb023d0ca609f8d65062f0c5c2a18e210ba10c5e57b8316802304fc031801106520524340802521e228cc3e8856f1e3a1fa452d8caf172633446408453030e094435147e98b0624823e8c13f00c600441948681146605243b687d50d3e163c77183f107f20c5448688308d3f1cfc3ae86da86531db43ae815517da1adc442873511ae231445987970eba25943e886dd02020ca2008c13f0eba17d40a18317002235ca2fac5430d0228ec5f4838d14a5174651889e88a8728ac4f6431781d61742062c9a102920312036c5030ea601b209fc34d027e2c4211ec22f001d04fe1a68543047a0c5c09f8d650732018c2fa802114d21db43a0875d0d362c34583884d021917d66b28543062e04fc11e83990eda1d04031875d11721a6c5868b07154a2134528454383e60c5c11e8d651d0a29a409f90ff07321db43a0806314e50c5e11e8d650397220411680c7028a04dc0e583ef1505031e11686d3062e031c397907c818f08b44408317018e1cbc937418f831e17d2272c5c909c90e662e983e086d3163c27d9114832b1d4c0ca423d869a0e6409f823d06d235940f988ed0b2217cc3fb84e98ea6159c0b281db04060bd45be4399827e08f42c884e883cb0e6406a81e487331d4c2f987e9040507963a986e10dba08242c887eb228625e41cc81e486d304fc11e836908ff08b418990b912f10da623f83690eda1d04031875d248e2fb408f8581167911fe6b2822d08fe1d7434d90b90d3d1466932856488ff07cc11e4369847a162c09f423d869a14643ae8f791386297c4e7813f0a3208f423f8a7717561db43ae87350ef20554413814921e2150c1b4447f94be15bc3b687350b060d2c4598853182205242a18ee307ce11fc537423d869a092451f823d0afe43c44e949cf869a146409f90f51bd5270e1a689c30a32)))) (q (q (ReplayFast.packedGroup 6 0x15442a6861b040d0c9618c822d052f07e47cf4275835e0a8401b862d04ea015c1888229045a0e5416f4275806e0c4c85c87b7028a09d420c930310623b3c00a4275806e1d5c1898731087906be3db82a109c60ef41838297063243f418a87310e561cbc17c82f708821a542ef822d0462200c96d8707061609c415782750ade0f4c21b826b090e20fc3a58063035d0c2e0068b19164e2c7c2bf832484eb08b434a90fd09c60c1c13888af094a15bc204864d0f7209ac41f81af102a0c2a0d7ceab04ea06bc5598aa908262ada220c037052e0c5439783190e5608c41168105106210641d1864b253a12fc0fc887a852f0a8414b869501b604141508297028a11041888137170200da220c695006e42e418985df0e621cac39788310ca60f4c21e4297806e04dc0a2829706221104466822d002911063fb8636852f051485c831305ee110441e808b010e0a5c00a444186261cc401b8757083210f60bd816d0ad10e8e20c81b685430a8416c80b9074510ce18c831505f2200a216c42d062a1cc4395918c885b05b40bd8564884f43f430d441585ba094a203c05904710e8e15082dd006e0b64082825285432cc40fc803705424e5c12942a1878e00dc46682a121fa42e409b817b02da0e8c20a8802874713142b242e38d721f52072c0e501a60b8a1abc7d116d50abe4578f2900d30abc034844d0882111c74a4351a49a3ef47ec87ea838b0d440e2842d087e407a1a8d01d1d1210cc80c4325964e2c8458b8b250e0e104a185c77516d90b7e463891700650b5672b8f27085a3caa167c43f0866400a166ce551cb50abe03482af088610ec75542af9d32112481842a5887e138213fc6950ca101de365877d091a01dc386427184e2132c2688b3284e32d7c2668b2c813f027c2754223896a4a82034c069044610f421f8eac84473aa422290448443364c6b184cf1b1100de0f88036838b3a2c2138e8e806f1edc01b418f864a030e6f387af01850416466801481d314a43bd865481873994730406b8ba6128201bc03700d607e40f58f4f01d101ae0618037240e00dc05580c300d503ce39b893481870abc061803701b608a40798661086e1b0c31780c9256e2412079c10525bd030e47683c7006e3d3c114822d0c82192483686b1097e198a055c6e50d2901a6819902f08963a5a01ec80520220f4c9944037837600dc034803d06261cbc154403d806e02ac18a872b0eca07ac0fe859b007902ae01b806900ae04dc0f581f903fa05b403880ab078e0b5416f83a3067a063c78d880901861b243fd8803152a3a9440385d908c2170a061c069067a3c6c1e382d50746063c01b870910ba202c26d82cd0bb23a942e140ab80d200dc03881f902f61dac0fe848502da04dc1de8307078a4334055911d0f1a4b3454a86c9240502ae1e286c926523d8c3fd848d240501c67c280f2806f06ec3418069044200dc1898319024e051411181fd078e12142cd81f9057211bc055827f15722ab41388aaa806f08840fe859b03d600dc01ed1070a6100de11183c7006e0abc30f403780d2088411181fd0b3612141e382cf045a192c866918302da0c440938683219e20fc383803716462a9c58c8b270d72030a01bc1f903d60f1c1de803710d2020a01bc6f3060e00dc9ad85b920b500de0e280371cce0c941a8403786160a94038803700790b3e105868f24a50a9e3998631080d088e382806884431a4c03441c5844239ea078c0f1064a0c847ac40f19e923f1a038c0f1059e46e403841798b621cca034c06902f2168403440ed8fc60d5a04cc1350fa901a60768099054e07f428b80690f520c4c18c812703f213a485c87a9002a0c4c39589c50d2901a6153806901da071459881eb0a620c4402b81370452259459188af044606cc6d284ba844722bc33c82228977145c25d93a300c636c46e78e1d1bdd071603482a701321a5411482310c8219243258b3103d607e4055853106220abc30987510efa00540e24531a602060204cc22d013113a6395876516d62cfc5738b4b00c61d049a0409986260bdc397872b21720262034c069116a3c5432588b51e2a22d4324917b09d205ec41a44bba0663ab4926843f208a138c1b5905a813300ec368877d25c6015424a8677273a026406884ba84433f3c2168fd4838b142c2ec8b79093506ee2d0817881db03b40bc85a101db06ec076831906260bdc85c87a90a62018c3ae8307077a07f40bd813102da12147ce8f6f1d5a3edc0e28535202e08848e68fff1f863f8a29ac3c5218e409c9e58fe2837706ec1e385310eba03b42018319028a0c4c39590b90f521a8c47741bb81da0c4c1e285310eba0c640fc872b0d2a22e420181bb14ca233a201c319028a0c4c17b90b90f5219ba1a8c3512332205c72e85351cd103b629880630eba0ef4183822d045208c448e894103f207f40558485166203b481384030db21e847f1881906420d42076cf0d077a0f1486690171ffe03b48dc840292cb138c8b08a94928307e44a083c70a621d7411686950dda233a4a0c5310eba250248ec5310eba22d60fe859a8f1b3dbc7f18325135914c60fe82a7090a144c29880db0eda1d2e5b68b43144e2c9c55c8b610e6e0e3c94d44039d5a100c786428b85162f42084c4b5021114c6298874b02f305e418c474b8b4214c615385310e960c4c17b872b0e62) (q (ReplayFast.packedGroup 6 0xe6008862f0d8600e4011c45f0046044434a92b4807304d412484e1089600e453187d50ee212bc675444b8db641541a68c4f15aa10de3b884748393112c55b86bf166501fe877807f02631b5c252407fa1de03cc18a8127028a04dc098807f0022144c0e4407f8d9e3d3c072807f100626f2098d0ef01e60c5409381310842072625a81c882630c5409b814521de00443178f4f0d8601fc4de86a7087903ce0018021062a03cc19685c50ff604c2196c011021103ce18a80f30dae04c2079c6d7062a11a410f8149065a07545a18b350d2e2ae40798a26865b0c5423482290c5e1b0c21e813710ae10dc3418f4f028a052403f873b024e13a45558aaf155a13cc19644e98e6a1a6c36d871f064e0d543bf8c4e88d31b5c2fd4109821211a2270c71f09bf1af435d89fe89771b5c008842f16d62c545b38b4f15d62ae45808b430c4e1d0c178914b0e6e4c5c70c446988d22ae225ac737168500260048b6c89671e0c55244a5802220fc5b58b1515721ae4219448d8ae2367a231cb5916c22d3c2ee846288d32d645b58a27169e2bac58088fb1669118e5ac8b43144e2bac2ac8b0088672dac5a18aeb1602094439b843280132dac5b38ab916021a5c00444618d8618bc21e8695086e2fd44eb8fa3056111362428be5152110862108bcd0d762f9a225c6bd0d762aa215dc2bb201911261da93c6888f3e3c1a34427884e29fc1c18cf288531af419842cf9d0e0b3c35041e78a064b62052c6c50bae1cc4395872f05f206bc3dc80a508be079a009c755002507260e48427085233ca0e4c1d511ae072445d4429885229fa11bc57d046d111620a86548393218c43f844503922a3c5498f91152d072622381c91ba63e446f244479b7a370c4b48dc8888b33fc6808f911a0d110e16192e488634c2c378432f9a5a354469b85371a3d04c62f885c5065e04c42de8729086111061338032887b1ac4375900c8877282448089a512aa276c76a89fc8867109c82e88d088131d4c2fc85030812080c3c3856d03ba0a821f1c5cb0a7e06641bc83e304ba142a218c6170ab510be3b8876d1a1510b61dd935c88571f9c10480e3228510a60e48d48884f0e241be8a6c83bf068c0ee81df0f0d108635f86bd1b65107e08780510215106e20389b2882b0f648d344138e621cac3dc83d50342119496980e304050c2e2f9859120dd099e284830a80ff01fc1338733006242b2133c07f0066272435886eb04cd10262fc875300da225c10143278ede1dc463f834d19d90a5e2e3849084eb17c42e282970cb909a613a82691765071e99780e1038d09a613a832681c3038413493c286630e1c198428581220a121f2c0a700b90d4e1f2835284e7041c139440787f229aa201c1ff2541069e96b84a0815f49840f380af019e069a1f2c381070e33ca1edc5050e990d4e5cf837d17650d166e7869f19fd046e39887e881cb18ec08d80e4864f0e2451c4325864e4cb41929031085e40b2193c79d085640bc218902a864b10ec2149038831f063c076430b88c60f9216ed39f0531044608885e8854315343b94221a092088214bc5c525d109d61c7838714fd08ee3978731137e03a2111c421201627ca0d7c2f51062046c0d74213805e171c23184b283ab1dbc3b88d04835f1cbc0728830820b277c4f38a050ae227d2072c45d0bd1036e2678f5e8173115c1f24003837607c400140778b0e22ba001c1fd000500de1288a6c800700dc880800280b31174064400380061ea411680588083021c444808d01960364020849a80b302e4001c05901b6000c072803704ea01dc0828f6904a6137c07c849a82131efc11d8a6c820b016406d800304ea01dc99440e5919a208c00a400381b609d402c82d9020a000c7b480e506320c548c984070212126a072c00301b60b6402c8275266a0394084c70b06d60a3a072cf690b0e126a001c0db05b2041416e8275006e106c40481d501ca0c640018427032d039606d82d9020a09d401b875700b24cd414b80370832106c16c81050d960c4c20386d5064e084a06dc27500b2039406d8109044606bc18a872f080e0d4a0d7c1af00ae3da406d82a107a608a441e42a1893608b48c141af8d2a036c189872f080e4e8a084c05901ca036c13a8037083206bc21940db8116021c466801526da036a072c27500b204249d980e506320c548c982f9080e126c1ed880281cb016413a8109276606bc7b482a12326126c1e9841f045a0392150c695054106be13a8059006e06bc1898407152109d601b8275078e1e142164275a76609d420a8036852f0c443fb8137054d09d69d982750d2a0164185829706290c2e9d982750d2a016409b8a9485430c4c14bc2f9152909d613a85ff006d09d601b8059080609d418a81af80ae08a40d7427580b2100c01b872f05f206dc0e5864b10064a7422b8663052e06da0d7c311023204dc31b40db919a0054369888880b32cc401b9101035e0a8401b827500b20c6487e83150bbe403c39782f901b63da411680c901ca150a06dd00f045a200c07280db081203242a140db81ca1a5421b929d0c9e11a43bd849080b306bc13a82a10f6e00dc02c831100ae04dc11683951701016634a84e321720c4c2ef872f01b6194c1858059047205ec4574275835e09d418c90fd062a447c19281b7056a130c209818100fa0d12209d0fd006e) (ReplayFast.packedGroup 6 0x8c052815b046208b403790cf033a055c39987bd018d01be01180cd0dae002405282310452008c46682750d860bd40ad862f0e664d5406387cd089201bc24290fd1de243742cd80f115d501be052822d001208c41148023119a09d436182f50c5e4d54059898d0f9a11240128ef105c2138c242859b102a1a54482904500de3f8c7868f6f20861c7c8ef84730651031e3c083728047008c0a0802480df166c34a90168047008c004822b00120bd40128b2f00de1b5c012800905ea03cc3a880e1018d03ce0118009004a23340d040dba2ba0c92011c00905ea008c3a880db004a0386368822d0c5a1a0408b844481b7008c063c009217200243a882f50c5a08a439986e5265e03843fa402380123884012800905ea2cbc011806f997e071a011c6d700120bd40128b2f0292093c011806e814b42e4004406f84d2108455c8b43144e2d6459a86970e6e1dbc142402385ea2cbc0a48127026a093c01190b9043e01bc46188150ec224842c08c4e80df0724400886100de0e1c4518667050d01be55689a91555009687e8008804728545858b09160a2c3c5838b13109a1dbc33d4009804600240f88195004607c457b806f018e004401280090046172c3fd80a504d6036c1708b6b090a2ae458086970211036e012806f0b35031e0118215001102be375831e814b0bdc53a405391520402004c003001100f63668b6e8013002401181410d9200f4789822d05ee1b5c95c88370e0a0a6201ec00900463a1436b86dd00221fec2ea8baf01e5009601280228013014c0118141007a031c00480250042175c98c835303aa2db45a18b6116b22ae434b8b270e6e1af426882591ebe1b6c8c2813b0d060e8a01ec02315ee014c01180090c5a07cc01281d502820d4c8c2903f05f208c401e8683259a06dc11c864f0ef602ba01ecb6d08422cd45a18b610d2e1cdc06d400980460294029832d0282175c98c903f007a087c00440a580460504052918500a60094397872b0e62108407986c30d4e1ee2052c6d11e2608b4397827e80a7008c0a0801100a60c540a085d726320be444a80a480a70044372806f0022008c09880530e3e0c9c40a81dd02ba07420eec735069a07241988aa083a32c3c5868b0715da2a9439e84a682bb137c54041318f621a04230406f83e6008a01ec05301ca04ea011c0230ea600f4098806f0bf21b5c3c3820303ba0572098d3970bfd01be098802300de0e640e584a480df00f401181e5026201bc2ec8f7f094901be01e802303ca11dc011858f02923b8c1f0806f0c8a106a0aec1e121261022098c6d7007903ee10c92b8807b000c01e40f3885e2d9c5758b0116d62d0c5ac835715721d14313873709e60a2206ec7530a0617e43c382c10de2130c25f9380807b00f407d8b6c807b03ec0ae842f01ba18b42138b6b0d6a03cc593803d02622d84116803b018e0d6c1f38127046e2d0a079c15d01f62dac35a893d085e0374316842700462cd4079813116c208b401d8b27083614dc5a140f381ba008c2c5839d01e5057637280dc81f70374372801081bb0cbc5b680dd065a0cbc58a832f084e03745b38aeb16022cd41c982f10d761b44116833b16d6189c0e8824f053a0a6407d815c8677014c06e432f81ba014c00840dd81ba00445b6802301ba10ac008813081bb03745b680dd007a04c61708ab915d62c0434b8b150d7a0e4c1f482011c51037606e871e8223114406440dd849200f425986bd06761dc439a88d7118a037408888150e820d346f587d482232b9466192ae81bb008c3178f4f08360dc201ec55d0047008c36e80dd0262000c20980dd022200f401186e516da1214217859b045a2dac35a832f08661a6a197cd37065e3504278844c88672d840e584e30442391c9e244138222008c01e90750dca0e769bd86d1045a3d9c4228de125720a7416e809b0ced04c6001842682231a0401ec0030079031639f891a807b031401e84a4821309447f340f380222f542178ab908662c52062c0230ea203140a48793136a18b42038966818b00f406e80c502110376079803d8dca008e0018023007a044409880dd0022109c5b58b6715d62c045a78b43162a0bc4278873708c6123c07786b7166903765428011007245c45a18737002210bc5b58b6715d62c045138b1516b2189c17881870e4a209c06e4131807a0444008842702610cb644080c7034304dc34a8a94826300e42178b6b16ce2bac5808b4f16862db431382f109e21cdc2d941118d02008a079c003002101fe2468daa80a708b42fd403d804608b423440398072333c3a18ce080731d143a38dda8047000c0118039007a087c188823100fe004402980090ff6172425d40539286014a03fcf4f035d00f636782f905ee1cbc39587310ca219541fb83ef106620c485b86950112035426e8511120d00e6011872b05f200e403f821f01e6004408887fb007a1764098816b073a2622098c3110b36266201ec6c905f24d5421d88d51006101c01e811a8223004400440f380461b5c39786c300fe0be417b843d10ae1fe203fc02308d21294398832d0b8e4b2420381490f2500e601181a1065a00e4011872f0dae1b0c21e8f8b0d4d00e6011803903420cb201cc72f0d86104c05d4023800643bc03f80f3062a04c401c84a50d9e18bc0114039824e00e421082490db6121458084371685))) (q (ReplayFast.packedGroup 6 0x21841a789e481f31cd418988bb10ce1f5439e8119069e082c5248c2f0b1203e208cc1191aa503762fc92e101b9079651f80b506160c4c16d81c703c90c9e2fc894e86171f9c2f984c306710bde155813d024228fc084875d06160c9c24282db05ee1f543b6832a864f02c43aa813d024204243ae816705ee390c62f832b05521db40a083e707b90c2e15580b1027a048408480b50dc20c2c17b81c705b60c4c51f87d485b71cfc39e894905b50c4e632834f1a8d0bde09e8121008726741a78042856b1d7483f415d8e4e1cbc19f82a902be0572155c75d08d10aa639682aa84eb189c38d424993a23c747b883d5097907b627d8e5308aa059c805899107e203a209ec0b104ea04f41d4875503da4ccc1e682a883db02c40f6827507521d5415a875d04921b4416c82d714f24d746f0830325c6021c4e24249816207b413a875507520924154c395054509265c488dd055105e61568a2c827b09d40f680b105ee18b418982d70076124c09e86d1053a022c316803b0eb249b41f882b325c6092410c413d86261b4417b862d007609d416b8493053a0b44058875903da3784869826d027a1df40bc85d8862709d417b80b117120c4a18fc1170d190c4e1ca83a085f318b422a84fb0b1e106407483f9108d0bde13a81ed016225347b082a903b2150c014880885530ea43aa82b526ba1c14894800b05510b2e6f083fb07ae4b7495c42b384ba258207bc0f70fde0e3432c42ad85fa0dea153c2df00661cc420c856c85131a5453c80552575013e0b3818126e2013c91c428793761942142c5f9129909d69d780b084d7059c2c8899084d30bec4a842498a3a1df20f6c0b11e9e0e820e7c6fb096d05e617d817924a104f63be925103da4dba058c1211aca07c4058410d8ede1dc463f40fda4da04f207ccc4b187a30b41f58c60816302c407c8add016203e40e7812102121d74086822b042e28445738abb071a04b407e81fd1985043607c81cf024204245c486d714222b9c56d8abb0f960e343b686b7021903e605881cf024204243a0834b158a09a4115821701f215fc12440f98ec207f407c4269816204841a58ac5141e2b0c0e786d704d20e0c1c78abd073e2a7a134c34b02422b3c35b876d0e820424086c10d049307f410a423f8bf22e3207cc8c90f2e230c07c8101158508ae90381858eba02aa07ccacb14422cb44878b5c8163073c058818508723e1492180f903ae1ff20c2c22b0162048411c8215030a1d743688a7909c62ba455d8adb099e1df429085271f6a0c3479941858eba1b4453c83e7024204243a0834b0ec22b045618ad104e2230c46486bb109e1e5c24084430dfd02c611580b1030908568bf8aca81630b0c058821517120484084823901621cd43e587611186232c448823f06962b8c56d8a1115422b6426580910596380c3858e06847f2b2c56090e51585085609084e302121cd40e48217042a0d2c3dd8ae315b6284455084cf0122380c7af42159586085411f8930830b08ac090818504734a2c1a58238830b08ac0e781090e6a06141a587bb15c62b6c5088aa115b2132c35f937f15aa1dc411e88ff0faa2b7c1f387cb09f6163c31680e8830b048454f81cf024204240c28a0f15760e3c3a087d50ee24dfc55e423f899a4974616423995c6160c56c4215909e08542c28557153e283c1658ac2845707f40e7421795d20d2c568421595862a7c5608a5d141d082e5678c51188631b44a58c3283f704b407e405f80be30ac5f78c2e80bf15ec266805f18b1079624387d483c34b3c56741dd98d6160c67241d183d607e406341cf824235920e3cdb5069e15d20e0c25f01921b9c23241b78a0e06da085c10f00aa042a0dbc7531cb24b620c2cac30d7e2a7a07fc0ff030906d63618f8a83431c74449419da2a208fc443419985ba06d4068826c832b242c1ba416d85660b9a0a0c6530caa1b2434a4131951a2e5435e8ce282431d7400441098d06481c03140238d9e1112004c0092216008a078c25f0241008e0048755004623341d8847d217243f41af821b241e0674105814503324542021caa50d722c42011c0430dba010c084802300120bcc3aa86e3218205b41a140bf8e7e0d8a021c00905e6065402180bf1662059c0788bc50f5211dc21240f18be6164433e40438012065408480431662111c1798bc508ee056a021c109045a002417980130212065459887550282090c2d081c70046049c0a48137036e1b940d0813109de42b407886cf00861bb407381fb0381071e0a0866d032907062cd84851a06092424384e306de020c58c41b785e62f120d0c62d0262193a0ccc509039d06560a086f70211057610b815701ae091a0a0c0090eaa0bcc1a1816d004504ee0ab850a8263191420a41199a4e34cc68c8d451916352a08ac08b010e032c06b88a682131ea400440f381421ff2078c02700561432063cf4f015d01be012860501b21ff2012c0cf1bb9008e883800980120bd48c280091c42008c3a9800905ea2334063837900de140c0ce8025054e42e2037c00905ea031c03740e18b1e3b8a063c0230ea6002417a88cd217243f402b820d02321ccc153862f022902ce3fa81db0acd029628c856280df2cbc87e40238006002417a88cd004601bc18981990b9614fc1bc90d10382142c2848d8d1b7e1abc1e483e3055901be00482f5119a) (q (ReplayFast.packedGroup 6 0xd6c123435d89b630ea1adc37702e50d5e51b86bd0d6a2ad21a9c3ef07ee20ba1a6c3f90a360fc4492433b84a21dc483b83bf00950cde36e819486632a6c0968dce865f372c0968a98865b060c3604327a3da4cf2189c12d16850bce5e9812d147109263b3817105e60924354413f827e0df41c28abc831b13ec0c685b4834f069c271430b8e9e25f419e430986fa0dfc61142d5830e258a166c2d505990be67b0860512990bde3348c0f071a29b216ec2dd17060e0460742dd87160dfc5cf41b989e226120a5c14b12fd027e49381b9013e436216dc4f1061211d2169c63b0a81052e43a814a859731bc9158c52856b28fc455847a84171d541054221844237c42fa8d928433086416e42b38b1e0252156c9f111bd02560b383a9222e417c04a92a326e10aae1208c40851b0d3c5689307153d021e04580870535040e8f191590206128a0c0c0ff03010a26587834f1599004e01987f300250996497803284b71b1c022401385fe057c09c80130d55092688e83428437174c02c83ed08ba0a342504213877213fa105c3b1241d071e22e80328383084401941bf8ea61ba443d41b98d8a116425c8478836b1dc41bf8892834313cc08440bf88be02fc132405180a229c20cec29f03fe17b20ccc23d21f5064e561834b15b506461a5885a82f30d2c829413d89fa084a091c02f13b9048631c82ac8233256c004411591fa0022087c6bb127d042e31689ba82130e0c1ae40df8c5a1f3a05fc78501bd02c62768b34814709848029216813b0e341bf8a1281030bb41778ad4807f0984087810b083e006c00f8793007e1cbc5018e76807f00d433a846480774e944e440258eba042409080b1027a00943168b890eb2010c01d9379022a0f9c91f84ed013a143c93683f101460464516882f108e0cac19782410246004c28f84ef0a3a146c97b90fb0cb6054c39f857b017e1d842ed88c30c46213c2718e43099602042f284811f3200fc799409d824204f401280430da248fc316803b07ce4de4058810918be04ec87d8167013a050617d91d7178904ee2c08798813b1b9404e412388aa19c462041198c5a00ec1f8926d056605e2051c62d24da0fc405181c1145902766f08a7100aa0b2c16e8299013a0642021c0b1004a2e2409e812102121d74021923f039209fc372832b0eda497c23d82f921f61cfc19b40dd936a13f47b8818d1459028e4da84fd108d010e0128b89027a02c409081090392317c276804324be11ec91f805f8b020fac0d040438dca009602f8025079a010c012805f21ea04f409081090eba1a54903832b0eda07cc4cd80dc80870094999805e804b0094051813d016204843ae81c7056a09ac0a04025814602ec02f80b10eba010c368803b0e5a1cbc319863114f249dc3fd85cb0049010e05180bb00be04f405881210212010c091899b01d607943ea87190e7a0b6c0998119069e30bc61f8bf1189904ce2e583268247048c090813d014602ec0588109041604ea091c0a30176017c09e80b1024204243648dbb11ba195437182470e5e31040f981928147378402f819901621d74155819d0246028c099419d80be3e540ccc121027a0aac02183e700be04240f9899b01d60ad40f287d50e7a06849548c4c82770c2c09d4193856a04ee23d81e500860b6c3ea41338da21a54144868b258e0a72051c7550762086c4b9935c804b3efc01282d3014606e40df91d90065048e1e588dd07a2009424b82d2804b0bec1d8821b25c2064c09980250cc901860ce812280bf018409e80b1024204240cc805f036a0cbc07c82db027621440f281dd0fa90796605834f090504ee3aa82fb07624ea41a0813b06c106d63ae81990bf5017e0cc8061027a02c4090810900f616540da825b0492238c428832f05b61cd40f288b311361e5c17b834f159e317402f8a8685ef0bdc2bd8d1d1a36343c68c8bef1a290bde69f8d230f5a344a0f2c8e303c9096e0da8199041602c20dac1b500c10666030813d0162048408480f904b6066442886d726460c4c06ec75d065643ec72180dd0479066603080b101f2096c0cc41dda0a20d3c0ee427fa772245212dc7ff00c104ee17d813a84171d5417d83b125e24d720f6c92b13b106663aa82fb27524b841d784c50c0a04ee27e92cb12ce373409d863107f207b2028c051033107b6254879281f3163c0f640b589f6163c356407b8b9a3e4a030c13d0162048408482ab00f603e40e3832f05b6018442887d5041602d41894061865e0b6c10d835f049e02d41058a4b113e018417b41e590a21f520cac75507621ed410d40f9824204f403d82db0556079405881090eba237419581c70eda1b8c123819510a21f5406ec6b709d901ee03d8121016204f40f282ab04b609fc15a407b824204f415580b103ca096c197807b10a2042418580dd01f1096e03d88dd0dc61e9437085ed05a501ee17d821b06be0cb412d85f90a0601ec77f427f83ca02c43ae827e865f10441a7832f149a3552197c6bb0d6a34a20d0c7350342230c3b0871517b90cb646e8ef6834321840d043298ee21db467e41958eaa0bec1d8847d25c23dfc2d6819484ff1b44135827e85ef29f4938420b8faa1d843b688c3159e21841a78a7b232a27920f2c2ab027a048451f80b102121d7417b848703ca0ad407c80dd0b360b6c3ea87610eda387c4618acf061a) (ReplayFast.packedGroup 6 0x428219dc4f51426285c50c8a2514421dc419cc6bb1301067645f819c866b266432a43098da202ec53840518da21a348f7862f00a10b8e26a8ac082ef1d3c00383a105b6441476c817724de09d40ba82e28207478c8ac90970206457424d936d08ba4aca171c74f0fe207fc123834305c61bc2181cb1b0bba2c72171d01108ba046a13ac82f04e905de16d8631055219040af817702e20f9401942db87de0d4c1fb8274858f1b4433f869504d22fd401984a902be042c13b89c70c9d029e368862f02ae19040538a70858b18b4937882f05bd0ad63ac83d303020a543258e6f066a0f6214ac4e305290a3600386d1063e138c00386d1051a08bc14ac02504423ccc7da830d15a50a3601983fb02be266453c42658da2193c32b8727045e0992140d14f006608bc414427793320a1a13ac03302be24bc929834082d31d6c4178169006509a6368822f07f229e205cc4170171098e3688633044e195210cc72d24da1fca0fbc1f70ebd08261088218825f1dc4097853d1c15075692b8fe481830c249628c0e80f31d5431f834c80df1dbc45240438bba21f2003c06f000e010c2c880c1004a173c49d404380de127c00383a1245a095435e90fb0e7e00143ae806f0f2215ec95688c3119221843cb807909da010c2668ca320c2317c0f9859513564b6c50a80911c0a1f520a0cb0b069e2b22003c06f03e6001a03cc02100dd001e03780790be6082419c84c3000d01e603785f702821b8c03c418d8fa20caa0a0c06f074228fc170881b1572289c34b8b6d04c6111c0a0802101621e440ea818c82830bec1d883610281098e1d0806f103600845138ab9016202445b68697169e0b843c88695099a098c8fc935b1dde10045b342639de64054473937d25b631c42978687065e3c7a12ccb8902ce1b3c5488f7307ee0d4c62082410ce21c820c6c0910d7a18b4266818d23f237ec49a938311fe087c3418944831b3bcc0c688e725b63e5a0e4c4cd0c29043e435854881571dbc2ee810e813f2db435e8ab880df027c03783a10f2101be04f81c900de02ac04f83a104aa1b741448583000a1cf491686d70656266c3b682e284ab2c4c1a78ad0801f17540074225844a18cc5b9406f80de027c0e440f58b8e03d207cc5770bba13dc884886f111a1832037c09f15a601bc055809f0e722db455c838b0dba2d9c07c85f90dae4b845b58255160103e6037809f01f22d0c2be80ab16da1b745b386e115722d3c2cd8423080213c472083a1162a0964496826284b315f451389850d7209a207cc0ab013e4c8c5b6406f813e2b4c055809f16da1b74037856f0afa15dc5a180f9169d01be04f80ab16da2ae45ac86dd07422c543b7838b0e7209645a184f300de1f24131cb0104c609a636b832a84c70bbc1c587390d720dbc186833a80df2d9c3718b590eaa2d3c2cd835b0bba1004109806f0dc2108c81d425996ce2ae412c8b4f0b1e03e606080f884b31dbc2ee84f7221221b443788791126223499286bf0c16114459a84c721b5095635c8274844b0dac25487b282ab055401241c98742390a0c6ce311c5d03d60c68f92815702ac04f8e4316c22b2c5588735000a1af41c581c9168e0a5457c8771129a0a140f880950bb62d4407a8a208393001439f857b0faa1dc41818af881eb15bc2f340ab874226ac05580f521f648b43e481c90ee2432457641c98d7a001439a898081eb160c00284d10de61cfc3b088c90f2e0a344ba8aa481570e844d586f305c2027c2688ad315722c5434b87390d7a02ac3e48b010ee21032055cad30e722c5426886f3169e15dc12c8b59015602c42718e31202616242cd8a2709fa03d41f392fe81572b4c39c8b4f0aee02ac341868713262d9c5a1859b0c5a13c47198be5274502ae379929b04aa38d4055832a801f050c3f98fa7001e14ac41787a682971a1c0a5412f8ede1dc42ab8c69181e18bc134412983aa4a6a07ad04d044a1eaa04fc3a112b6027c7c38b251e2a00341318683154e10a4581409f86c60dc41b1809f1f0e2b4204fc3a106c60dd44ad84f522020ad478a874f1f0e1a441708b41169a40445b2840105b6027c0e4835702520ec407a80cd17f104a67c38357039244048508f150d2240445a68b6508020b6c55b89371266256c5a0856f15fe04a409785dd019a2d5a097c4010e8615bc50090e7087e0f9c74185a1017504a6177874309e20a0416282c7077e09dc1b28821101e21bc44e82b71e2e18a43158129025e17942f1913885b71dc47158aff077e0ec471b409f969a1d0c27890a10ade261445d82db22b62fc451288710c4e0f9c5998f1716d2177404f8b5686eb3e1c58943638742440478a895b06ea1a448088b3b0e6e3c5434886f305c22ac45868b5b168e236c2008e2b06c50dd627a8f150d22404437982e1056a1a0c850856f06ea0de454f8ac7159a1af416484011c5626021bcd01109a21bcc78a8683214215bc1bc86bd03920d5c5568aab15664a042008a01141a18542ee83e7013e2aba1bcc4f509a226043b883790592174471585db25c22bec2008af486f31dc43b78aad155e2aac5519281125a28321bac4d1160e2a945878b090d7a28044c085db0ee24b8457643719f0e2d7a1b1cf150d0610a2131c7370e72309a0d9c1b31b4a193a09ec4fd0b8e1b0c3178967027a098c417435f8c9e194402d870086b7))))) (q (q (q (ReplayFast.packedGroup 6 0x1d64007859a80bf08942cd815e80a30e8400b8e4300160014003868f0f22014402f80b109c601840a0859b1c39018613185d50286047a02fc00700161b443478051000a02a42eb8f3d03de069a028c3a1002e390c00587910d1e0174268813d000e1b4400281a904de0f9c325850100a202c427186bb00be391c14a8e491d52050c981809307ae4b7409f88f480bf0f342cd40518c961a3c05e40178666002e1d08007000a002c01183e7002e420c721804f00261d0c36881b30f2204f420080510ff60f2c2e581410206177487340519c861e4405884cb00ba138c34390388047453c36880db0cae193c929822f02b9005e76c800b8d060e8400380050016390c009804f0f221a542008e8501620f2c265847f0281002e3a7876700160e840038005002e098c9298f870e9e1b440f7895f07fe008c0b6829a804720e437482b8802f001c0028f870742192c3688497053a005c14f400b87420014003800b1c86004c0278791027a1a542008e8501620f2c26587032022166c81b400b800e001400583d100460cf40b18bf88047098c894400b8742001c002864b1f0e1b44030833d02c60f445fc4005800a1b74002800b02ce1d6c15480070da21e9437187c90dc21fec845819f101a039c011868d00a2098c32a8ef7045e2664398805f0bb217e436b82a11dfd017e37180f3062e136c36b936d2566126a028c6d10b0e014411393911bc101463ad8ef705b61cc42ec85f91dfd008e3ad84fb1ca605cc3c2905e8017001436e80050016001c3aa8051005a18cc11382fd04c63784489802280a300141d08f8700261e4409e800b009e1b8c3aa8743080205042cd8e43000e091c02880db0d06017c05884cb08fd017e371824701b6084c3aa892f066e136c053926f0dae09d407992b906ba126c9b684571019014627883e705b63c3c02f885f02a6043a005c005000e002c5c493290c5a089c117816880170e840028f870f22004c721804f0eaa002c31982fd12ce03e4081400b87420014003833710a21b8c3aa8f87009e04f43c880131c86091c4978213033e002c05884cb00a2036c34186d706561db435b823d00d625bc2ed8f37209a2234389934280d7040c0c68bca80a30fc41fc827480170fcc0054013a1f62d3a005c5d301e60d72002c00505fa001c8a783a10016004c155869480271d6c17e914f044e18cc368869100c20d0c2a590a08017001c00282fd044e00b41d086d100161d6412081211fae087419f825d20ae390c3c8805d027a0cac42884d10eda1ad40ea8851027a1e4472182272736009405c400b800a001c8a786950e9e1d9c0038005229e098c00580791bc1002e0038005229e1a543a7826305fa18cc01686d1273643b420a4005801618b43ac83a1000e01ac0b380050ed2390c02884e3012e03d422a926d12a61064009409781621e440b8805f8a760602028c7590ed2059c12c83f51332153c1624005800e01ac005862d0742164c2c78e430f22017426880970162138c35d87c9211621440288005168604bc29b4005800a017c62f4097874201ac2c98e4300ba1e44268858f0ade059c005862d0eb2001c937908b054e0b7c01985db0a9a17e41a9811b06d6040c2288683012e2f242798b4280d7002c31687590742001c03580dd0ed2390c3c8813d01fe02c4271828d025205c670e814198be2d0a094c54f0eb21da415a410382822d6207fc7590ed218b4368926f02be29e4327875901fe084c497820b0066116c08187f103fe17b4950849b0fda020a07fc759048619c42d080830252054407f899882bf0fbc019815f022e0602094c15f13c10376035800b0666166a035c00b0c5a1d641d080070da20864936867f1c861e4402e84d100d603744fc80b109c61aec09e8e491c8e078c4b092dd10a20664094413d8f22390c0ee8577169d01ae1d08007043219fc02e87911c86002c316926d0eb21b442b781770c9e1a0c4b08bc525ba214403580b10d7619b410993bf01721cd487d80ab047a050409e81e481732d3c05c85db0bba25bc5ac40b980ba06543b88b0080d70e840038219001618b4936867f0f22258496e88510da205dc327868314f2390c02e84d1238a086c05c845b02e20cac68186b50cda084c19e83b701ce02840358451115a1c4434e419589a2413439a873915a505de316816987e2258207fc1ff04e5036e368864f0c620992027c28916cd002e1d080070da20b1c005875b02ce3bdc154873105fe0bec3468851009e390c3c8869524ae0174143864f04ee134411782db0ade05a405884e307a61aec77f85db209a1c547258e0b21ae1a1c1978c70809f3bdc17d82ff0e62059c24e859323c6013c4cc83088017001c1d082c70da2002c3c886950b3606cc3aa817701fe036a0bbc8af06a20b6c27140db81b629e202ec25516d9002e850817f000e0e841638177033a44a40ca901100163c543208007045e1d3c4978213033e1a0c850856f07422144368831b0fe207fc0ba895f0bda0bac8f7821f09c60cec02e8b1b05c62c6202ec0c301da09c415287d908824ae473f8e2300b90a967938efb03563e2202ec2a51cd9002e00383a102ee06743a79129125e065485086d10caa02ec154815700164ae40b8805d076e026c173875e833b44a478a86d10c9606721a0c4d1140106761098341067a0edc0ce434182ea) (ReplayFast.packedGroup 6 0x5dc5b6811916be000c589814d144a0e245928319062a1cac42c8b410e6e15f40d9800515d20bc40018b1307260c1c49c906304622adc0d781b580962da20a6c17716da06d40a683150e622dfa0dacb2502322d7c0018b1316821cdc2be90ff207e2bfc3b8837d0f1206ce592811916662d7c776822d156d06267358b5682ef06240018b12823305dc0028115023106a600284b0834f001482a410f8012043a0d1c63505a5041e0029294820b041c0824039826a00e20cfc11f18ed03c636380f0833b00c413341998d7617820cac6b711790636188823a83130014827417791fa000c0b9c11f16d905c6002921482db04f400640b981261f9400640938172000c0498ac0814f029c006834b0fca2c9a038c21500e21a4c5b041698d2601c2027d083009d059e3b7835482c7001410a415f800a2b8c1728aca82bb1ce41c586bd1175056e3a98bfd02b34e943f0412586d60a02071c5c721ea13ec01780df02720584071872b044626da071c02f024a1ccc9e081a30aca038c85f4153860a0524203852c80b30164088c009027d0166906800503fa17c42e2811100b2166408a8d72822304f42e284bf0d4a12fc08887291da617c437582c1027a1e2c0108467005e485c0f98970828717f425f81c28283001452b413f83fa01ea099c13322360a3a09ec1fd0279016e002805a827b017434985991ef504ce147909107be1952097c6310ca902e605c8b26825300148ef412396ce2d3c2008b268243087c26a40eb8d9e420c89580ea823f001410b411b857e0cf207ed26901f9046694a8ad080b7428402d41118be20b043c3410f852201ea085cc7706fe3432082c619233903fe401815081fb15ac2b140f983120b2a07ac4c501cd03ae7a180ea81e70d2456240ef8b022c6a06ed26718ed036e2eb8f7e817f093c08885a8817b1ce40da407780ee01a205cc005124102de5a7834b158d02c6396872f0249010e27b804281530bcc5c14097864e47b4527400d801a024c04b80031581003604b8003158200348808b1a801b483459280971e2a42840068599163d00360538b210ec615bc2998919015221cc2788aef06fe003435e86bb154e2c5c247908305462c741818a1707220d9a006c2ed0e721a0c0068985112603bc50b805316463d0c58b40a98b2e2c62053c00515b1025e04b8ac1160600141a48ad8812f00144908b27012e23f458f4097800a24845818b27164a003408c8f1516321a0c39b809708522a9a04bcb190e6e00340e5822d162e42e481f86bb099e1304456409593aa0092049cb27000a267a03fc0051ac901ee0028d7280f301fc6cd406b82b60562030c20f05d1017e563834915bd0176002805b801235ca02ac05b00aa29c2008c005002100d673b872f0069016646c85aa80a31fb49ad8da50931013e05f862f04c249bc02c85af105a39dc9e187f51bd9010606880cf0775008e3359010802f43d47a68492801f075c0ec923c800b003c08a8017001e442c23b8004802f000c007c00f000a005c7c38022807b1ce49184017801e0014011920d002d008e13f893c801f00140158019005202249288f4f134600f43168333009e008c05b82b324ae0ea44a681f1012a39f482f85db0ade0bac3368051123e003c1fd90b50049003e96686cf008219441f3821f001e4954306871912f5014617b8a0b140a004c94d89cc8047001401e804f03fa008a027c01900523e144d84023807a0ccc002808924a23d3c4d192cd01aa02340118105075225340f882f90bb6013c491873f0ec22324460879710d60e6c2888007078e1f5416181ce809f04144bb89f51202004c0dc89e6807b001406c80d701aa032c4c593b5000a006401480171f0a3e1c119803d09ba009449e403d800a00640148f850466036406a80cb01ae262c046802b0112008c1d482f902ba3ebc288840a8047001406a89b505f1005e0028f4f01b2035c3784013a762282a007c96d13c61e6c47c400b800a036406b8f4f1f0e1bc2003c92b03da1adc5034005800e00149068008800f00140048005000e1d3c12487a8800f441c002c005000e3e540028347000e0014368800b0b22059c135807b02461a340c083348017002c24f800480170e84002881b00160504027879100261004003805d0d2a1a1c011914f07ce1d5416d81c90161002e002881b000e127c368869504d2453c4794005807a002c00380170da2059c0859379045e193c8a7800521ea003c3ad83a11c8605043c8908b06be0a9c1a985db0bf202c44588102807b001c00b86d10016059c0859379045e193c8a78005001e1d6c77b82db04ea1cc41e98eff0bb60e843c880b121ea050472188b10266040a00bc00b02ce001487a800f0eb6001c36880170c5a1a3c01e82631eaa08bc1d08e4302821e4402e857d09a2422c15380330bb617e420c8103253a13cc304403d802e1a3c005800521ea003c00383e70c960e8472181410f2201742be80bd004a02c435d87c901821e542078a3d0205005e341800b02ce001487a800f0eb6001c34a82a91d0a0e843d286e102661b8c8458e4302821e44058803d020643042be84cb07d6089c117864b09e6470c89784050066217c1fe8eff10ee312494e400fa202002e005862d000e1b44028864f1ee608bc8a783a1002e1d6400287910b42017c00780fd055e1b74271400f9ee6)) (q (ReplayFast.packedGroup 6 0x1ec0f88019000a058c021805b004e03142bc80690ec2231403b834b1592283c0b38a9e80ef2b845508167142101ae00289ae80d3008c035405b8086008c014807b03e20064015811f0ea6043c3c385db00d2016c035c0630d0a1b943eb4069800a08e202dc6890e6a0014034834b1592283c55e85eb00b62a7a034c73515c22a845088ad5021a016e35e85e68087008c0b1802b023e00a403d81f100861d4c00b80fb05464b34488891f22de2424472837f0afe07ea021c023005201ec1e382d1003200ac002895d040e1a54021402b804600a403d80051e361b840cb4029a14248f42c988fd00322dec8534027816e001456f4019804e07ac47b801903f2028c03480290d2a1d241514029804e07ac47b801903f21ff2013c8f70136008c035807a8033016400280270056035406c816b083a006402d847702f627aa00cc0cb0032425406b80050052091464a80d90056009c04d802303e2005478d8151040a003477483fb031e0b344758959025a261a034c09b00b23c5447b859b090a01a4044808b259a3254888891080d33c5404d8059004601ec47b859b03d607e4051809500d212e426187fd001a02bc03b406988462024950800d00d202be0c5832481471bbc37680e6812b008c78a80948137008c4ad89b500f60a8c4ad802300f607ac0fc89b50ea2050c05787fd17c502561e3807a80d748f42ed87e500b615bc011807b1e2a01640af8005001a01ac07f84d10d220462035c02300f63c54341805b0ade01640af80ff09a2182c447879702021be435a806b06922c140668b1080d7008c56180cd159d013664a85de8087008c78a807b03f2010c3a9810f0f0e177c077404380463c5403d81eb03f207c40b187cb12ba1e1c39381d1012a01ac031804d0ec2177c46587fd1122041c0688610807f00ec2334035899e1aec9038683115900c66228a4f01222e0a00dcd631b0636440218d88802f006c12d8016803713ec3a98017006200d401f829701c6006c00280a30b1e026c07680b281c7084431e80f08167028c0118305026e068c96c409b8b1e006c0028017006a1b1c3a984fb00ea455c1048f4f01c500fe37280168063005c3728005002e00d405180311366006c3638753004613ec2c7836901c208240768304806318d431e858f016a01f42a0401b802e001401a8023003a006c18284fb0c5e4b6200fc0170d8e45f49aa80311e9e06fc16b803f0136007a01fc005002e00d405186c726aa45f401f82b08147008c0ac403f807e005c3638f4f22fa4d540188035000a00cc372802309f61e1486e811d02b500fe00b8f4f0fbd00d600b917d21ea163c3a984fb002e00fc10880350b8e3a6c0a78292806b005c3a986e901460ed43c280b301fa00d2071c0e30299005e2c683cd002e03ec02e401f8b1e13ec00f8947016a1dec93140fb971a0e9c2fc8c95076607e4470401780ba1d4c011800509f603ec368877d002e0a749b6821102a6051c09c8305029a0af42ef41538ea613ec108802301c219144d98305004e188200bc58f0f8e1b440a982d7072e005c07041538f8e07da0a6c58f09f600cc0a98b76828b1b3416c81f6825346bc14f4031806204a209bc16103b600cc419803500f904a6363863d04be04a2046c08d038d04a62af86b0822b15540cf40f98bf2095c9a440f58c624a72077c1d901e901a64578da500d103b60898541022d034626880b8802301ac0fe8010819f034407780d10eba033c0048c4681a315ec0b6806a819f0d2c0028cb881871d7407c8005032101ae0358005019e15e406140cf800a01ac25685831635030e0bc8aca80d71a643db81a6809b0f1c14592fb06e5008e08a804d0012008c8508003221605340dd903f0b263c5409b920d0f12192c116901109c605d40b9404d826e0032011c137001a0024850817b001242842c9920d2022008c0bb8003000a053409b90fd040205d445f840301860b3c07681c5077e04a2011c1770012428400180050b2605f487e831922b2013406580d1019e034c0a280092142164c78a8003004604dc3a4920d0c8201ac0ce842c82ef0024850817b00123c543258318829b0534004417385c20b3c061818f01da03fc09482c9154105361268f14828b1d2448341378fca002208ccadd15c62b7c5008ae4820f041c5b64085820e2db44ad80e5010a05ca083c0e5023d03fe072810715a102165a080e515a204645af8b2522022d3407f8b13028a28940968f9110ca212c78a80850d062ccc1f59047026d02160728ad1144a2d040968b4d02322d7c7c8818915fe217c43b817716ae2c942478ab7010a05345b44189927221ca042c11916be0394568812d1f22217c40e8865113209448b180051e2a4834574868316ca1d1c190808482ef04645af893912d221cc57f414d969a2d0408c8b5f01ca2b44512812d1f22217c43584f1164a15f43728b652212176c2ee862f247a197c5ab414581fe07c45894137a41a2d9207fc0e515a20ef408340e5964a04645af817716da039457f90f1168215f487e8137028a049c85c82f5029a24e40ab80ff04520f6c5a68f9110c21d24445850b0311039608c8b5f029a2c940018b13000a2ba449c835907260bc40d78127028a04dc0a48b410e6e03fc0d98b33039603940da8ab6836715f487283eb1e7103960e580e481ff03fc54141af8ee2) (q (ReplayFast.packedGroup 6 0x10e19185468053010c0118ac5005202e40238f150d062cec01184f5158a286c1bf878906722ca2023c74905222bca021c74905221dc45794029814e1d248808f150d060a4459d838d0e7213444c18339214215bc59b8af315562ca424787c116710096003802300fd007e0968cca801b1bcc2ee834100190076011806900f500461568078801f1d2414890a102fe48348508175001e0ea408d830a801f003c1d58018801f48342ef8c132142004430b895b02ea07e40f88f15020a3e943f2856f001e074401180e70bfa17647b3877d090e03dc323801e802342842cb920d03a21f9421884c301a648f40088f15214205fc985894d049601cc804856f004600743be8f670d6625ac0fe8175003d00762b7877b0c3a07c40ba801d090e25ac00fc83f010a02e427a929b031e2b8a008cf15214248344a686830ade1d240e880230fca191c3be861d0a42004441f8085017213d46f08055114244044b5929b165a2d1c5ad846d1675004629080230e45001e0fe800700d200a400d86d10eba478c008801f0d2a453c06c878e803f0044014800723c601a436886ef0c5a033484a82d71381004600385a10052006c115400780320094014801b009a018c16180050046058c08f80070992007c0c98011018a135c0cc400780460014014801b023e001c0348019004a01346818063075a1d740218acf022a24242d28ac9158a2aec55e884309e61d0417887d50a721bb452a40438052006c011811f003200940268005075a01a4003875d0696022c0b88081121a330c57384f3108614e4376806a804b006403480291ece1b44021802510560a7c24a80b6808700a41138019075a01a47b38043037a07d49b680c72571010e021800700d2077c00c8029045e089c3688005010e0eb41d58f6700361d740e8926b053607dc24a85ed008e122c26484c30092166c0418092809308bc11386010dda03d405290b70d2a05d40bd80b12149010e02183c50031010e3c083c680771a540924029800a008c01d80210472008c01d802900420744031878901ee001c681875d0e6a058c04980651306041c36e87cb0faa1ae40f0403b83fa001c01480250576008c88d82b11a06018c0f880f70e6a035c243800502c6064c08f889300a500a614887810085001e03880590eba001c2cd8285047e23dc1d6803b005217243c484910c5a134a014c029004900ee3a989a70dea03e49df867303cd00a63a98023007612fc23389970dca079c44180612691001e0118007050a08fc03685f904ae00a4012899700c2079a014c7890195001e0678049015a3b5c03480110d0601c401180db000e006c36e800501ee04d404c876111862184014875d004e028c56786b9153d028e481817080534b4456786b91451001e01180710d06004406d80590eba1a540028029091e02bc0618383000e03143ea4007891e001c05140298046004401480db8ee21db419484e7095d033e36b81850091030e0118af90186300c6028bff019e3002061c34b0186001463e40c38e7e1d8446188cb10c222444818cf519f231ec91d8f36815f1a0c05780c31482291452380cf87d604ea061c00525a102be521834b0281012602c80710046030c02480630dae1b9440a404983a202bc8a7848f004a033c11780ad1dae01c402183c505360e9402482af0171033e03492b8815f02b405783a70efa2f6c2d69217256a0f0a057c0ad1dae01c401180051c9e038c014c0290eba04541a58130815b1b0c03180110d9e009432480051c9e1b4435980ac8053008c07b80290e6a008c38b873f0e8206a463e809b171d02b6008802300d225ac062847080e305542e3877d0c9a1e4c0bd8f70808b1a4c01cc01b00b900763af92b9003a02b4094401ba486006c1d380f080373e1400d825303ea3e1400d8253002e04f47bf82d90da217647d680a10252438200dd243074e006c36880af008a132437180ed0dae44fc0a2401b815e1b7409e8169000a00e4264802300e22d9c36b801b169e15dc06740af81b604f47bf85d90dae1b8c7c286e1248621041d38781015d036e3718f8505b21b4406d81e90dae1b841e3884101de385a078c48f07a207341d586d7028a03be935913f11b902be0578fac81db1b44237802508721df424a826301764ae206cd09701b1019655080651571038e3f280d700b903660c5865680372c6c6c886270035035e370801903f2233a06ac7810031033e5ac8b6b169e2cd409184ab16c10336117926f0049032e11f84e4817f207443b8187017e1f0a05bc263017649aa051c019075a07e405140b3800a483466990a10ade335c4c791010b2e16646628cbb001a000c668814b08022fcc2688cd508fe1854361862f10e632b41f38c7f0f121954177812114b102be469837704d9026e35c871a812b008c081408b800a0d2c5704069874e006202dc121017501361d682d7018d00ae1898ad28053018c06787d48033008c014807b00d207ac1e380050032016c04588b70ea20134421804316ce009c015810716c21ba45b5814b0019022e011802900f601a403b801900862d6401581f10ea6043c58080170546495c48089e70026068203bc023003200a40218b5900b62d842ed85dd0f0e1d4c01340698056008c014807b078e07e496f405b804600a409f4043804600a403d81fd004600ac08f87350052) (ReplayFast.packedGroup 6 0x1de43ee86070362060c03985db025205348264001810604f40188e150002114409c8235028101ae0a684cf015649ec2ee84f70e1e022c90e888d0dca21bc09a814f0a8901360a7804d017101863b8814b1251016e08880da80af01344564031917622440938030809303240454031899e26e40378030808b00e405b86bb020d00d602a90a28063020c09e931e805b1ce446b880f061e087c09d402980aa04fc24c4017820204b40784015853a122435840038b1a00547c18f410072138c09480310b1e01d4070877b027a0fe41f88003240e194401a808b028e037c820815708a60462001c0170052011400a80e107f201d409e90f5006216347c18f41007204a427188e71e16012400185b7046600b40a280f503563e6a024c12105c24052014c01501c200e42c684fb259a005c0148143026a1d5c4fb84070f3d00a6966801501c219141f883f90b1e00e42c6800509f6050c09a87570051011600a80e107e20fe42c6858f00623e0c7a080390252138c27d8f351e664b340a88f2b006a016c0c04035802a01d43bd858f0062194406f89ca8063005403a80150062192c07040318ef6163401c8035006229e201ac58d002a3d0405b403180921a0c02b858d002a002401c8f411f0600c40cf8035002e034a01ac12909c60244000830d1db900c61f3858d002a002409e876f1f063d0401c81290d7600c45658739071a033c7af82c311d100c62c68015001204f42ea8f831e8200e409484e3002e1dbc04b8031006a0112024c58d002a002409e876f0baa1dec7c18f41007204a405680f101da03bc39c8a7907ce005c04b80e7006a012404540578b1a1dec01c8a79002a17547a0801711cd01160ac87aa802b163400a814900f5005602b858f00c227cc27d804500d60fc439592c1000a07e400b88f10dde0054470406180ae163c4c889b280af163400e800500fa044c02b83f902ae26cc02287fb09f6015c1f983f9000a01f408983f100661cac87a80af0b160182057c6d10411018602b8525000a01f40c6816521ea4f4c2c683f302520f9c0b5876f015d015e0358045800a13ec3bd85270a4605b402280e9025e1cbc319805700fa12a202bcbc3016901160b681130a4e1dec0028057008a193c397938b02ad01162ea813d022e00b40228023250501160b680570a46149c2e985cd0b1a13ec022816f09c61a54030841901b2016a08bc641022e163401c869482db148c293877b0b1a264432a864f0072005c0b68695022f001427d875713ee045c1088311060905b629189910baa04f43bd85270caa00b40a49282805b00b418090d1041a4f0c90240a5861e0bb4052416b827a054a0b4c27b011503e601c8106819f033c07c4167803a030a0b1c14d1a490576279809882b7008c053415988a6022a036c06d08e900ae01580f4819f23fc06740af816e02bc05393bd01e90556041813d0a55050e026808480f3015409f8142807f1d4403c86ed007d054e0858037000d02e622780b882a310d405c414f880202e20a6c5770171052e2be80b8828f167423541458b3a0692003c5bd000d050e2df800682831704003413f88be001a09ec5c7000d042e281800680170ccc005401b8036042a027cf4f009d00c639c80311c0104ee05d83e7046e02e204dd101155900e63f2801d0fca00e436b8023014e022c39c86dd026a189c011801b0186026c05740c18a2a1e1a01bc5f9000d006e060801b026100960128036826f00949c64031804a00c2015c0250055042e012810a8153009405440dd804a037209ac02516cd027e012809e8027009400940c1804a0302098c02505b9025e0128096825300941104125804a0d12091c0250cd104860128696823f00942f7411d804a4ec208dc0251ab9046601289da822b0094480410f804a279a086c025141504160128dde820700946ec4101804a366a07fc025179903f60128c4481f700946d940f9804a36aa07ac025144d03c60128a8a81df009454b40ed804a2a72073c0251471038e0128c5281b700945b040d9804a24f206bc02517a5034e0128be6819f00945f040cd804a37c2065c0251a19031e01289a4818b009467340c3804a2c0205bc025166902ce0128bd6816300945c140af804a2ae2056c025149d029e0128ad2814b009457540a3804a2a4a04cc025168502560128a8e812700946e8408b804a2daa043c6cf07de04ba041c4fd000d00ee7a7803a81030a0c003407f8f26001a03cc5bb000d01ce4b7800680e30fac05c403781520d1463a812d006e0cc2036c573017101ae2c7827c80cb22141e0800680c7132c05c4061810602e202cc059000d016e0b08561038101562e4800680a73b5c00340298e660844418882d060a01844f0400780a6016c0148055000e02e459c8085220248345a28b5308021a1c23f4029800e190c014405b80b6015405c84cb099a378a02dc8fd000d015601487891655014e3f28006809b1a1c05c400796b2001c04a402980a601341a480291615014e0028ae0805300a40038b58809b008c564402991fa02e4011910116a200a462a87e518ce4834631814b03a22b3a014c0290fca2d5a014d101168a48345a98f150d0602e45a884d10de600a4200814b0c2a0f9c78a8683005242842b780b305da287c02d8b548053256c3f280291b8101263b6819510aa0572023c5330909)))) (q (q (ReplayFast.packedGroup 6 0x2b1400a8ac7214215bc3f2920d010a011c566401b802e008c0099274802f1e24008803f0002005447e806900462b2c00b80350036034400e8a49169230240c38162803b000400a90a111fa008c56580350ade0034563401b8002005c00a80230026291462387e5004231448518acb00aa03440b180692725005e00b801300462b1200bc02300d203dc00d8017153d006e00088fd00462b2c01c80d10109005e39b80011e2a1a0c03480390046021435e88ad0ee22af200ad1010001004e4ad800080234834000400980021f942714007a142000600384c90001001e0ad8167000e0024018805d03fa04da004c05d001207f439c801506fe00c43b888bb0fb6001c7e080ee80130dfc39c80150ee2035400088d1103a001c02c805500222cec0368102800f00c439c801506fe1dc43bc881306b20c1c02e8001000e002436980170026180c30088430056087c14f82990142199200bc0310e72005400385db0002002401a811b021203d2004c0d500021ce400a837f0ee222ec43388d1103a005c02a8011003a006c00082ef0e72012c004813f01150076018830701ae02a47c880b280370e4400c4017800e176c02e80d50ee21ce4018801506fe234440e887702ba168c0848451022a039c4ca800985de1ce48b1804b049e0122003c0d500021dc439c8031002a0dfc00488d1103a0bbc3c3839112c6005c003818701ce012c04586e5026a034402b40078ee21ce4018801506fe234440e89630306458c3038359060e015403c80070116009409284ef007a154c1b740178f0e0e444b18001006a061c07a400980720024072801d0035002602e8069006203b406580010126043402e800901aa067c00b8035030e06b44ca8962802f032c004819f05de00c406e80d501da0444066800101260054069801f0116094400b8f91020a009c0c381ad04f5009e02a803702a6042c060878706da189496c4017803e022c04980010222032c01880ed00120354069819f05de217c40e886b002e0f3c02a8391002200143c381050dbe03142ed84f10085007e00080930222032c01880ed0012035406e86cf01a6067c31786e5063e04d400f885f002e000c02a81050dbe0144026401f801200c406e80ed019604440668001012600547c88105110a000a00bc81d09e6061c05f8168802b00e4083802d0c0e005c24286b3023a1ad40458027003e0054317926f0de600bc01986e5007500be00b856f0d6a022c31781b7005e1b94441403b805e00ea00fc017005a1aec0a58100802f0114359801700aa1df200bc6b50116009c02780c3023a1ad40458027002e029c00f882100a6061c0d6809880a7218c407811d0d6a022c0138017014e420c3bb809500c2470a00fc02d00a6016c08e86b50116009c00b80a72106007c04a82d5030e0e4403b85a6803f1ad4045862f004e49bc359811d005a0054032808d08ba014c02d8bcb002e029c84184f31792176c03380bf003d019e051850701aa1b940b0938880cb00b4029805b0d66047435a808b004e005c05382ef210618bc3bb86b1049e0d943e18391030e025427980771791016e02986b3023a1ad40458027002e029c841802d0c5e1ddc22886b1049e016c41288110f86061c2cf8095107601861f3811f043e00aa02dc6b30d6a022c31784510d62093c029811d004e005c053802d1122182c2cf87c31042203c379811d0d6a022c0138017014e420c3bb802b043e1b942fd405381a200b2015c00500560292026c59b029e3cb2023cf0f12ae0132016c02d0042036a016c6bb016d009e379809e802f08b4317926f010e2a0a00ac62f04c6089c12f80148027000401c8089022a004c08780c7025a0192008c037004e054a001c037010100060ad80110002016c303804700050046000803100b603e402281670ee2181c00180230246004492b8928802314cc0808011002e11d2013c32d0f0d000e01c8107000602dc0ad805b099e1b4402e81670ee20004022802324ae0dfc46b880f2432214c05e88a906b222b437e86830586453c0e8808b25720a6c14c808f043e0adc70a845300a600aa001c0230002495c02e81670ee20d6402280390262009c001819f01fa038c05888b311a2226c40e802d03a2022a016c0230002495c0b38771025621fc02281d304a204d403385db0fa600da001c16706b2008c098800124ae1dc40228003007e4864468889b103a00b4045806103a6094409a87a3006e019a030c05b007e059c1ac80230262000492b80ff00c2035a016c16706b2008c098800302ce1dc402d8001008a0bbc04c812d005900fe01c8084800700c407a40018002000c013c023004d0006000803183e20172000c00109ee016c2ee815b0e72008c0b38123008a00e408480ed00d603c2000c13d1ece056c01181670246016c01c800101fe034c39c8771029a24a2000c1670ee20114011812302b61ce401c805b0c0e000446b880f017a222c01882b7024e05542b781290c2100c6022873902ce1dc4468881d017a222c02d8607007209e43e1818300e6176c094860e8003020c09e815b0046059c091805b0c0e0d640228039017a2124445800101f603c4018812702aa01fc2b783e7025201343058135000a176c372803e80031dc439c921910a6020c09e819b0c0e0d6400080ed0062049c03f83e702521202018c7710e72) (q (ReplayFast.packedGroup 4 0x4c034874900360054011876d15e62bf409686c30c5e0c7c70540038002002c00f80d1241a0054013838d1e2a1a0c009806911fa1d2401c801b0046138c3678133005600943b7876d15e62bec57e812d0c5e000c18f8af5029e3822015c00b00d2003e35e8aa28017000400f80d1002a009c1c68f150d061dc401286bd0056002c04d80008017000400f802701a2483403487490016177c151839100020054850856f001e184401a888b103e0b52015c0011e2a1a0c00f8015004e0e340688771004a1af490690a10ade1f040158ab3006a003a015c001003e009c0688f150d0600541c68771004a1af435a86b305de00ac0008015214215bc0098aab156a1354023862f254900ae00090a10ade007c01380d10f823c543418015071a1dc401286bb005600d40098b288057000400a82ef01a242842b784d5001a011c10f803507ce02ec45040278002007c78a8683002601a400d8015214215bc01f80d1013a286c50987712202009450e920d0d761af45118a19141a003401a4025802a1ce445640218d6a22b200fc1d1000223f45ae8001002623f4002801500d22be4177877116763c54341873915c644045a384f1003a48345ad401d8e8a189c0a784d8803700043c4800e802f23f400040158002008c47e8acb002e2b0c031801b0026) (ReplayFast.packedGroup 3 0x13c427a80051826428488090111e2a15bc008868306922b340a78047001a38fc7e983e700e20c74561801d001e2b3a008c003000223f40af40078002000c01180070b3200fc0af800100063c5434180070b2600448088597160e2c24278802309f215bc0028b0f157e2b5c0a78047001a0bb471f83e700e200745828b11001f1b3c014400b800a03cc56e4003807e000400a8027071a007c78a868300d24834068800b0006003c00d80130d760092009c001002642842b78af315f62bc48808035001a2bd2007c00111fa00e430940038002002c00f80d1002a009c1c68f150d0601a4001801b001e009200dc001004e))) (q (ReplayFast.packedGroup 2 0x34400740038006100a007c00302bd003600180408017000c101400780062c12000c039010a000401180072202002c002805e801700049068001000e008c78a895b220242842b780110d06001480884f50016004c5728abb029e011c00683851c7e0f9c038802115b6003c57340138002008c003895b0016) (q (ReplayFast.packedGroup 1 0x1c01c801100021f1406a801901d6002c006909c800f008c007800700c6002400040038072005c011801100060002003c00715860d2456d4011810a) (ReplayFast.packedGroup 0 0x1400180170046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35505 : (runProg 6 (evenMask 217) (s35505,get4 s35505 0) p35505).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6575 := (m.poolC false [30, 34] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h28 h46 h64 h76 h80 h84 h94 h100 h114 h119 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s35505 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3528,Z7699,(R u1 Z4 1)⟩,⟨Z811,Z4660,Z811,Z811⟩,⟨Z1773,Z5329,Z1773,Z1773⟩,⟨(R u127 Z2444 127),Z6081,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3741,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1089,(R Z4991 u100 100),Z1089,Z1089⟩,⟨(R Z1950 u46 46),Z5424,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2663,Z6831,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z366 71),Z4116,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1279 121),(R (R Z5113 u20 20) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2119 121),Z5557,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u119 Z2905 119),Z7017,(R u119 Z2905 119),(R u119 Z2905 119)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z4324 u100 100),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u62 Z1509 62),Z5205,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2256,(R Z5684 u100 100),Z2256,Z2256⟩,⟨(R u127 (R u119 Z3255 119) 127),Z7347,(R u127 (R u119 Z3255 119) 127),(R u127 (R u119 Z3255 119) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3593,Z7782,(R u65 Z25 65)⟩,⟨(R Z885 u20 20),(R (R Z4914 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1815 u100 100),Z5349,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u80 Z2498 80),Z6425,(R u80 Z2498 80),(R u80 Z2498 80)⟩⟩,⟨⟨Z289,Z3805,Z289,Z289⟩,⟨Z1129,(R (R Z5058 u20 20) u84 84),Z1129,Z1129⟩,⟨Z1975,(R Z5447 u100 100),Z1975,Z1975⟩,⟨(R Z2743 u55 55),Z6867,(R Z2743 u55 55),(R Z2743 u55 55)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4154 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1346 28),(R (R (R Z5133 u20 20) u84 84) u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2173,Z5598,Z2173,Z2173⟩,⟨(R u57 Z2946 57),Z7139,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z647,Z4372,Z647,Z647⟩,⟨Z1580,(R Z5235 u100 100),Z1580,Z1580⟩,⟨Z2313,Z5728,Z2313,Z2313⟩,⟨Z3355,Z7506,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3645,Z7835,(R u1 Z41 1)⟩,⟨Z958,(R Z4940 u100 100),Z958,Z958⟩,⟨Z1832,Z5369,Z1832,Z1832⟩,⟨(R u114 Z2590 114),Z6639,(R u114 Z2590 114),(R u114 Z2590 114)⟩⟩,⟨⟨(R u7 Z312 7),Z3858,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R (R (R Z5076 u20 20) u84 84) u100 100),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨(R u71 Z2021 71),Z5469,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z2800 126),Z6895,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u76 Z478 76),Z4202,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R Z1390 u92 92),(R (R Z5154 u20 20) u84 84),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2206,Z5623,Z2206,Z2206⟩,⟨(R u57 Z3022 57),Z7185,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z703 u94 94),(R Z4476 u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u28 Z1617 28),(R Z5256 u100 100),(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨(R Z2346 u125 125),Z5765,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3422,Z7585,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3708,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1058,Z4964,Z1058,Z1058⟩,⟨Z1908,Z5390,Z1908,Z1908⟩,⟨(R Z2634 u55 55),Z6757,(R Z2634 u55 55),(R Z2634 u55 55)⟩⟩,⟨⟨(R u71 Z330 71),(R Z3927 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1230 u84 84),(R (R Z5094 u20 20) u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2076,Z5501,Z2076,Z2076⟩,⟨(R u127 (R u119 Z2859 119) 127),Z6963,(R u127 (R u119 Z2859 119) 127),(R u127 (R u119 Z2859 119) 127)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4268 u100 100),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1461,(R (R Z5176 u20 20) u84 84),Z1461,Z1461⟩,⟨Z2235,(R Z5659 u100 100),Z2235,Z2235⟩,⟨(R Z3092 u64 64),Z7267,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z748 71),Z4560,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1703 65),Z5296,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2405,Z5819,Z2405,Z2405⟩,⟨Z3488,Z7625,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3546,Z7708,(R u1 Z12 1)⟩,⟨(R u1 Z830 1),Z4716,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1782,Z5335,Z1782,Z1782⟩,⟨Z2459,Z6143,Z2459,Z2459⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3758,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1102,(R Z5000 u100 100),Z1102,Z1102⟩,⟨Z1957,Z5432,Z1957,Z1957⟩,⟨Z2674,Z6848,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4128 u20 20) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u28 Z1291 28),(R (R Z5118 u20 20) u84 84),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u121 Z2126 121),Z5581,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2920,Z7027,Z2920,Z2920⟩⟩,⟨⟨Z611,Z4334,Z611,Z611⟩,⟨(R u62 Z1516 62),(R Z5210 u100 100),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2267 u12 12),(R Z5691 u100 100),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3317,Z7372,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3606,Z7798,(R u65 Z29 65)⟩,⟨(R u114 Z899 114),Z4921,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1820,(R Z5354 u100 100),Z1820,Z1820⟩,⟨(R u57 Z2521 57),Z6497,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z293,Z3827,Z293,Z293⟩,⟨(R u7 Z1141 7),(R (R Z5062 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1984 7),Z5454,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u119 Z2757 119),Z6874,(R u119 Z2757 119),(R u119 Z2757 119)⟩⟩,⟨⟨Z450,(R (R Z4162 u20 20) u84 84),Z450,Z450⟩,⟨(R u28 Z1351 28),(R (R Z5138 u20 20) u84 84),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R Z2183 u122 122),Z5604,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z2956 121),Z7152,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z652,Z4428,Z652,Z652⟩,⟨(R u127 Z1586 127),Z5239,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2320 u46 46),Z5735,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3373,Z7533,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3653,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z967 u84 84),Z4947,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1836,Z5374,Z1836,Z1836⟩,⟨(R u114 Z2599 114),Z6675,(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨(R u7 Z317 7),Z3862,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1197,(R (R Z5080 u20 20) u84 84),Z1197,Z1197⟩,⟨Z2033,Z5476,Z2033,Z2033⟩,⟨(R u126 (R u114 Z2809 114) 126),Z6899,(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩⟩,⟨⟨(R u76 Z482 76),Z4216,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u28 Z1395 28),(R (R Z5160 u20 20) u84 84),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2213,Z5630,Z2213,Z2213⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7223,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4488 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1659,Z5264,Z1659,Z1659⟩,⟨(R u126 Z2382 126),Z5772,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3428,Z7605,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3715,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1072,Z4975,Z1072,Z1072⟩,⟨Z1921,Z5395,Z1921,Z1921⟩,⟨Z2643,Z6767,Z2643,Z2643⟩⟩,⟨⟨Z334,Z4062,Z334,Z334⟩,⟨(R Z1234 u84 84),(R (R Z5099 u20 20) u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2080,(R Z5509 u100 100),Z2080,Z2080⟩,⟨(R u127 (R u119 Z2865 119) 127),Z6976,(R u127 (R u119 Z2865 119) 127),(R u127 (R u119 Z2865 119) 127)⟩⟩,⟨⟨Z535,Z4278,Z535,Z535⟩,⟨Z1472,(R (R Z5187 u20 20) u84 84),Z1472,Z1472⟩,⟨Z2239,(R Z5665 u100 100),Z2239,Z2239⟩,⟨(R (R Z3121 u92 92) u122 122),Z7279,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨(R u80 Z787 80),Z4592,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1717,Z5314,Z1717,Z1717⟩,⟨Z2423,Z5832,Z2423,Z2423⟩,⟨Z3498,Z7654,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3569,Z7720,(R u1 Z16 1)⟩,⟨(R u65 Z847 65),(R (R Z4906 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1790,(R Z5340 u100 100),Z1790,Z1790⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6245,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z267,Z3762,Z267,Z267⟩,⟨Z1115,Z5022,Z1115,Z1115⟩,⟨Z1965,Z5436,Z1965,Z1965⟩,⟨(R u114 Z2694 114),Z6856,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4136 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1322,(R (R Z5123 u20 20) u84 84),Z1322,Z1322⟩,⟨Z2151,(R Z5588 u100 100),Z2151,Z2151⟩,⟨(R u57 Z2935 57),Z7047,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z625,Z4344,Z625,Z625⟩,⟨Z1553,Z5214,Z1553,Z1553⟩,⟨(R u76 Z2275 76),(R Z5703 u100 100),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3322,Z7383,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3611,Z7810,(R u65 Z33 65)⟩,⟨(R u114 Z910 114),(R Z4925 u100 100),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1824,(R Z5359 u100 100),Z1824,Z1824⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6515,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩⟩,⟨⟨Z297,Z3831,Z297,Z297⟩,⟨(R u71 Z1161 71),(R (R Z5066 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1995 7),Z5459,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2770 u125 125),Z6885,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4176 u20 20) u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1367,(R (R Z5144 u20 20) u84 84),Z1367,Z1367⟩,⟨(R Z2188 u122 122),Z5610,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u121 Z2963 121),Z7159,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z677 u46 46),Z4440,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u127 Z1592 127),Z5244,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2328,Z5748,Z2328,Z2328⟩,⟨Z3384,Z7553,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3674,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1032,Z4952,Z1032,Z1032⟩,⟨Z1871,Z5379,Z1871,Z1871⟩,⟨(R (R u114 Z2608 114) u122 122),Z6713,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩⟩,⟨⟨(R u71 Z321 71),Z3873,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1210,(R (R Z5085 u20 20) u84 84),Z1210,Z1210⟩,⟨Z2047,Z5481,Z2047,Z2047⟩,⟨(R u126 (R u114 Z2816 114) 126),Z6911,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨Z491,Z4240,Z491,Z491⟩,⟨(R u28 (R (R Z1415 u12 12) u20 20) 28),(R (R Z5165 u20 20) u84 84),(R u28 (R (R Z1415 u12 12) u20 20) 28),(R u28 (R (R Z1415 u12 12) u20 20) 28)⟩,⟨Z2224,Z5636,Z2224,Z2224⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7235,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R Z728 u16 16),Z4520,(R Z728 u16 16),(R Z728 u16 16)⟩,⟨Z1680,Z5273,Z1680,Z1680⟩,⟨(R u126 Z2390 126),Z5786,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3445,Z7612,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3722,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1077,Z4980,Z1077,Z1077⟩,⟨Z1925,Z5410,Z1925,Z1925⟩,⟨Z2649,Z6800,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z340 7),Z4080,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1248 57),(R (R Z5104 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2086 57),Z5517,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u119 Z2874 119),Z6986,(R u119 Z2874 119),(R u119 Z2874 119)⟩⟩,⟨⟨(R u76 Z576 76),Z4298,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1490,Z5195,Z1490,Z1490⟩,⟨Z2243,(R Z5672 u100 100),Z2243,Z2243⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7314,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),Z4610,(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R u114 Z1746 114),Z5318,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u127 Z2430 127),Z5850,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3505,Z7668,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3585,Z7769,(R u65 Z20 65)⟩,⟨(R u65 Z854 65),(R (R Z4910 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1805,Z5344,Z1805,Z1805⟩,⟨(R u80 Z2489 80),Z6377,(R u80 Z2489 80),(R u80 Z2489 80)⟩⟩,⟨⟨Z272,Z3789,Z272,Z272⟩,⟨(R Z1124 u94 94),Z5049,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1971,(R Z5443 u100 100),Z1971,Z1971⟩,⟨Z2729,Z6861,Z2729,Z2729⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4144 u20 20) u84 84) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z5128 u20 20) u84 84) u100 100),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R Z2162 u46 46),(R Z5593 u100 100),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2940 57),Z7101,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z635,Z4358,Z635,Z635⟩,⟨Z1574,Z5222,Z1574,Z1574⟩,⟨(R u76 Z2287 76),Z5713,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3337,Z7388,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,Z7825,(R u1 Z37 1)⟩,⟨(R Z940 u20 20),Z4935,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1828,Z5364,Z1828,Z1828⟩,⟨(R u121 Z2548 121),Z6577,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3839,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1169 71),(R (R Z5071 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u119 (R u71 Z2013 71) 119),Z5464,(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨(R u62 Z2781 62),Z6890,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4180 u20 20) u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1385,(R (R Z5149 u20 20) u84 84),Z1385,Z1385⟩,⟨Z2196,Z5618,Z2196,Z2196⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7175,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z687,Z4456,Z687,Z687⟩,⟨(R u127 Z1598 127),(R Z5249 u100 100),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2336,Z5757,Z2336,Z2336⟩,⟨Z3390,Z7572,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3689,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1049,Z4958,Z1049,Z1049⟩,⟨Z1900,Z5385,Z1900,Z1900⟩,⟨Z2613,Z6742,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z326 71),Z3877,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1223,(R (R (R Z5090 u20 20) u84 84) u100 100),Z1223,Z1223⟩,⟨Z2058,Z5486,Z2058,Z2058⟩,⟨(R u119 Z2854 119),Z6926,(R u119 Z2854 119),(R u119 Z2854 119)⟩⟩,⟨⟨(R Z517 u12 12),Z4256,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1447,(R (R Z5170 u20 20) u84 84),Z1447,Z1447⟩,⟨Z2230,Z5650,Z2230,Z2230⟩,⟨(R u121 Z3059 121),Z7261,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4544,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u65 Z1695 65),Z5288,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2396,Z5800,Z2396,Z2396⟩,⟨Z3454,Z7618,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3735,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1082,Z4986,Z1082,Z1082⟩,⟨Z1937,Z5418,Z1937,Z1937⟩,⟨(R u119 Z2656 119),Z6813,(R u119 Z2656 119),(R u119 Z2656 119)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4096,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u121 Z1271 121),(R (R Z5108 u20 20) u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2100 57),Z5532,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z2899 u55 55) u64 64),Z7010,(R (R Z2899 u55 55) u64 64),(R (R Z2899 u55 55) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z4314,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5199,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2248,(R Z5678 u100 100),Z2248,Z2248⟩,⟨(R (R u62 (R Z3194 u46 46) 62) u64 64),Z7328,(R (R u62 (R Z3194 u46 46) 62) u64 64),(R (R u62 (R Z3194 u46 46) 62) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),Z4636,(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R u114 Z1758 114),Z5323,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u127 Z2439 127),Z6053,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3521,Z7676,Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3531,Z7705,(R u1 Z5 1)⟩,⟨(R u1 Z814 1),Z4666,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1776,Z5330,Z1776,Z1776⟩,⟨(R u127 Z2446 127),Z6083,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3750,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1098,(R Z4995 u100 100),Z1098,Z1098⟩,⟨Z1951,Z5428,Z1951,Z1951⟩,⟨Z2666,Z6832,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4122 u20 20) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1280 121),(R (R (R Z5115 u20 20) u84 84) u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2121 121),Z5562,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u119 Z2910 119),Z7022,(R u119 Z2910 119),(R u119 Z2910 119)⟩⟩,⟨⟨Z599,Z4328,Z599,Z599⟩,⟨(R u62 Z1510 62),Z5206,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2259,(R Z5685 u100 100),Z2259,Z2259⟩,⟨(R u127 Z3256 127),Z7364,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3594,Z7783,(R u65 Z26 65)⟩,⟨(R (R Z887 u20 20) u50 50),(R (R Z4916 u20 20) u84 84),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨(R Z1816 u100 100),Z5350,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R Z2501 u128 128),Z6427,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨Z290,Z3806,Z290,Z290⟩,⟨(R u7 Z1132 7),(R (R Z5059 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1976,(R Z5450 u100 100),Z1976,Z1976⟩,⟨Z2744,Z6869,Z2744,Z2744⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4156 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1347 28),(R (R (R Z5134 u20 20) u84 84) u100 100),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2175,Z5599,Z2175,Z2175⟩,⟨(R u57 Z2947 57),Z7145,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z649,Z4408,Z649,Z649⟩,⟨Z1581,Z5236,Z1581,Z1581⟩,⟨(R Z2316 u46 46),Z5729,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3357,Z7508,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3647,Z7838,(R u1 Z42 1)⟩,⟨Z961,Z4941,Z961,Z961⟩,⟨Z1833,Z5370,Z1833,Z1833⟩,⟨(R u114 Z2592 114),Z6653,(R u114 Z2592 114),(R u114 Z2592 114)⟩⟩,⟨⟨(R u7 Z314 7),Z3859,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1182,(R (R Z5077 u20 20) u84 84),Z1182,Z1182⟩,⟨(R u119 (R u71 Z2022 71) 119),Z5471,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R u126 (R u114 Z2803 114) 126),Z6896,(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩⟩,⟨⟨(R u76 Z479 76),Z4204,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1391 u92 92),(R (R Z5155 u20 20) u84 84),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2207,Z5625,Z2207,Z2207⟩,⟨(R u57 Z3032 57),Z7209,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z705,(R Z4478 u100 100),Z705,Z705⟩,⟨(R (R Z1630 u16 16) u64 64),Z5258,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R Z2347 u125 125),Z5766,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3424,Z7598,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3710,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1064,Z4966,Z1064,Z1064⟩,⟨Z1914,Z5392,Z1914,Z1914⟩,⟨(R Z2635 u55 55),Z6758,(R Z2635 u55 55),(R Z2635 u55 55)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4050 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1231 u84 84),(R (R Z5095 u20 20) u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2077 u100 100),Z5503,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u127 (R u119 Z2860 119) 127),Z6965,(R u127 (R u119 Z2860 119) 127),(R u127 (R u119 Z2860 119) 127)⟩⟩,⟨⟨(R u76 Z525 76),Z4270,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1464,(R (R Z5183 u20 20) u84 84),Z1464,Z1464⟩,⟨Z2236,(R Z5661 u100 100),Z2236,Z2236⟩,⟨Z3105,Z7272,Z3105,Z3105⟩⟩,⟨⟨(R u71 Z749 71),Z4564,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1704 65),Z5307,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2406,Z5820,Z2406,Z2406⟩,⟨Z3489,Z7628,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3547,Z7713,(R u1 Z13 1)⟩,⟨(R u65 Z840 65),Z4724,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1787,Z5336,Z1787,Z1787⟩,⟨(R (R Z2475 u46 46) u64 64),Z6151,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3759,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1103,Z5010,Z1103,Z1103⟩,⟨Z1959,Z5433,Z1959,Z1959⟩,⟨Z2683,Z6849,Z2683,Z2683⟩⟩,⟨⟨Z387,(R (R Z4130 u20 20) u84 84),Z387,Z387⟩,⟨(R u28 Z1300 28),(R (R Z5119 u20 20) u84 84),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u121 Z2128 121),Z5582,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2923,Z7029,Z2923,Z2923⟩⟩,⟨⟨Z620,Z4336,Z620,Z620⟩,⟨(R u62 Z1518 62),Z5211,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2269,(R Z5698 u100 100),Z2269,Z2269⟩,⟨Z3318,Z7377,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3608,Z7799,(R u65 Z30 65)⟩,⟨Z907,Z4922,Z907,Z907⟩,⟨Z1821,(R Z5355 u100 100),Z1821,Z1821⟩,⟨(R u57 Z2522 57),Z6507,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z294,Z3828,Z294,Z294⟩,⟨(R u7 Z1143 7),(R (R Z5063 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1986 7),Z5455,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u119 Z2758 119),Z6876,(R u119 Z2758 119),(R u119 Z2758 119)⟩⟩,⟨⟨Z458,(R (R Z4164 u20 20) u84 84),Z458,Z458⟩,⟨Z1352,(R (R Z5140 u20 20) u84 84),Z1352,Z1352⟩,⟨(R Z2185 u122 122),Z5605,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u121 Z2957 121),Z7153,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z657,Z4432,Z657,Z657⟩,⟨(R u127 Z1588 127),Z5240,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2323,Z5736,Z2323,Z2323⟩,⟨Z3375,Z7540,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3656,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z968 u84 84),Z4948,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1837,Z5375,Z1837,Z1837⟩,⟨(R u114 Z2602 114),Z6683,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u71 Z318 71),Z3863,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1203 u20 20),(R (R Z5081 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2041,Z5477,Z2041,Z2041⟩,⟨(R u126 Z2812 126),Z6901,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z483,Z4220,Z483,Z483⟩,⟨(R u28 Z1398 28),(R (R Z5161 u20 20) u84 84),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2219,Z5633,Z2219,Z2219⟩,⟨(R u121 Z3046 121),Z7232,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4494 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1663 1),Z5265,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2384 126),Z5781,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3430,Z7606,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3716,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1074,Z4976,Z1074,Z1074⟩,⟨Z1922,Z5399,Z1922,Z1922⟩,⟨(R u119 Z2645 119),Z6773,(R u119 Z2645 119),(R u119 Z2645 119)⟩⟩,⟨⟨(R u7 Z335 7),Z4064,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1235,(R (R Z5100 u20 20) u84 84),Z1235,Z1235⟩,⟨(R Z2081 u100 100),Z5511,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u127 (R u119 Z2866 119) 127),Z6977,(R u127 (R u119 Z2866 119) 127),(R u127 (R u119 Z2866 119) 127)⟩⟩,⟨⟨Z545,Z4282,Z545,Z545⟩,⟨Z1484,(R (R Z5188 u20 20) u84 84),Z1484,Z1484⟩,⟨Z2240,(R Z5668 u100 100),Z2240,Z2240⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z7281,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),Z4596,(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1723,(R Z5315 u100 100),Z1723,Z1723⟩,⟨(R Z2427 u63 63),Z5833,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3500,Z7662,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3570,Z7723,(R u1 Z17 1)⟩,⟨(R u65 Z849 65),(R (R Z4907 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1791,Z5341,Z1791,Z1791⟩,⟨Z2482,Z6269,Z2482,Z2482⟩⟩,⟨⟨Z268,Z3763,Z268,Z268⟩,⟨Z1118,Z5027,Z1118,Z1118⟩,⟨Z1966,Z5438,Z1966,Z1966⟩,⟨(R u114 Z2703 114),Z6857,(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4138 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z5124 u20 20) u84 84),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R Z2157 u46 46),(R Z5589 u100 100),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2936 57),Z7062,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z628,Z4350,Z628,Z628⟩,⟨Z1554,Z5215,Z1554,Z1554⟩,⟨(R u76 Z2278 76),(R Z5705 u100 100),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3325,Z7384,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,Z7813,(R u65 Z34 65)⟩,⟨(R Z911 u84 84),Z4926,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1825,(R Z5360 u100 100),Z1825,Z1825⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6519,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩⟩,⟨⟨Z298,Z3833,Z298,Z298⟩,⟨(R u71 Z1163 71),(R (R Z5068 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2007 71),Z5460,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2772,Z6887,Z2772,Z2772⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4177 u20 20) u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1378,(R (R Z5145 u20 20) u84 84),Z1378,Z1378⟩,⟨Z2189,Z5612,Z2189,Z2189⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7163,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R (R Z678 u16 16) u46 46),Z4442,(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨(R u127 Z1594 127),Z5245,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2330,Z5750,Z2330,Z2330⟩,⟨Z3385,Z7554,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3675,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1044,Z4953,Z1044,Z1044⟩,⟨Z1879,Z5380,Z1879,Z1879⟩,⟨(R (R u114 Z2610 114) u122 122),Z6725,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩⟩,⟨⟨(R u71 Z322 71),Z3874,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1212,(R (R Z5086 u20 20) u84 84),Z1212,Z1212⟩,⟨Z2052,Z5483,Z2052,Z2052⟩,⟨(R u126 Z2818 126),Z6914,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z493,Z4244,Z493,Z493⟩,⟨(R u28 (R (R Z1418 u12 12) u20 20) 28),(R (R Z5167 u20 20) u84 84),(R u28 (R (R Z1418 u12 12) u20 20) 28),(R u28 (R (R Z1418 u12 12) u20 20) 28)⟩,⟨Z2225,Z5643,Z2225,Z2225⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7242,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4524,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1689 65),Z5275,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2391 126),Z5794,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3446,Z7613,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3729,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1078,Z4981,Z1078,Z1078⟩,⟨Z1928,Z5412,Z1928,Z1928⟩,⟨(R u119 Z2651 119),Z6810,(R u119 Z2651 119),(R u119 Z2651 119)⟩⟩,⟨⟨(R u7 Z341 7),Z4084,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1265 121),(R (R Z5105 u20 20) u84 84),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2089 57),Z5519,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2878,Z6987,Z2878,Z2878⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),Z4302,(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5196 u100 100),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2244,(R Z5673 u100 100),Z2244,Z2244⟩,⟨(R u62 Z3181 62),Z7320,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z4614,(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R u114 Z1755 114),Z5319,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u127 Z2433 127),Z5869,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3506,Z7673,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3586,Z7770,(R u65 Z21 65)⟩,⟨(R u65 Z856 65),(R (R Z4911 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1808,Z5345,Z1808,Z1808⟩,⟨Z2491,Z6379,Z2491,Z2491⟩⟩,⟨⟨Z285,Z3799,Z285,Z285⟩,⟨(R Z1126 u94 94),Z5052,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1972,(R Z5444 u100 100),Z1972,Z1972⟩,⟨Z2738,Z6863,Z2738,Z2738⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4146 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1341,(R (R (R Z5129 u20 20) u84 84) u100 100),Z1341,Z1341⟩,⟨Z2164,(R Z5594 u100 100),Z2164,Z2164⟩,⟨(R u57 Z2941 57),Z7112,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z641,Z4362,Z641,Z641⟩,⟨(R Z1575 u63 63),(R Z5223 u100 100),(R Z1575 u63 63),(R Z1575 u63 63)⟩,⟨(R Z2289 u100 100),Z5715,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3351,Z7390,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3627,Z7827,(R u1 Z38 1)⟩,⟨(R Z942 u20 20),Z4937,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1829,Z5365,Z1829,Z1829⟩,⟨(R u121 Z2550 121),Z6579,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3840,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R (R Z5073 u20 20) u84 84),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R u71 Z2016 71),Z5465,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z2786 62),Z6892,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z472,(R (R Z4182 u20 20) u84 84),Z472,Z472⟩,⟨Z1387,(R (R Z5150 u20 20) u84 84),Z1387,Z1387⟩,⟨Z2198,Z5620,Z2198,Z2198⟩,⟨Z3018,Z7176,Z3018,Z3018⟩⟩,⟨⟨(R u80 Z689 80),Z4458,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1600,(R Z5251 u100 100),Z1600,Z1600⟩,⟨(R Z2342 u125 125),Z5758,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3412,Z7573,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3691,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1051,Z4959,Z1051,Z1051⟩,⟨Z1902,Z5386,Z1902,Z1902⟩,⟨Z2623,Z6743,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z327 71),Z3878,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1224,(R (R Z5091 u20 20) u84 84),Z1224,Z1224⟩,⟨Z2059,Z5490,Z2059,Z2059⟩,⟨(R u119 Z2855 119),Z6928,(R u119 Z2855 119),(R u119 Z2855 119)⟩⟩,⟨⟨(R Z518 u12 12),Z4262,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1450,(R (R Z5173 u20 20) u84 84),Z1450,Z1450⟩,⟨Z2232,(R Z5653 u100 100),Z2232,Z2232⟩,⟨(R u121 Z3060 121),Z7262,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z742 71),Z4548,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1698 65),Z5290,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2401,Z5809,Z2401,Z2401⟩,⟨Z3456,Z7619,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3737,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1083,Z4987,Z1083,Z1083⟩,⟨(R Z1945 u46 46),Z5421,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u119 Z2657 119),Z6814,(R u119 Z2657 119),(R u119 Z2657 119)⟩⟩,⟨⟨(R u71 Z363 71),Z4106,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1274 121),(R (R Z5110 u20 20) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2112 121),Z5540,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z2900 u55 55) u64 64),Z7011,(R (R Z2900 u55 55) u64 64),(R (R Z2900 u55 55) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z4318,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R Z1499 u125 125),Z5200,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2250,(R Z5680 u100 100),Z2250,Z2250⟩,⟨(R u126 Z3207 126),Z7329,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z4640,(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R Z1760 u100 100),Z5324,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2440,Z6057,Z2440,Z2440⟩,⟨Z3522,Z7678,Z3522,Z3522⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3534,Z7706,(R u1 Z6 1)⟩,⟨(R u1 Z817 1),Z4668,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1777,Z5331,Z1777,Z1777⟩,⟨Z2449,Z6087,Z2449,Z2449⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3754,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1100,(R Z4998 u100 100),Z1100,Z1100⟩,⟨Z1955,Z5429,Z1955,Z1955⟩,⟨Z2671,Z6833,Z2671,Z2671⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4124 u20 20) u84 84),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1282,(R (R Z5116 u20 20) u84 84),Z1282,Z1282⟩,⟨(R u121 Z2123 121),Z5564,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u119 Z2911 119),Z7023,(R u119 Z2911 119),(R u119 Z2911 119)⟩⟩,⟨⟨Z602,Z4330,Z602,Z602⟩,⟨(R u62 Z1513 62),Z5208,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R Z2264 u12 12),(R Z5689 u100 100),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u127 (R u119 Z3257 119) 127),Z7366,(R u127 (R u119 Z3257 119) 127),(R u127 (R u119 Z3257 119) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3595,Z7785,(R u65 Z27 65)⟩,⟨(R (R Z888 u20 20) u50 50),(R (R Z4918 u20 20) u84 84),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨Z1817,(R Z5352 u100 100),Z1817,Z1817⟩,⟨Z2507,Z6435,Z2507,Z2507⟩⟩,⟨⟨Z291,Z3823,Z291,Z291⟩,⟨(R u7 Z1135 7),(R (R Z5060 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1977,(R Z5451 u100 100),Z1977,Z1977⟩,⟨(R u119 Z2748 119),Z6870,(R u119 Z2748 119),(R u119 Z2748 119)⟩⟩,⟨⟨Z436,(R (R Z4158 u20 20) u84 84),Z436,Z436⟩,⟨(R u28 Z1349 28),(R (R (R Z5135 u20 20) u84 84) u100 100),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2177,Z5601,Z2177,Z2177⟩,⟨(R u57 Z2948 57),Z7146,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z650,Z4416,Z650,Z650⟩,⟨Z1582,Z5237,Z1582,Z1582⟩,⟨(R Z2318 u46 46),Z5730,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3359,Z7516,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3649,Z7844,(R u1 Z43 1)⟩,⟨(R Z964 u84 84),Z4942,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1834,Z5371,Z1834,Z1834⟩,⟨(R u114 Z2596 114),Z6659,(R u114 Z2596 114),(R u114 Z2596 114)⟩⟩,⟨⟨(R u7 Z315 7),Z3860,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1184,(R (R Z5078 u20 20) u84 84),Z1184,Z1184⟩,⟨(R u119 (R u71 Z2023 71) 119),Z5473,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R u126 Z2806 126),Z6897,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4208 u100 100),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R Z1392 u92 92),(R (R Z5157 u20 20) u84 84),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2210,Z5627,Z2210,Z2210⟩,⟨(R u57 Z3033 57),Z7220,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4480 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u80 Z1640 80),Z5260,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u126 Z2377 126),Z5770,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3425,Z7599,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3712,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1067,(R Z4967 u100 100),Z1067,Z1067⟩,⟨Z1919,Z5393,Z1919,Z1919⟩,⟨Z2637,Z6759,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4052 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1232,(R (R Z5097 u20 20) u84 84),Z1232,Z1232⟩,⟨(R Z2078 u100 100),Z5504,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u127 (R u119 Z2862 119) 127),Z6968,(R u127 (R u119 Z2862 119) 127),(R u127 (R u119 Z2862 119) 127)⟩⟩,⟨⟨(R u76 Z526 76),Z4272,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1469,(R (R Z5184 u20 20) u84 84),Z1469,Z1469⟩,⟨Z2237,(R Z5663 u100 100),Z2237,Z2237⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z7273,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z751 71),Z4576,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1706,Z5308,Z1706,Z1706⟩,⟨Z2408,Z5821,Z2408,Z2408⟩,⟨Z3491,Z7637,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3550,Z7714,(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R (R Z4904 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1788,Z5337,Z1788,Z1788⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6155,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3760,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,Z5017,Z1108,Z1108⟩,⟨Z1961,Z5434,Z1961,Z1961⟩,⟨(R (R Z2690 u20 20) u50 50),Z6850,(R (R Z2690 u20 20) u50 50),(R (R Z2690 u20 20) u50 50)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4132 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1302 28),(R (R Z5120 u20 20) u84 84),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2131,Z5584,Z2131,Z2131⟩,⟨(R Z2930 u128 128),Z7032,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z621,Z4338,Z621,Z621⟩,⟨(R u62 Z1519 62),Z5212,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2271,(R Z5699 u100 100),Z2271,Z2271⟩,⟨Z3319,Z7378,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3609,Z7801,(R u65 Z31 65)⟩,⟨(R u114 Z908 114),Z4923,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1822,(R Z5356 u100 100),Z1822,Z1822⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6509,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩⟩,⟨⟨Z295,Z3829,Z295,Z295⟩,⟨(R u7 Z1146 7),(R (R Z5064 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1990 7),Z5456,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u119 Z2761 119),Z6879,(R u119 Z2761 119),(R u119 Z2761 119)⟩⟩,⟨⟨Z459,(R (R Z4170 u20 20) u84 84),Z459,Z459⟩,⟨Z1358,(R (R Z5141 u20 20) u84 84),Z1358,Z1358⟩,⟨(R Z2186 u122 122),Z5606,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z2961 121),Z7154,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z675 u16 16) u46 46),Z4434,(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨(R u127 Z1589 127),Z5242,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2325,Z5745,Z2325,Z2325⟩,⟨Z3378,Z7546,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3670,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z969,Z4949,Z969,Z969⟩,⟨Z1838,Z5377,Z1838,Z1838⟩,⟨(R u114 Z2605 114),Z6691,(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨(R u71 Z319 71),Z3866,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1205 u20 20),(R (R Z5083 u20 20) u84 84),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2042,Z5478,Z2042,Z2042⟩,⟨(R u126 Z2813 126),Z6905,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z485,Z4224,Z485,Z485⟩,⟨(R u28 Z1401 28),(R (R Z5162 u20 20) u84 84),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2220,Z5634,Z2220,Z2220⟩,⟨(R u121 Z3047 121),Z7233,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4508 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),Z5266,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2386 126),Z5783,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3441,Z7607,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3718,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1075,Z4977,Z1075,Z1075⟩,⟨Z1923,Z5400,Z1923,Z1923⟩,⟨(R u119 Z2646 119),Z6774,(R u119 Z2646 119),(R u119 Z2646 119)⟩⟩,⟨⟨(R u7 Z337 7),Z4072,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1239 57),(R (R Z5102 u20 20) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2082 u100 100),Z5513,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u127 (R u119 Z2868 119) 127),Z6978,(R u127 (R u119 Z2868 119) 127),(R u127 (R u119 Z2868 119) 127)⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z4288,(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨Z1485,(R (R Z5190 u20 20) u84 84),Z1485,Z1485⟩,⟨Z2241,(R Z5669 u100 100),Z2241,Z2241⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7285,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u80 Z794 80),Z4602,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1743,Z5316,Z1743,Z1743⟩,⟨Z2428,Z5845,Z2428,Z2428⟩,⟨Z3501,Z7663,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,Z7725,(R u1 Z18 1)⟩,⟨(R u65 Z851 65),(R (R Z4908 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1802,Z5342,Z1802,Z1802⟩,⟨Z2485,Z6271,Z2485,Z2485⟩⟩,⟨⟨Z269,Z3764,Z269,Z269⟩,⟨Z1121,Z5039,Z1121,Z1121⟩,⟨Z1968,Z5439,Z1968,Z1968⟩,⟨(R (R Z2717 u84 84) u100 100),Z6858,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4140 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z5125 u20 20) u84 84),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R Z2159 u46 46),(R Z5590 u100 100),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2938 57),Z7064,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z629,Z4354,Z629,Z629⟩,⟨Z1564,Z5218,Z1564,Z1564⟩,⟨(R u76 Z2281 76),Z5708,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3326,Z7385,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z35,Z3615,Z7818,Z35⟩,⟨Z917,Z4933,Z917,Z917⟩,⟨Z1826,(R Z5361 u100 100),Z1826,Z1826⟩,⟨(R u121 Z2544 121),Z6527,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z302 7),Z3835,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u119 (R u71 Z1165 71) 119),(R (R Z5069 u20 20) u84 84),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨(R u71 Z2010 71),Z5461,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 Z2774 62),Z6888,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4178 u20 20) u84 84),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1381,(R (R Z5146 u20 20) u84 84),Z1381,Z1381⟩,⟨Z2193,Z5613,Z2193,Z2193⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7165,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u80 Z679 80),Z4444,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u127 Z1595 127),(R Z5247 u100 100),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2332,Z5753,Z2332,Z2332⟩,⟨Z3386,Z7557,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3677,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1046,(R Z4954 u100 100),Z1046,Z1046⟩,⟨Z1897,Z5382,Z1897,Z1897⟩,⟨(R (R u114 Z2611 114) u122 122),Z6740,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩⟩,⟨⟨(R u71 Z324 71),Z3875,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1217,(R (R Z5088 u20 20) u84 84),Z1217,Z1217⟩,⟨Z2053,Z5484,Z2053,Z2053⟩,⟨(R u119 Z2852 119),Z6920,(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨(R Z514 u12 12),Z4248,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u28 (R (R Z1419 u12 12) u20 20) 28),(R (R Z5168 u20 20) u84 84),(R u28 (R (R Z1419 u12 12) u20 20) 28),(R u28 (R (R Z1419 u12 12) u20 20) 28)⟩,⟨Z2226,Z5647,Z2226,Z2226⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7245,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4528,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u65 Z1692 65),Z5281,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2393 126),Z5798,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3447,Z7614,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3732,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1079,Z4983,Z1079,Z1079⟩,⟨Z1931,Z5413,Z1931,Z1931⟩,⟨(R u119 Z2652 119),Z6811,(R u119 Z2652 119),(R u119 Z2652 119)⟩⟩,⟨⟨(R u7 Z344 7),Z4088,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1268 121),(R (R Z5106 u20 20) u84 84),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2091 57),(R Z5522 u100 100),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2890,Z6988,Z2890,Z2890⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z4306,(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5197,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2245,(R Z5676 u100 100),Z2245,Z2245⟩,⟨(R u62 Z3183 62),Z7326,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u80 Z798 80),Z4616,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1756,Z5320,Z1756,Z1756⟩,⟨(R u127 Z2435 127),Z6029,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3517,Z7674,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,Z7771,(R u65 Z22 65)⟩,⟨Z859,(R (R Z4912 u20 20) u84 84),Z859,Z859⟩,⟨(R Z1813 u100 100),Z5347,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u80 Z2493 80),Z6383,(R u80 Z2493 80),(R u80 Z2493 80)⟩⟩,⟨⟨Z287,Z3801,Z287,Z287⟩,⟨(R Z1127 u94 94),Z5054,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1973,(R Z5445 u100 100),Z1973,Z1973⟩,⟨(R Z2740 u55 55),Z6864,(R Z2740 u55 55),(R Z2740 u55 55)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4150 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1343 28),(R (R (R Z5130 u20 20) u84 84) u100 100),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2167,(R Z5595 u100 100),Z2167,Z2167⟩,⟨(R u57 Z2943 57),Z7122,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z644,Z4364,Z644,Z644⟩,⟨(R Z1578 u63 63),Z5232,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2295,Z5718,Z2295,Z2295⟩,⟨Z3352,Z7393,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3642,Z7828,(R u1 Z39 1)⟩,⟨Z943,Z4938,Z943,Z943⟩,⟨Z1830,Z5366,Z1830,Z1830⟩,⟨(R u121 Z2551 121),Z6587,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z308 7),Z3841,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1172 71),(R (R Z5074 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2018 71),Z5466,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2787 62),Z6893,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z473,(R (R Z4184 u20 20) u84 84),Z473,Z473⟩,⟨(R Z1388 u92 92),(R (R Z5152 u20 20) u84 84),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2200,Z5621,Z2200,Z2200⟩,⟨(R u57 Z3020 57),Z7182,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u80 Z693 80),Z4462,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1606,(R Z5254 u100 100),Z1606,Z1606⟩,⟨(R Z2344 u125 125),Z5759,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3413,Z7575,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z87,Z3696,Z87,Z87⟩,⟨Z1054,Z4962,Z1054,Z1054⟩,⟨Z1903,Z5387,Z1903,Z1903⟩,⟨Z2629,Z6752,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z328 71),Z3879,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1228,(R (R Z5092 u20 20) u84 84),Z1228,Z1228⟩,⟨Z2070,Z5491,Z2070,Z2070⟩,⟨(R u127 (R u119 Z2856 119) 127),Z6954,(R u127 (R u119 Z2856 119) 127),(R u127 (R u119 Z2856 119) 127)⟩⟩,⟨⟨Z519,Z4264,Z519,Z519⟩,⟨Z1455,(R (R Z5174 u20 20) u84 84),Z1455,Z1455⟩,⟨Z2233,(R Z5654 u100 100),Z2233,Z2233⟩,⟨Z3071,Z7265,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z745 71),Z4554,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1700 65),Z5294,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2402,Z5812,Z2402,Z2402⟩,⟨Z3458,Z7620,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z194,Z3738,Z194,Z194⟩,⟨Z1086,Z4988,Z1086,Z1086⟩,⟨(R Z1948 u46 46),Z5422,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u119 Z2658 119),Z6823,(R u119 Z2658 119),(R u119 Z2658 119)⟩⟩,⟨⟨(R u71 Z364 71),Z4108,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1276 121),(R (R Z5111 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2115 121),Z5547,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z2902 u55 55) u64 64),Z7012,(R (R Z2902 u55 55) u64 64),(R (R Z2902 u55 55) u64 64)⟩⟩,⟨⟨(R u76 Z587 76),Z4320,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u62 Z1504 62),Z5201,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2253,(R Z5682 u100 100),Z2253,Z2253⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7337,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),Z4644,(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨Z1765,Z5327,Z1765,Z1765⟩,⟨(R u127 Z2441 127),Z6077,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3524,Z7680,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3545,Z7707,(R u1 Z7 1)⟩,⟨(R u1 Z823 1),Z4712,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1779,Z5332,Z1779,Z1779⟩,⟨Z2454,Z6095,Z2454,Z2454⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3756,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1101,(R Z4999 u100 100),Z1101,Z1101⟩,⟨Z1956,(R Z5431 u100 100),Z1956,Z1956⟩,⟨Z2672,Z6834,Z2672,Z2672⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4126 u20 20) u84 84),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1288,(R (R Z5117 u20 20) u84 84),Z1288,Z1288⟩,⟨(R u121 Z2125 121),Z5570,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u119 Z2914 119),Z7025,(R u119 Z2914 119),(R u119 Z2914 119)⟩⟩,⟨⟨Z609,Z4332,Z609,Z609⟩,⟨(R u62 Z1515 62),Z5209,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2266 u12 12),(R Z5690 u100 100),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7371,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3596,Z7792,(R u65 Z28 65)⟩,⟨(R u114 Z897 114),(R (R Z4919 u20 20) u84 84),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1819,(R Z5353 u100 100),Z1819,Z1819⟩,⟨(R u57 Z2518 57),Z6469,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z292,Z3826,Z292,Z292⟩,⟨(R u7 Z1137 7),(R (R (R Z5061 u20 20) u84 84) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1981 7),(R Z5452 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u119 Z2749 119),Z6871,(R u119 Z2749 119),(R u119 Z2749 119)⟩⟩,⟨⟨Z440,(R (R Z4160 u20 20) u84 84),Z440,Z440⟩,⟨(R u28 Z1350 28),(R (R (R Z5136 u20 20) u84 84) u100 100),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2180,Z5603,Z2180,Z2180⟩,⟨(R u121 Z2955 121),Z7147,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z651,(R Z4422 u100 100),Z651,Z651⟩,⟨(R u127 Z1583 127),Z5238,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2319 u46 46),Z5734,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3372,Z7518,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3651,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z966 u84 84),Z4943,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1835,Z5373,Z1835,Z1835⟩,⟨(R u114 Z2598 114),Z6673,(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨(R u7 Z316 7),Z3861,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1196,(R (R Z5079 u20 20) u84 84),Z1196,Z1196⟩,⟨Z2030,Z5474,Z2030,Z2030⟩,⟨(R u126 Z2807 126),Z6898,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u76 Z481 76),Z4212,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1393,(R (R Z5158 u20 20) u84 84),Z1393,Z1393⟩,⟨Z2212,Z5628,Z2212,Z2212⟩,⟨(R u57 Z3034 57),Z7221,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4484 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5261,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u126 Z2380 126),Z5771,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3427,Z7601,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3713,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1070,Z4969,Z1070,Z1070⟩,⟨Z1920,Z5394,Z1920,Z1920⟩,⟨(R Z2638 u55 55),Z6760,(R Z2638 u55 55),(R Z2638 u55 55)⟩⟩,⟨⟨(R u71 Z333 71),Z4056,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1233 u84 84),(R (R Z5098 u20 20) u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2079 u100 100),Z5506,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u119 Z2863 119),Z6974,(R u119 Z2863 119),(R u119 Z2863 119)⟩⟩,⟨⟨(R u76 Z529 76),Z4274,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1470,(R (R Z5185 u20 20) u84 84),Z1470,Z1470⟩,⟨Z2238,(R Z5664 u100 100),Z2238,Z2238⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7278,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),Z4584,(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1712,Z5310,Z1712,Z1712⟩,⟨Z2412,Z5830,Z2412,Z2412⟩,⟨Z3495,Z7639,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3566,Z7718,(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R (R Z4905 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1789,Z5338,Z1789,Z1789⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6219,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z247,Z3761,Z247,Z247⟩,⟨Z1114,Z5019,Z1114,Z1114⟩,⟨Z1963,Z5435,Z1963,Z1963⟩,⟨(R u114 Z2693 114),Z6851,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4134 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1313,(R (R Z5122 u20 20) u84 84),Z1313,Z1313⟩,⟨Z2136,(R Z5587 u100 100),Z2136,Z2136⟩,⟨(R u57 Z2933 57),Z7041,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z624,Z4340,Z624,Z624⟩,⟨(R u62 Z1520 62),Z5213,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u76 Z2272 76),(R Z5702 u100 100),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3321,Z7379,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3610,Z7808,(R u65 Z32 65)⟩,⟨(R u114 Z909 114),Z4924,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1823,(R Z5358 u100 100),Z1823,Z1823⟩,⟨(R u121 (R u114 Z2538 114) 121),Z6513,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩⟩,⟨⟨Z296,Z3830,Z296,Z296⟩,⟨(R u71 Z1158 71),(R (R Z5065 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1992 7),Z5457,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2764,Z6884,Z2764,Z2764⟩⟩,⟨⟨Z460,(R (R Z4172 u20 20) u84 84),Z460,Z460⟩,⟨Z1359,(R (R Z5143 u20 20) u84 84),Z1359,Z1359⟩,⟨(R Z2187 u122 122),Z5608,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u121 Z2962 121),Z7158,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z676 u16 16) u46 46),Z4438,(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨Z1591,Z5243,Z1591,Z1591⟩,⟨Z2326,Z5747,Z2326,Z2326⟩,⟨Z3382,Z7552,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3672,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,Z4950,Z1023,Z1023⟩,⟨Z1839,Z5378,Z1839,Z1839⟩,⟨(R (R u114 Z2607 114) u122 122),Z6695,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩⟩,⟨⟨(R u71 Z320 71),Z3868,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1207 u20 20),(R (R Z5084 u20 20) u84 84),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2044,Z5479,Z2044,Z2044⟩,⟨(R u126 (R u114 Z2815 114) 126),Z6909,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨Z486,Z4228,Z486,Z486⟩,⟨(R u28 Z1407 28),(R (R Z5163 u20 20) u84 84),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2222,Z5635,Z2222,Z2222⟩,⟨(R u121 Z3048 121),Z7234,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z725 7),Z4516,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1674 1),Z5270,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 Z2388 126),Z5784,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3443,Z7608,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z141,Z3719,Z141,Z141⟩,⟨Z1076,(R Z4979 u100 100),Z1076,Z1076⟩,⟨Z1924,Z5401,Z1924,Z1924⟩,⟨Z2647,Z6775,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z338 7),(R Z4076 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1242 57),(R (R (R Z5103 u20 20) u84 84) u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2083,Z5514,Z2083,Z2083⟩,⟨(R u127 (R u119 Z2869 119) 127),Z6985,(R u127 (R u119 Z2869 119) 127),(R u127 (R u119 Z2869 119) 127)⟩⟩,⟨⟨(R u76 Z574 76),Z4294,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1487,Z5194,Z1487,Z1487⟩,⟨Z2242,(R Z5670 u100 100),Z2242,Z2242⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7288,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),Z4608,(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R u114 Z1744 114),Z5317,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2429,Z5848,Z2429,Z2429⟩,⟨Z3503,Z7667,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3581,Z7728,(R u65 Z19 65)⟩,⟨(R u65 Z853 65),(R (R (R Z4909 u20 20) u84 84) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1803,Z5343,Z1803,Z1803⟩,⟨(R u80 Z2487 80),Z6281,(R u80 Z2487 80),(R u80 Z2487 80)⟩⟩,⟨⟨Z270,Z3784,Z270,Z270⟩,⟨(R Z1123 u94 94),Z5040,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1969,Z5440,Z1969,Z1969⟩,⟨Z2719,Z6859,Z2719,Z2719⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4142 u20 20) u84 84) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R (R Z5127 u20 20) u84 84) u100 100),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R Z2161 u46 46),(R Z5591 u100 100),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2939 57),Z7089,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z631,Z4356,Z631,Z631⟩,⟨Z1565,Z5219,Z1565,Z1565⟩,⟨(R u76 Z2284 76),Z5710,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3335,Z7386,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3619,Z7823,(R u1 Z36 1)⟩,⟨(R Z938 u20 20),Z4934,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1827,Z5363,Z1827,Z1827⟩,⟨(R u121 Z2547 121),Z6575,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3837,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1167 71),(R (R Z5070 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2012 71),Z5462,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z2780 62),Z6889,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u76 Z469 76),(R (R Z4179 u20 20) u84 84),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1384,(R (R Z5148 u20 20) u84 84),Z1384,Z1384⟩,⟨Z2194,Z5615,Z2194,Z2194⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7174,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z685,Z4454,Z685,Z685⟩,⟨(R u127 Z1597 127),(R Z5248 u100 100),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2334,Z5754,Z2334,Z2334⟩,⟨Z3388,Z7562,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3679,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1047,Z4955,Z1047,Z1047⟩,⟨Z1898,Z5383,Z1898,Z1898⟩,⟨(R (R u114 Z2612 114) u122 122),Z6741,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩⟩,⟨⟨(R u71 Z325 71),Z3876,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1222,(R (R Z5089 u20 20) u84 84),Z1222,Z1222⟩,⟨Z2055,Z5485,Z2055,Z2055⟩,⟨(R u127 (R u119 Z2853 119) 127),Z6923,(R u127 (R u119 Z2853 119) 127),(R u127 (R u119 Z2853 119) 127)⟩⟩,⟨⟨(R Z515 u12 12),Z4254,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u28 (R (R Z1420 u12 12) u20 20) 28),(R (R Z5169 u20 20) u84 84),(R u28 (R (R Z1420 u12 12) u20 20) 28),(R u28 (R (R Z1420 u12 12) u20 20) 28)⟩,⟨Z2228,Z5648,Z2228,Z2228⟩,⟨(R u121 Z3058 121),Z7259,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4540,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u65 Z1694 65),Z5283,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2394 126),Z5799,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3452,Z7615,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3733,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1080,Z4984,Z1080,Z1080⟩,⟨Z1934,Z5415,Z1934,Z1934⟩,⟨Z2655,Z6812,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z361 71),Z4092,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1270 121),(R (R Z5107 u20 20) u84 84),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2095 57),(R Z5530 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2897,Z7003,Z2897,Z2897⟩⟩,⟨⟨(R u76 Z581 76),Z4308,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5198,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2247,(R Z5677 u100 100),Z2247,Z2247⟩,⟨(R u62 Z3192 62),Z7327,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u80 Z800 80),Z4624,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u114 Z1757 114),Z5322,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u127 Z2437 127),Z6031,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3519,Z7675,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,Z7777,(R u65 Z23 65)⟩,⟨Z864,(R (R Z4913 u20 20) u84 84),Z864,Z864⟩,⟨(R Z1814 u100 100),Z5348,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u80 Z2495 80),Z6387,(R u80 Z2495 80),(R u80 Z2495 80)⟩⟩,⟨⟨Z288,Z3803,Z288,Z288⟩,⟨(R Z1128 u94 94),(R (R Z5057 u20 20) u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1974,(R Z5446 u100 100),Z1974,Z1974⟩,⟨(R Z2741 u55 55),Z6865,(R Z2741 u55 55),(R Z2741 u55 55)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4152 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1344 28),(R (R (R Z5131 u20 20) u84 84) u100 100),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2171,(R Z5596 u100 100),Z2171,Z2171⟩,⟨(R u57 Z2945 57),Z7123,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z646,Z4370,Z646,Z646⟩,⟨(R Z1579 u63 63),Z5233,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2310,Z5723,Z2310,Z2310⟩,⟨Z3353,Z7495,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3644,Z7834,(R u1 Z40 1)⟩,⟨Z954,Z4939,Z954,Z954⟩,⟨Z1831,Z5368,Z1831,Z1831⟩,⟨(R u114 Z2589 114),Z6635,(R u114 Z2589 114),(R u114 Z2589 114)⟩⟩,⟨⟨(R u7 Z309 7),Z3854,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R (R Z5075 u20 20) u84 84),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R u119 (R u71 Z2019 71) 119),Z5468,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R u62 Z2792 62),Z6894,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z476,Z4196,Z476,Z476⟩,⟨(R Z1389 u92 92),(R (R Z5153 u20 20) u84 84),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2202,Z5622,Z2202,Z2202⟩,⟨(R u57 Z3021 57),Z7183,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z696,(R Z4474 u100 100),Z696,Z696⟩,⟨(R u28 Z1611 28),(R Z5255 u100 100),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R Z2345 u125 125),Z5764,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3415,Z7582,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3707,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1056,Z4963,Z1056,Z1056⟩,⟨Z1905,Z5388,Z1905,Z1905⟩,⟨Z2633,Z6756,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z329 71),Z3881,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1229 u84 84),(R (R Z5093 u20 20) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2072,Z5492,Z2072,Z2072⟩,⟨(R u119 Z2858 119),Z6955,(R u119 Z2858 119),(R u119 Z2858 119)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4266 u100 100),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1458,(R (R Z5175 u20 20) u84 84),Z1458,Z1458⟩,⟨Z2234,(R Z5655 u100 100),Z2234,Z2234⟩,⟨(R u28 Z3091 28),Z7266,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u71 Z746 71),Z4556,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1701 65),Z5295,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2403,Z5814,Z2403,Z2403⟩,⟨Z3465,Z7621,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3739,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,Z4989,Z1088,Z1088⟩,⟨(R Z1949 u46 46),Z5423,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2659,Z6824,Z2659,Z2659⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4112,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u121 Z1277 121),(R (R Z5112 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2117 121),Z5549,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2904 u64 64),Z7016,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R Z4322 u100 100),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u62 Z1507 62),Z5204,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2254,(R Z5683 u100 100),Z2254,Z2254⟩,⟨(R u127 (R u119 Z3254 119) 127),Z7339,(R u127 (R u119 Z3254 119) 127),(R u127 (R u119 Z3254 119) 127)⟩⟩,⟨⟨(R u80 Z808 80),Z4656,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1771,(R Z5328 u100 100),Z1771,Z1771⟩,⟨(R u127 Z2443 127),Z6079,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3527,Z7683,Z3527,Z3527⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35505 ok35505)
