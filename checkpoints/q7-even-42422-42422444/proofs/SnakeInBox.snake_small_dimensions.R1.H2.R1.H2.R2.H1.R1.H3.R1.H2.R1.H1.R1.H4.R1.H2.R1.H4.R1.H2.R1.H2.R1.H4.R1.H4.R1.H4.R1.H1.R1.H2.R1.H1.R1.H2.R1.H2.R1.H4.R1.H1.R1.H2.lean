import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s10065 : Store4 := (node (node (node (node (node (lf 286725) (lf 132505178579089) (lf 819272) (lf 286725)) (node (lf 10805715081) (lf 195719848542276) (lf 126451891093588) (lf 10805715081)) (node (lf 6862972516324592599178) (lf 8523817079) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13624729795) (lf 16107233392) (lf 13624729795) (lf 13624729795))) (node (node (lf 7158066364012550996100) (lf 48934106603593) (lf 17046683732) (lf 7158066364012550996100)) (node (lf 10671595675) (lf 66528037642343) (lf 118757188632596) (lf 10671595675)) (node (lf 91882494649641645491159056) (lf 3178761) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 48933166964805) (lf 10469802012) (lf 48933166964805) (lf 48933166964805))) (node (node (lf 1630343) (lf 794709) (lf 85769960718364) (lf 1630343)) (node (lf 106113677910173) (lf 130857655943338) (lf 7231790286609372577804) (lf 106113677910173)) (node (lf 169328347856916) (lf 3424613) (lf 169328347856916) (lf 169328347856916)) (node (lf 15772278987) (lf 139649252048936) (lf 15772278987) (lf 15772278987))) (node (node (lf 7526974222789667537028) (lf 14967038111) (lf 105558754000960) (lf 7526974222789667537028)) (node (lf 10846892702916925472774) (lf 131407411994799) (lf 8560262135479863541828) (lf 10846892702916925472774)) (node (lf 12953575599) (lf 3416479) (lf 12953575599) (lf 12953575599)) (node (lf 16040730831) (lf 12483231802) (lf 16040730831) (lf 16040730831)))) (node (node (node (lf 1138821) (lf 1080987069898670224) (lf 13690896460) (lf 1138821)) (node (lf 14027071633) (lf 61029808136231) (lf 1035945570093285462) (lf 14027071633)) (node (lf 8633913991695749628042) (lf 8523800663) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 55531042054213) (lf 17046790270) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 1155205) (lf 53332287332425) (lf 15033204832) (lf 1155205)) (node (lf 87971467575436) (lf 66527500738633) (lf 7231790284410349322248) (lf 87971467575436)) (node (lf 132503030849705) (lf 3244301) (lf 132503030849705) (lf 132503030849705)) (node (lf 48933166964745) (lf 10469965852) (lf 48933166964745) (lf 48933166964745))) (node (node (lf 79174032212100) (lf 696349) (lf 1008898681950863400) (lf 79174032212100)) (node (lf 123705863938193) (lf 69826572574823) (lf 7305793440084505690132) (lf 123705863938193)) (node (lf 4362510377) (lf 3391851) (lf 4362510377) (lf 4362510377)) (node (lf 44535388921925) (lf 12885426228) (lf 44535388921925) (lf 44535388921925))) (node (node (lf 1187979) (lf 123710025179345) (lf 8053751880) (lf 1187979)) (node (lf 11745435815) (lf 9372026984762365821102) (lf 11745435815) (lf 11745435815)) (node (lf 12819325087) (lf 10470088732) (lf 12819325087) (lf 12819325087)) (node (lf 16040714439) (lf 117660629778496) (lf 16040714439) (lf 16040714439)))) (node (node (node (lf 1204359) (lf 48934106488855) (lf 139651667968076) (lf 1204359)) (node (lf 10403111059) (lf 130857454854310) (lf 81372987424776) (lf 10403111059)) (node (lf 3288719399) (lf 1720444884563640414) (lf 3288719399) (lf 3288719399)) (node (lf 13691822212) (lf 112159514787912) (lf 13691822212) (lf 13691822212))) (node (node (lf 1613957) (lf 15034163414) (lf 15435874404) (lf 1613957)) (node (lf 10805829783) (lf 16108036326) (lf 7305793433487435923464) (lf 10805829783)) (node (lf 132503030833321) (lf 3309863) (lf 132503030833321) (lf 132503030833321)) (node (lf 48933703852041) (lf 11274879016) (lf 48933703852041) (lf 48933703852041))) (node (node (lf 1269899) (lf 15101321423) (lf 1008918473160097844) (lf 1269899)) (node (lf 2886000675) (lf 132507192090799) (lf 8191246162823429537812) (lf 2886000675)) (node (lf 12752216234) (lf 3482023) (lf 12752216234) (lf 12752216234)) (node (lf 114362968260804) (lf 14362001460) (lf 114362968260804) (lf 114362968260804))) (node (node (lf 1695883) (lf 123709957996704) (lf 1035940071327039564) (lf 1695883)) (node (lf 15637749927) (lf 1657386792259289136) (lf 15637749927) (lf 15637749927)) (node (lf 9371810785588751483038) (lf 12886007872) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 62127843418185) (lf 128655746220096) (lf 62127843418185) (lf 62127843418185)))) (node (node (node (lf 1597579) (lf 118761685827734) (lf 15435874388) (lf 1597579)) (node (lf 10470203524) (lf 1908841) (lf 93468420816916) (lf 10470203524)) (node (lf 16040452267) (lf 17114579134) (lf 16040452267) (lf 16040452267)) (node (lf 127008023109831) (lf 105563585773596) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 581639) (lf 1818826) (lf 15704457322) (lf 581639)) (node (lf 12819095707) (lf 1630363545429098538) (lf 7969885227341442498568) (lf 12819095707)) (node (lf 132504104607913) (lf 3162439) (lf 132504104607913) (lf 132504104607913)) (node (lf 13758980291) (lf 126455112319016) (lf 13758980291) (lf 13758980291))) (node (node (lf 112710479126669) (lf 140202833862871) (lf 1144031961552699444) (lf 112710479126669)) (node (lf 11544101026) (lf 140203907735759) (lf 8191327237512327004198) (lf 11544101026)) (node (lf 69823350956091) (lf 3408249) (lf 69823350956091) (lf 69823350956091)) (node (lf 5436465223) (lf 15704342580) (lf 5436465223) (lf 5436465223))) (node (node (lf 7600842271574581133446) (lf 7181492323) (lf 1008923970718318676) (lf 7600842271574581133446)) (node (lf 1044931881915957384) (lf 1085498367650955440) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 12953567392) (lf 1138772) (lf 12953567392) (lf 12953567392)) (node (lf 132505178595533) (lf 13690830920) (lf 132505178595533) (lf 132505178595533))))) (node (node (node (node (lf 548869) (lf 132506252353681) (lf 15435874376) (lf 548869)) (node (lf 11879456905) (lf 195720049893444) (lf 128650914381908) (lf 11879456905)) (node (lf 8633859947400709554314) (lf 8121147495) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 111063963566275) (lf 1106040) (lf 111063963566275) (lf 111063963566275))) (node (node (lf 872488965) (lf 66526426882133) (lf 123159664394326) (lf 872488965)) (node (lf 12550643867) (lf 66527500755017) (lf 127553281785876) (lf 12550643867)) (node (lf 97318524526761) (lf 3227913) (lf 97318524526761) (lf 97318524526761)) (node (lf 40136939708425) (lf 126454307012636) (lf 40136939708425) (lf 40136939708425))) (node (node (lf 9740061023700435124228) (lf 794701) (lf 1008892086491807772) (lf 9740061023700435124228)) (node (lf 123705863954589) (lf 15772237994) (lf 7453151215494289850380) (lf 123705863954589)) (node (lf 1556646) (lf 3457381) (lf 1556646) (lf 1556646)) (node (lf 15772246211) (lf 11543150636) (lf 15772246211) (lf 15772246211))) (node (node (lf 253969) (lf 140202699579599) (lf 963875879145603136) (lf 253969)) (node (lf 88859811084653856798556166) (lf 140203773452495) (lf 7969930297422576746566) (lf 88859811084653856798556166)) (node (lf 12953575583) (lf 3359103) (lf 12953575583) (lf 12953575583)) (node (lf 13893198023) (lf 12885491776) (lf 13893198023) (lf 13893198023)))) (node (node (node (lf 1204357) (lf 1080987069898653840) (lf 123158993305676) (lf 1204357)) (node (lf 14027202705) (lf 108203214782563847118798918) (lf 1053965466160939104) (lf 14027202705)) (node (lf 1417261) (lf 7986798679) (lf 1417261) (lf 1417261)) (node (lf 55531042086981) (lf 92368305291304) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 13221601413) (lf 66526963769429) (lf 131956428636256) (lf 13221601413)) (node (lf 86321998758028) (lf 66527500738601) (lf 7305577260705321746440) (lf 86321998758028)) (node (lf 132504104607919) (lf 3277079) (lf 132504104607919) (lf 132504104607919)) (node (lf 48933703852101) (lf 139648446742556) (lf 48933703852101) (lf 48933703852101))) (node (node (lf 756683911430455428) (lf 630813) (lf 864793387331960884) (lf 756683911430455428)) (node (lf 123708011454621) (lf 69826438324327) (lf 7453367392674450538516) (lf 123708011454621)) (node (lf 8120705077) (lf 3441003) (lf 8120705077) (lf 8120705077)) (node (lf 44535388921869) (lf 589876) (lf 44535388921869) (lf 44535388921869))) (node (node (lf 1187975) (lf 123709622460577) (lf 1008923970718318664) (lf 1187975)) (node (lf 15503532199) (lf 9372026984762097385646) (lf 15503532199) (lf 15503532199)) (node (lf 17114325179) (lf 10470121500) (lf 17114325179) (lf 17114325179)) (node (lf 16040845519) (lf 123158187999296) (lf 16040845519) (lf 16040845519)))) (node (node (node (lf 1335431) (lf 122610110881943) (lf 14362001492) (lf 1335431)) (node (lf 46732801187861) (lf 127558852591782) (lf 127552476479496) (lf 46732801187861)) (node (lf 12819243183) (lf 1720444884563640382) (lf 12819243183) (lf 12819243183)) (node (lf 56630687899719) (lf 112159514853452) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 73735) (lf 1777878) (lf 16107044964) (lf 73735)) (node (lf 12819112095) (lf 15638249640) (lf 7674728314962298044424) (lf 12819112095)) (node (lf 106114751766673) (lf 3178801) (lf 106114751766673) (lf 106114751766673)) (node (lf 1663051) (lf 11274977320) (lf 1663051) (lf 1663051))) (node (node (lf 1400971) (lf 17114603743) (lf 123151745450036) (lf 1400971)) (node (lf 1400995) (lf 140203907735783) (lf 7674755343157132083220) (lf 1400995)) (node (lf 12752216218) (lf 3359091) (lf 12752216218) (lf 12752216218)) (node (lf 114362968260748) (lf 15033172020) (lf 114362968260748) (lf 114362968260748))) (node (node (lf 1302663) (lf 123709555343520) (lf 112158239785036) (lf 1302663)) (node (lf 11879653513) (lf 132507124957392) (lf 11879653513) (lf 11879653513)) (node (lf 1581121) (lf 12886040640) (lf 1581121) (lf 1581121)) (node (lf 62128917192781) (lf 131954281152576) (lf 62128917192781) (lf 62128917192781)))) (node (node (node (lf 1335443) (lf 122060220711062) (lf 15704342612) (lf 1335443)) (node (lf 1252017190627065862) (lf 62129454243941) (lf 96766955749396) (lf 1252017190627065862)) (node (lf 16040583343) (lf 3187075) (lf 16040583343) (lf 16040583343)) (node (lf 963883583311200390) (lf 112160655638556) (lf 963883583311200390) (lf 963883583311200390))) (node (node (lf 1122439) (lf 1818778) (lf 16107110512) (lf 1122439)) (node (lf 14966579355) (lf 1630361895557480490) (lf 8191246156226359771144) (lf 14966579355)) (node (lf 132503030800529) (lf 3293511) (lf 132503030800529) (lf 132503030800529)) (node (lf 129206375243971) (lf 128654135607336) (lf 129206375243971) (lf 129206375243971))) (node (node (lf 112711552868493) (lf 140202833862863) (lf 123153356161076) (lf 112711552868493)) (node (lf 11275616388) (lf 140203907735727) (lf 7674737355146901635140) (lf 11275616388)) (node (lf 12953575611) (lf 3449251) (lf 12953575611) (lf 12953575611)) (node (lf 14027448523) (lf 16107044916) (lf 14027448523) (lf 14027448523))) (node (node (lf 1140957193) (lf 1603338648727339076) (lf 117655797940308) (lf 1140957193)) (node (lf 58827831877675) (lf 132506722107568) (lf 58827831877675) (lf 58827831877675)) (node (lf 12953452704) (lf 14362402902) (lf 12953452704) (lf 12953452704)) (node (lf 132506252353743) (lf 688200) (lf 132506252353743) (lf 132506252353743))))) (node (node (node (node (lf 548899) (lf 1080987069898670284) (lf 16107044936) (lf 548899)) (node (lf 14026940553) (lf 1892455) (lf 139646433427540) (lf 14026940553)) (node (lf 8633913991695816810634) (lf 8121147479) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1613893) (lf 1138808) (lf 1613893) (lf 1613893))) (node (node (lf 1409359877) (lf 66526963769431) (lf 126458199326806) (lf 1409359877)) (node (lf 12550660251) (lf 66528037642341) (lf 118760409858116) (lf 12550660251)) (node (lf 106114751783085) (lf 3260681) (lf 106114751783085) (lf 106114751783085)) (node (lf 48933703852103) (lf 128653330300956) (lf 48933703852103) (lf 48933703852103))) (node (node (lf 9740205138888510980100) (lf 794653) (lf 918826688598081576) (lf 9740205138888510980100)) (node (lf 123708011454623) (lf 1957999) (lf 7674512144379207122956) (lf 123708011454623)) (node (lf 1360022) (lf 3359079) (lf 1360022) (lf 1360022)) (node (lf 8634004080183119200394) (lf 105564659515436) (lf 8634004080183119200394) (lf 8634004080183119200394))) (node (node (lf 385041) (lf 140202699579551) (lf 9371909865326282195008) (lf 385041)) (node (lf 10847144907794660253702) (lf 140203773452463) (lf 8191327255104513048646) (lf 10847144907794660253702)) (node (lf 17114341567) (lf 3383707) (lf 17114341567) (lf 17114341567)) (node (lf 16040714443) (lf 112163071557696) (lf 16040714443) (lf 16040714443)))) (node (node (node (lf 1335429) (lf 5839167571) (lf 131955086458956) (lf 1335429)) (node (lf 1543675923) (lf 131407277777095) (lf 1144037459111116896) (lf 1543675923)) (node (lf 11879686285) (lf 1693419988264484952) (lf 11879686285) (lf 11879686285)) (node (lf 13691822274) (lf 864783496760524840) (lf 13691822274) (lf 13691822274))) (node (node (lf 1220741) (lf 66526426865737) (lf 15033368672) (lf 1220741)) (node (lf 87971467526284) (lf 66528037642313) (lf 7674512142180183867400) (lf 87971467526284)) (node (lf 106114751766697) (lf 3293463) (lf 106114751766697) (lf 106114751766697)) (node (lf 44535120437257) (lf 11274715176) (lf 44535120437257) (lf 44535120437257))) (node (node (lf 106507) (lf 69825498701911) (lf 123151745351732) (lf 106507)) (node (lf 123708011454609) (lf 132507192090855) (lf 7674728321559367811092) (lf 123708011454609)) (node (lf 8120606761) (lf 3285391) (lf 8120606761) (lf 8120606761)) (node (lf 42336231399437) (lf 13690830900) (lf 42336231399437) (lf 42336231399437))) (node (node (lf 1433745) (lf 123709958062288) (lf 117655797940296) (lf 1433745)) (node (lf 26940786663433) (lf 1974385) (lf 26940786663433) (lf 26940786663433)) (node (lf 17114325167) (lf 1105972) (lf 17114325167) (lf 17114325167)) (node (lf 1712209) (lf 12885721152) (lf 1712209) (lf 1712209)))) (node (node (node (lf 1597575) (lf 122060287959238) (lf 15033172052) (lf 1597575)) (node (lf 10470203538) (lf 1071984270166769830) (lf 127552744914956) (lf 10470203538)) (node (lf 16040468655) (lf 17114710238) (lf 16040468655) (lf 16040468655)) (node (lf 98531217785703672605851654) (lf 1080976070084001868) (lf 98531217785703672605851654) (lf 98531217785703672605851654))) (node (node (lf 188423) (lf 15034163414) (lf 983140) (lf 188423)) (node (lf 14966595743) (lf 16108036264) (lf 7969876220142187741192) (lf 14966595743)) (node (lf 132504104607917) (lf 3375413) (lf 132504104607917) (lf 132504104607917)) (node (lf 13893214411) (lf 123156577386536) (lf 13893214411) (lf 13893214411))) (node (node (lf 1663115) (lf 15101321375) (lf 126450682986548) (lf 1663115)) (node (lf 11611218083) (lf 132507192058063) (lf 8191327227616722354196) (lf 11611218083)) (node (lf 12550750362) (lf 3252619) (lf 12550750362) (lf 12550750362)) (node (lf 112713499443340) (lf 819252) (lf 112713499443340) (lf 112713499443340))) (node (node (lf 1695879) (lf 6913040483) (lf 8486511192379956658252) (lf 1695879)) (node (lf 15637815465) (lf 132507124957360) (lf 15637815465) (lf 15637815465)) (node (lf 106115624206496) (lf 1105992) (lf 106115624206496) (lf 106115624206496)) (node (lf 62128917192777) (lf 12885884992) (lf 62128917192777) (lf 62128917192777)))) (node (node (node (lf 1597587) (lf 1777753) (lf 16107044948) (lf 1597587)) (node (lf 14429642899) (lf 66527500755045) (lf 108861583835156) (lf 14429642899)) (node (lf 1450033) (lf 3318163) (lf 1450033) (lf 1450033)) (node (lf 1035941177349128326) (lf 10469670940) (lf 1035941177349128326) (lf 1035941177349128326))) (node (node (lf 1237127) (lf 14899822746) (lf 17046683768) (lf 1237127)) (node (lf 12819095703) (lf 15973834954) (lf 7969930263337716285448) (lf 12819095703)) (node (lf 132504104607889) (lf 3375461) (lf 132504104607889) (lf 132504104607889)) (node (lf 15772262603) (lf 131952670539816) (lf 15772262603) (lf 15772262603))) (node (node (lf 112711552966797) (lf 140202833862815) (lf 1144037459110920244) (lf 112711552966797)) (node (lf 11544051844) (lf 140203773485287) (lf 7969885260326791331908) (lf 11544051844)) (node (lf 106115691405487) (lf 3473785) (lf 106115691405487) (lf 106115691405487)) (node (lf 14027448519) (lf 983092) (lf 14027448519) (lf 14027448519))) (node (node (lf 3288473609) (lf 195720049893474) (lf 1035951066443415636) (lf 3288473609)) (node (lf 129204361732267) (lf 811059) (lf 129204361732267) (lf 129204361732267)) (node (lf 13356277955) (lf 15033491552) (lf 13356277955) (lf 13356277955)) (node (lf 132506252353741) (lf 14362001480) (lf 132506252353741) (lf 132506252353741))))) (node (node (node (node (lf 1106053) (lf 1080978823360118928) (lf 983112) (lf 1106053)) (node (lf 11879587985) (lf 57731273252903) (lf 1008923972329013334) (lf 11879587985)) (node (lf 8633913990596238000266) (lf 8523800679) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 55530505183301) (lf 17046757502) (lf 55530505183301) (lf 55530505183301))) (node (node (lf 1122437) (lf 66526426882121) (lf 14362280022) (lf 1122437)) (node (lf 6862900449933387776138) (lf 62129454227529) (lf 127557845188696) (lf 6862900449933387776138)) (node (lf 106114751783081) (lf 3293449) (lf 106114751783081) (lf 106114751783081)) (node (lf 44535120453641) (lf 131951865233436) (lf 44535120453641) (lf 44535120453641))) (node (node (lf 79791760605864921497911300) (lf 696397) (lf 8265060171711282511912) (lf 79791760605864921497911300)) (node (lf 106113677893777) (lf 69826572574827) (lf 8191029990041315360788) (lf 106113677893777)) (node (lf 12752044182) (lf 3408231) (lf 12752044182) (lf 12752044182)) (node (lf 1679437) (lf 12482723892) (lf 1679437) (lf 1679437))) (node (node (lf 385055) (lf 9371954918370892693662) (lf 123151745450056) (lf 385055)) (node (lf 11342766243) (lf 8855513644349823500462) (lf 11342766243) (lf 11342766243)) (node (lf 12819325103) (lf 3408255) (lf 12819325103) (lf 12819325103)) (node (lf 14966972615) (lf 12885590080) (lf 14966972615) (lf 14966972615)))) (node (node (node (lf 1597573) (lf 5704818709) (lf 13691191372) (lf 1597573)) (node (lf 10403094675) (lf 130857454854342) (lf 1144040757646000230) (lf 10403094675)) (node (lf 96768634470540) (lf 2089087) (lf 96768634470540) (lf 96768634470540)) (node (lf 13222035588) (lf 105562444922932) (lf 13222035588) (lf 13222035588))) (node (node (lf 13221666949) (lf 66526963769417) (lf 139653010145376) (lf 13221666949)) (node (lf 10805829787) (lf 132506789404841) (lf 8191029983444245594120) (lf 10805829787)) (node (lf 97318390276241) (lf 3162407) (lf 97318390276241) (lf 97318390276241)) (node (lf 48933166948361) (lf 105564391079976) (lf 48933166948361) (lf 48933166948361))) (node (node (lf 1155211) (lf 15101321431) (lf 112155823800372) (lf 1155211)) (node (lf 1008894837821505680) (lf 132507192090831) (lf 7674737328758622568468) (lf 1008894837821505680)) (node (lf 8120705065) (lf 3457393) (lf 8120705065) (lf 8120705065)) (node (lf 44535388872717) (lf 688180) (lf 44535388872717) (lf 44535388872717))) (node (node (lf 1695889) (lf 123709958062240) (lf 123153356161096) (lf 1695889)) (node (lf 2751782921) (lf 1657386792662138928) (lf 2751782921) (lf 2751782921)) (node (lf 17114325151) (lf 1138740) (lf 17114325151) (lf 17114325151)) (node (lf 53331750395977) (lf 126456722931776) (lf 53331750395977) (lf 53331750395977)))) (node (node (node (lf 1335435) (lf 122060287959190) (lf 819284) (lf 1335435)) (node (lf 10000416900) (lf 130857387475110) (lf 91269397528596) (lf 10000416900)) (node (lf 12819226795) (lf 17114710206) (lf 12819226795) (lf 12819226795)) (node (lf 127008023044291) (lf 10469408796) (lf 127008023044291) (lf 127008023044291))) (node (node (lf 319495) (lf 1835225) (lf 15436021862) (lf 319495)) (node (lf 10671579287) (lf 1630363545429098570) (lf 7674737322161552801800) (lf 10671579287)) (node (lf 106114751733905) (lf 3391797) (lf 106114751733905) (lf 106114751733905)) (node (lf 129206509478091) (lf 11275108392) (lf 129206509478091) (lf 129206509478091))) (node (node (lf 81000834017446539126980612) (lf 123710025162959) (lf 139646433132596) (lf 81000834017446539126980612)) (node (lf 11611218053) (lf 132507192058031) (lf 8191327228716233981974) (lf 11611218053)) (node (lf 1564735) (lf 3375481) (lf 1564735) (lf 1564735)) (node (lf 114362968211596) (lf 15435874356) (lf 114362968211596) (lf 114362968211596))) (node (node (lf 1695919) (lf 7181475939) (lf 1008918474770874444) (lf 1695919)) (node (lf 15637749897) (lf 132507124760752) (lf 15637749897) (lf 15637749897)) (node (lf 12953567408) (lf 1106004) (lf 12953567408) (lf 12953567408)) (node (lf 123709085573325) (lf 139650862661696) (lf 123709085573325) (lf 123709085573325)))) (node (node (node (lf 1597603) (lf 53332287348821) (lf 983124) (lf 1597603)) (node (lf 963857191810515078) (lf 57731273498697) (lf 114359142055956) (lf 963857191810515078)) (node (lf 62126769446957) (lf 3482023) (lf 62126769446957) (lf 62126769446957)) (node (lf 44535120453701) (lf 123155772080156) (lf 44535120453701) (lf 44535120453701))) (node (node (lf 1368199) (lf 1654938) (lf 918820093944234012) (lf 1368199)) (node (lf 14966841503) (lf 15973834922) (lf 8191327221019652587528) (lf 14966841503)) (node (lf 3959857203) (lf 3391845) (lf 3959857203) (lf 3959857203)) (node (lf 13893198019) (lf 11275272232) (lf 13893198019) (lf 13893198019))) (node (node (lf 6346382602072256233604) (lf 14967038159) (lf 1008908579166224442) (lf 6346382602072256233604)) (node (lf 11544100996) (lf 131407411994831) (lf 7969930296323065118788) (lf 11544100996)) (node (lf 106115691405471) (lf 3187075) (lf 106115691405471) (lf 106115691405471)) (node (lf 14966989007) (lf 17046683700) (lf 14966989007) (lf 14966989007))) (node (node (lf 10805715085) (lf 1603338648727339076) (lf 123153356161108) (lf 10805715085)) (node (lf 129205167038635) (lf 1666396739890462770) (lf 129205167038635) (lf 129205167038635)) (node (lf 13624713411) (lf 15436144742) (lf 13624713411) (lf 13624713411)) (node (lf 123709085556881) (lf 15033172040) (lf 123709085556881) (lf 123709085556881))))))
set_option maxRecDepth 524288 in
private def p10065 : Prog := (q (q (ReplayFast.packedGroup 6 0x5c205bc239047e02dc05d807882bb031c0bd40ad815a02a4047802c805f00bc04b406980d20f24114815c857f0b4415f43c1849e08ea0bfc05502fd077e0ef826682ff05fc010430987be05341e040bd822e042204fc145028602f404f430786120c1a1e4c2290791066e0f3819a8143028411d441389fa108a203c3fb04560ffa1fac35f07e90fde02e81d2875b0fdc21e814b07bd01a61ee806907e905760a783ac82270574089435f86be088c1f442218442107a1b2c22d08250d7e230822708c508862038221084d0d0626a830d02961192183c30709110cf6136827304b60cc219ac277056d0b66163835f09a90a0612783408207028c081420d846609ba0ffc2d9062907de0ff81f700f10776186836306c9050613b820d03ba0cf419a8281041e0502237c24108ad0ae613b82b885df06cc0c281d0823f047c177444f8482090c227446b88a6091c228446788d6119a030c0a300c111ae120824308e5119e23f824708ed0efe115822d07fd0ebe18884068453052c0a683ae829310b42038229083d01a60a483be808b013c02a806900e20112033c46700ce13f420f446788ce11ac237446788f211fc113846688d7088c116846a88df11bc110848689fb089411783fc88470ffc113842289f7056c0a1408385260a440f4808280cb064c03242fd85fa050227cc363061913de0bf832c89eb056c21fc0eb028509e6123843e843f09e4165821e89e7056c264c13902ed110e1208442897f04e417b44af83fa09c2252c1fd05e504a609d812900f1054e15484e680c3056c0a9402980520182247c441049611ca232c30508c90c4e11b821483b7076c189446d83b6067222cc1db04d902e605c8170801f003c06d43e782960f9a164c2ad06190a8616482a106990f8e044820887770794174434981260eaa0c8c2770322139a10dc09d04350cb6018818e864b0624252431383ca0bda143c14d077506460c882ba843f064c14541c589aa0c34182845881e70b1c1a640ef85920c4a04dc2870389023615384e680fb04d40bb4067845208ac10f846c80cb0c1c257403980fa00e2031c29b05fd013601480dc808707ac08c8078806b059418b40258036002c06d400180fa0002001c0ef011a0094001803500ce018c026809a80070094077832d01e60d24192809b00ca010a000c00100050cde0a583c686130c2c1828309091d0c461f1814b07950a361c3834d070507161808337062105f60be81c4832b0a340ca44bb83760af202fc02b00bd12be164828a8957028c0a94015802a001c0c74033837a0af2002c05d03ad00060028001006512a602084a9034e06b426444a9808200ec255819f09510846020803d007612fc2578211097500de01f803d02ca051a001c003006d0e661d4839902960e5a147c2df051d13c60da80b689df094c1ad44ed86d20ddc049836c89d70b4c18a44e986060c32273c18904f709dc13d435b82ca0c620c0c2390302086a059c0b306b51356180830c89a306f40ea435184ee0d4415b44c780ba043a260c05500a60b0a1d2c055009e0064004818f03a90de60278053026a043a18ec04f00a20c721b5c055009e07f40e9436584ee09f211ec05500a2094c11e431d819602a2023c36b06de024c1bc40458412074a011c023008a0c740234313860e0c4a05ac0b300f1021e04380b500f10d860698100850309dc14041cb83960724260435f85de0c7c1ae435b80a6045c03c435782660d5602d810e8303078c0c0435380ba02b2045c17b011609ca17fc27504f9026617f833c812b02640058094830306040cd435184f60646194834a831b06340078190868b06f41934343819605e21a0c0a304750cee09c817a86730cc413842d985b60b6403c8331040609c2198c0c9018601e2173c11b05cd0cae09a817a84bf03fc15f415181fe0542090c13505ed038e096817680ff013c03f80788067038c0908032816f097c11c4091816e02440534327849e08e2016c02d012d06560f4819a82bf096418c40b1807a02c2089c15f00f1022e08980bf01150396167807881a305f40c7405784b20c52026c349064e010a01cc11101a1000e01c8002808f013402b40338066011a021c03300850116019804481c700e40ca4037806e038a04dc03701c900d601a809a86530d6c1a0432186a20d0a0eec36503b90bfe1b2834483bb0d4c17f41c5808207720cec0550389042602981088203014c080410580a60412083c053020d066e020819c80c3013c030405f809e017a04fc03d013d029e02880a6810701040cd40498302020a013c0270091012e013804a816302c403c408b8116077c03c412186720c82068c03301a1015e011805681a303b4090832b01a10c7618e8328865f106c04983a48647078403c431d86aa0c8a18dc0cb02f5000e197833106360c74190833b0006011a1a7c1db00f1000e001819486730d7c19c4349863a0cc2070c0cb04e1037e1b0834881b3036400680de81a30344070431f863e0d3a1a6c30106260cde1ab830c86670d8419b420b84020bda095c13d025601e2102c1bd03a10556102806f0415040e0a9815500a6034c08b810286570cbc1af833281e70d3419540838082078c0cd408189aa131c10884d08093020401d8048809700ec04180f3009507760ee819a86c70d6419fc361067d0d5e1ab836506c5) (q (ReplayFast.packedGroup 6 0x7be20283f903e60ffa08cc119085607c4205408981120caa0dfc1bf008104660f781f50819040608c810081130de4044425984b2107a135c42d083d096612483a88077096401d4265867e037c13d82ef0669098e07582d3055e0a4212fc053009e0dcc0874245848a092420a425d879e08ac1e940b3800a02cc1fb409381261072095c265025508661248218815f02bc08b4115847a04520c3c189030e102212dc22707d103ce11982728137026c079425182b203ca126c42104920eaa111c41704920e820d8c1b10892090c222411584a6096c18a82e502290866123839a82bf057c1738056814b029411f4217889e11aa0b6c2d503320a5202dc05b03a5051e0b68146841f04b418d41ff83fe11d4123847c84170f9c1e741f9818a095413841f782c607da09ac3d702960fba044c2f5026a022403e416f840207e4020404382de010a0ffc241048611c209cc13903fe10c4151840083ff0a7415484028103020416041f7818205e20d8c241048e111a09cc1390361070616682f2836305a415482ab076105a61be83d482cf059c0b48040827306c409c81c083c70f3c11183d082730a6409c80f9004e0cea0e0c3af055206a20d8c1b1054a0aa4202412984b204a20d8c433055a10020d1c2510472118407081bf038211b20cfc2e505c601020cac1fd07ee13dc0024137819a04dc0bd40cb849e085a045c0cb063a022c1b3418b85be0b84020417f85be0a3c0f182bc827b04f4105414785b60c5a099c137024e0102094c129062904be091812f008104ae13180408087097418c403d80f200f2001c003008504a6001825e824b000c0d8408980060222045c0030115045e0018128822b000c19c40e580060392089c003032902d600180b48213000c09240db800604ca067c003022902de00180b68167000c0bf40ab8006044a03fc00303fd01e600181f680eb000c0594073800601fa035c00306610146001812a8083000c03c40218006008201fc18b07f100f6001833c8077000c18c816f03fd00de10782fc806b000c02e8353000a10f402880aa802704241268117062d00460018034800f000c129823d04be0c8a001c00700ea010401e80370006087410c4007870601d401b8307000701d401f803d000e051c0ab800302720104009829705260b1414c828c800701d40018011063608da008c011000600ec039806b04d6033a01dc17b00e9000e01d807506360d6c001403b86ee09241b4401589f20a0a008c01101b6010401d8237002a0dd206dc0db06e9005600a819e81b701d418d84ed002a010401d84a9099e13340d184ac80270e0c1c0838705420dfa003c0070026036a183c37b04460dda03ac07506d90b2607883ca84f305bc164425f863209bc044826c83d307a40f2825e834f0fcc0a583da8087014c0214001834e0002125c24b08110886247824904f1024e1d3809307b5017e0e9805f03a1084e19b83e083730b8415e41b181aa035c01041af883e0ea404983dc835b07f417d41ab8426024411d41a987aa052c1f6408981120e8a053c1b9014d05c61878170834b0c1c1c241a1866608820bec04902fa074a0cfc1ab033e06a40d281a1096506ae0d681b1035e06ac25b41b189b606c425841ad835a13721dfc1ed05e1057609b815c8117022c1a142e983d60ba21d1c1e10169098619f8282835b06b4271402b831a00ac0c740a184c202821b2c2c3057a046417543338666089c1b2433387f6088c1fe42fd867e0ccc17e827c84b7096c171831486c70e8c20c809307ad0ae616382b8820f007c0808107023212ea09ac13505f5039616880e486931024205822b081d08be0a683da835b067c0d684b883d303fc161411b888209241b140b5823602d20cac11b032a07a400c8078833f067c25a81a709bd067e0cf81a3097905260a481cf880e0efc1178414839b0d2421041cb881e0f340a583e48393072c266407b80f6134c0e684c480f7073c0e484c2804701ec011434986920f7a1c5c14b07150dce004801708c6036a183c30706e5118e09880dc81f303ac07c44438012005c06d40a7803a08fc053823882a70aa40a9444188861102230c1b504a208e2092c125026607dc0da81d288b30a5c02482bc885b09042164363848a11fa13fc36304fd0e5e124839687970a5c158406386c6018a015c02b03a50ede0a683b0876b05341da437d829a0eda1b8c22d07950d9e065826e86b700f40208218869f0594071416b82d610fa043c247082900d60b2835b006a05e40bb81eb010d0b26132831882a7054c11684f8851307f40e8424d82320422112c26d011209ba108c11b05d1029e05d80a682eb094422c82388223065c1494105854a0624116828306c60b22077c16302e9026e16c815708c1025e1b380ee800304440004051815e0144044834e81030af4082400380060db401b807586e2052c1c14003846a01d4039826706fa00441c1837b007a010401f8225070e093410884e509b2135c040809b000500460088007012d026e144809a849b0e1c126837a85eb04d417a4461823a05da1b3c367067e018a21ec05d03a904ce099812500f1108e18a811b06310c8e1298314822b02241914087822a021a1d9c3cf029a0eca1e4c05100aa08fa0cdc09d0432066c10b436f813a0512183c14b06dd08a6065833a82e30c0418340bf817e) (ReplayFast.packedGroup 6 0xd34072825b04a20b2c0d3801302690086237845c803306f40dc401383fa0abc0e084a501760f62007c30108c90006000813900260224007802103de008c18d808b063a0d0c10e801102ae058c18480db01360a84117817f0031008e0108013088600441848301004a0ecc000808903de04e411d81c70216012c08681050926008c24a40258042004c007817b02ee03140668161015208ea010c013025a05ec0008021004e03e2010c00f002604b418d8139000202540718157069e022425181cd0126025c1b1400f8026003c09684430026003c096822b01ce000404481ef023a00e409c8011061206c416c84d500ba08bc1ae817f063e036c17880c103da00bc0eb400f80260004044813901ce00a40f7844300220c2411581b1098e026c012800f01a608bc016802101fa00c401a40298072000401e80290272019c11884a68073004c0008089007204b4073801301aa0114263803d014a011e0ad80e2808b004c1a78139010100f6029804f021d00e609c81ef003208ac0314019877205341eb4013800201a40d28019002600a6075811106de049200cc069000204e409780eb0622089c10582330312138406b80d10525001602181928003000403480290566001400c832b00fa03140668161008207ec16a8120805300140008139003201a403e816502c2058c0ab8309076608ac123834d058a04840b78241033500661bc814e800b0ad4000c139000a006400082ed055e04c412f801302e60d3c09b822909e60cac03e8095018a055c0b0804103f6095c25f80b5058a044c07880d501ee02f410a821d069a073424d8491092e00e424c4013826a0c0c13a83af0272082c116818904fe0c32000c019000a04e4158828501d6004c096834f026e0c6c071815702c2058c01480f7012a0e94020807904ae06641368297043a0b141a681cd0936124424b849f00021272014c0e302c60584096831b026e0d3c0c68095005200f402a8071008e0e24103807b06020e4c1c88105072900f6075804104ae066410d8125052e060c0c583ba80270ac40d380ef000a00640d283af01aa03d400983ad06020414105401380ae010c0b580b7033e004c1aa4019807a0abc002806b046e03b403e816106f20494073815d003100f60358005056203ac27a803d008a035406b806d013a04940cb8313052e00b40f580a706a60f8c059406d856200fe0758144807b08dc0a4803e800b05e40aa820f02aa02fc0bc819504660ebc11381a502aa02fc0bc81390562069c036811d024600f41d6808705b20d7412d831f077e001201ec043007901b6075820b075e01740568105018603241808151075a05ac036415582f202fc035812d098e035402980a502aa0ac427980bd00f9055627a80bd087d01ae0358241041502fe0bc80bf041e03be0e58247041502fe0bc81b5025a0d3c07780bf06f201f40ae81df02c201040ed8238817f08d4209803f82aa063401f80bf09bd06d60e5824300d505e609e834f030e05e410c80eb04660e9421f816102c6039c03c813704da054402082e903ce07620bcc34f02720ac41bc807d02ae05840b1816f097e0b1404a81a104660d340e684a082a313040c58458827b0e64124820a825f04d413a83af044e04e40fa408786820712040c0810692090c0434081838602040ff40e7848a06fc1cf40ab88aa020422b40a987921184020406b84a60faa00dc01b01ce027a002c3a5000a0fdc0db802f018601aa017c05d06a600bc054406b80d604bc07e84c68007074c15e82c300b2000a051c0a300dd029602e80a5015902060f984d480ef01dc0db80ab0101033e0ab80e4815706dc0f081d0811f0284278813280db01b4263402f811e00ba052c0c7018204b426380fd008206dc21e83f7019e12ec196400f803e003a036c0d30025018e03184e880bf04dc23080ab02f100ce0de80a5074a017c09b806d031600ca08cc397079d03fe01b828281cb07241a6405b86d6016a05dc2c504c9017e1d280fe80b706f411c823f006602ec16880e502de016a028c1fd03f201440de8345059e0b44119811880a307f40fc836b027a0bdc02f81b500a103fe07f815103d20d5c05540b586f2048403e832b059e033405a4219855e02220cdc451029a111a032c27500c9061e10c824b073900fe0c3803e816f0b7402b4019803202da076c01d03350006076800083b30b2415a400183b2000212dc3d902960fc2129c14b07a508f612381ca80ff08f4129807e844f089c12d814b07a1053e12e814f071509761c7814d071908be14383d8836308bc0d8423b84320eca0efc26703be07ac17b415b82b602f2117c14d042d08ae1d9822b076a0972077c0c101dd08261d98371045a0eda0f7c22f0779078e1af814b03c501b60de803306ca01b40f0805e823301e408c807304e5064e134842300f1046603c81d2820f064c08340bf823207ba05cc0b9017e08ea0fac27d06420d741868303060a10920c0c24f078202440c041f386b20cfc17f40078466001a0e4c2c50065070e2088247084100fe1fd803f080106e60dc83610585028e05181c3047d06ee241848105961212083c2750516026413e406f820e06ea036c06d00de0baa080c2c302020af20dfc241073905e60bb8179024e031402041bb83760b0a05bc0a1037e02da03dc07b0392132a0f8c0590411))) (q (ReplayFast.packedGroup 5 0x8440f581e50471000e00380010012003400181af068a000c04a823303421282001c31b03ee049c0998079036e000c070400d802a0882004c46702360294030806f001a063c10284d1001201dc100833b099201d40fb82bf00e500360de800d0201002e0f38266800f000400b841f000e004c005843900ae0b14000832703660ebc0c48351053e0a9c21b800f0875002e005841e8027001c000841f002e0eb400e8439002610dc165832703660ebc14f818906a1004e000801d002e107c003801301d60abc088816d07820c9c127819d095e02bc0d6401d8002005c20f8007003a004e1d680010876002c21c82c7000210e421d8277064e06cc15b834b065202341d7400b868a08f2003c017000e00040098437084e107c1d6800b08720ebc185829f09ce026410f400b8002005c20f800b003b091c12481cb0732016c0fe81bd040a028c01540138016098c0058017055e03ac0a1829105aa0b5c05c8167040604ec17d400b802e002c00380010876004c1d68437083e109c1d7818900ca09841a3400b81d6000420f809f001600741d781a10466063c192401b853e041a00bc00104d5004e21d829b086d003e07582af02da09e427582d3028e045c09582f9010a0abc07c400989a201dc0f88204800b020c149801f009a01240be81d480030014004801700020372002c0130412004c002800f043a0ccc00cc08b049e0f04065826f044a05d404880b101d213ea009c0130032003c002813909de006c0c3824d02320d14010401b800a003c00c800109de04e40c3824d0232008400d80510065006e09c801b004313541ac830105fa07741974019800a003c00ac31b06860574093816303460102009c00101b1003e0028011039e039c0078139004213541ac833f0026114c14181890899004e0008139001e0084180800500c2085c12080ab03ba00641ec400f8272003c20a842f09aa0d6419f80fe801f04e4120824307661084204830109aa07741ac841b067e039417f8157087e1062002c13d0416003c035824703960d1412d800500260eb2002c4f1068a00ec094815f000a0452009c30102a60eba007c01300d6001c105824703960fd40008139075a003c0438359004a008c06f83f500020f1409c844b004e096c00a827701f6061415d82b903660a240d34027800201a400dc1bd00360402012c0370029004e03580010272052c1e1820b0026091c0e5834505020c9c12d8213036603ec0c883ae8027082c000814b078604e40f183d1060a091c18681cb06b20d7418f8013075a010c191807f058a047c0d340138296000409c8013078e008e08180cf0955004e0a5806902b2) (q (ReplayFast.packedGroup 3 0x1600084348007090420b800180020e14002800300d2000400b808b04b10016000800300d208dc20f80050492091c1d4840f063607dc02e8108800b0364001c001070a001c0018001000a003400a80090032017c0c081ab007d00260008005001a002c230800902c201e402080cd01e5002e062825504190026230813302ed0016233811b000a04b426380d5008d001608d801108ce0014278808f014205dc0b08041018e01640564005823601842338005001206ec242848108f605c400d84688013090422d848b08be1234243813f02e20502002c0eb087e058c0058009055e0012005c0eb052e012400582388013) (ReplayFast.packedGroup 0 0x1e48005000206a4000800502d2000c00a80010445000e00180010851))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10065 : (runProg 5 (evenMask 217) (s10065,get4 s10065 0) p10065).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h12 h28 h46 h64 h76 h82 h91 h94 h100 h109 h122 h123 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u125 := (R u122 (R u121 Z2950 121) 122)
  have u113 := (R u122 (R u121 Z2951 121) 122)
  have u105 := (R u122 (R u121 Z2952 121) 122)
  have u89 := (R u122 (R u121 Z2953 121) 122)
  have u58 := (R u122 Z2965 122)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u118 := (R u126 (R u122 Z3204 122) 126)
  have u124 := (R u126 (R u122 (R u121 Z2992 121) 122) 126)
  have u114 := (R u126 (R u122 (R u121 Z2996 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2997 121) 122) 126)
  have u90 := (R u126 (R u122 (R u121 Z2998 121) 122) 126)
  have good : Claims4 f s10065 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z2072,(R (R (R (R Z4843 u12 12) u76 76) u100 100) u114 114),(R u1 Z6 1)⟩,⟨(R u71 Z365 71),(R (R (R Z2585 u18 18) u54 54) u58 58),(R (R Z5781 u106 106) u124 124),(R u71 Z365 71)⟩,⟨Z1070,(R u57 Z3019 57),Z1070,Z1070⟩,⟨(R u65 Z1698 65),(R (R Z4038 u12 12) u76 76),(R u65 Z1698 65),(R u65 Z1698 65)⟩⟩,⟨⟨(R u65 Z34 65),Z2244,(R (R (R Z4867 u12 12) u76 76) u106 106),(R u65 Z34 65)⟩,⟨(R u109 Z629 109),Z2671,(R u122 Z6154 122),(R u109 Z629 109)⟩,⟨Z1207,Z3351,Z1207,Z1207⟩,⟨Z1820,(R (R (R Z4745 u12 12) u76 76) u114 114),Z1820,Z1820⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u62 (R u46 Z2360 46) 62),(R (R Z5019 u106 106) u124 124),(R u71 (R u65 Z127 65) 71)⟩,⟨Z787,(R (R Z2769 u118 118) u125 125),Z6893,Z787⟩,⟨(R (R (R Z1313 u18 18) u30 30) u58 58),Z3778,(R (R (R Z1313 u18 18) u30 30) u58 58),(R (R (R Z1313 u18 18) u30 30) u58 58)⟩,⟨(R u109 Z1911 109),(R (R Z4767 u12 12) u76 76),(R u109 Z1911 109),(R u109 Z1911 109)⟩⟩,⟨⟨Z295,(R u109 Z2440 109),(R (R Z5588 u100 100) u106 106),Z295⟩,⟨(R Z938 u27 27),Z2864,Z7813,(R Z938 u27 27)⟩,⟨(R u91 Z1584 91),Z3875,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u71 Z2013 71),(R (R (R Z4824 u12 12) u76 76) u124 124),(R u71 Z2013 71),(R u71 Z2013 71)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R Z2081 u100 100),(R (R (R Z4849 u12 12) u76 76) u106 106),(R u65 Z20 65)⟩,⟨(R u71 Z369 71),Z2632,(R Z5809 u124 124),(R u71 Z369 71)⟩,⟨Z1075,(R u57 Z3030 57),Z1075,Z1075⟩,⟨Z1726,(R (R Z4048 u12 12) u76 76),Z1726,Z1726⟩⟩,⟨⟨(R u82 (R u65 Z67 65) 82),Z2253,(R (R (R Z4883 u12 12) u76 76) u114 114),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R Z702 u94 94) u110 110),Z2680,Z6740,(R (R Z702 u94 94) u110 110)⟩,⟨Z1215,Z3375,Z1215,Z1215⟩,⟨Z1827,(R (R (R Z4749 u12 12) u76 76) u124 124),Z1827,Z1827⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R u62 (R u46 Z2367 46) 62),(R Z5150 u106 106),(R (R Z189 u76 76) u100 100)⟩,⟨Z799,Z2830,Z7145,Z799⟩,⟨(R u28 Z1405 28),Z3803,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z1925,(R (R (R Z4786 u12 12) u76 76) u90 90),Z1925,Z1925⟩⟩,⟨⟨(R u71 Z318 71),Z2485,(R (R (R Z5670 u100 100) u106 106) u124 124),(R u71 Z318 71)⟩,⟨(R u91 Z948 91),Z2875,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u91 Z1591 91),(R (R Z3974 u12 12) u76 76),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u71 Z2022 71),(R (R Z4829 u12 12) u76 76),(R u71 Z2022 71),(R u71 Z2022 71)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2198,(R (R Z4858 u12 12) u76 76),(R u65 Z25 65)⟩,⟨(R u65 Z424 65),(R (R Z2661 u113 113) u123 123),(R u122 Z5958 122),(R u65 Z424 65)⟩,⟨(R u7 Z1135 7),(R (R Z3232 u61 61) u64 64),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z1764 u100 100) u106 106) u114 114),(R Z4472 u100 100),(R (R (R Z1764 u100 100) u106 106) u114 114),(R (R (R Z1764 u100 100) u106 106) u114 114)⟩⟩,⟨⟨(R u82 (R u65 Z71 65) 82),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z4889 u12 12) u76 76) u114 114),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u71 Z736 71),(R (R (R Z2713 u100 100) u114 114) u124 124),Z6856,(R u71 Z736 71)⟩,⟨Z1221,Z3505,Z1221,Z1221⟩,⟨Z1836,(R (R (R Z4756 u12 12) u76 76) u100 100),Z1836,Z1836⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R u109 Z2429 109),(R Z5366 u90 90),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u1 Z823 1),Z2855,Z7155,(R u1 Z823 1)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z3830,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R (R Z4790 u12 12) u76 76) u90 90),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z2504 u110 110) u128 128),(R Z5712 u106 106),(R u71 Z326 71)⟩,⟨(R u82 Z1000 82),(R (R Z2904 u54 54) u64 64),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1603,(R (R Z3998 u12 12) u76 76),Z1603,Z1603⟩,⟨Z2042,(R (R Z4834 u12 12) u76 76),Z2042,Z2042⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z2239 u105 105) u123 123),(R (R (R Z4863 u12 12) u76 76) u106 106),(R u65 Z30 65)⟩,⟨(R (R (R Z492 u76 76) u90 90) u106 106),Z2666,(R u122 Z6122 122),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R u71 Z1171 71),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1808,(R (R Z4738 u12 12) u76 76),Z1808,Z1808⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R Z4899 u12 12) u76 76) u124 124),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z745 71),(R (R Z2741 u54 54) u61 61),Z6865,(R u71 Z745 71)⟩,⟨Z1226,Z3642,Z1226,Z1226⟩,⟨(R u109 Z1902 109),(R (R Z4763 u12 12) u76 76),(R u109 Z1902 109),(R u109 Z1902 109)⟩⟩,⟨⟨Z288,Z2433,(R Z5389 u90 90),Z288⟩,⟨(R (R (R u82 Z912 82) u90 90) u114 114),Z2859,Z7627,(R (R (R u82 Z912 82) u90 90) u114 114)⟩,⟨Z1557,Z3859,Z1557,Z1557⟩,⟨(R u7 Z1984 7),(R (R (R Z4795 u12 12) u76 76) u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩⟩,⟨⟨(R u71 Z333 71),(R u57 Z2518 57),(R Z5754 u106 106),(R u71 Z333 71)⟩,⟨(R Z1021 u92 92),(R Z2929 u128 128),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z4012 u12 12) u76 76) u106 106),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2059,(R (R (R Z4838 u12 12) u76 76) u100 100),Z2059,Z2059⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z2076,(R (R (R Z4844 u12 12) u76 76) u100 100),(R u1 Z7 1)⟩,⟨(R u71 Z366 71),(R (R (R Z2586 u18 18) u54 54) u58 58),(R (R Z5784 u106 106) u124 124),(R u71 Z366 71)⟩,⟨Z1072,(R u57 Z3020 57),Z1072,Z1072⟩,⟨(R (R Z1706 u105 105) u113 113),(R (R (R Z4042 u12 12) u76 76) u124 124),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩⟩,⟨⟨(R u1 Z36 1),Z2245,(R (R Z4869 u12 12) u76 76),(R u1 Z36 1)⟩,⟨(R u109 Z635 109),Z2674,(R u122 Z6162 122),(R u109 Z635 109)⟩,⟨Z1209,Z3353,Z1209,Z1209⟩,⟨Z1822,(R (R Z4746 u12 12) u76 76),Z1822,Z1822⟩⟩,⟨⟨(R Z162 u12 12),(R u62 (R u46 Z2362 46) 62),(R Z5040 u124 124),(R Z162 u12 12)⟩,⟨Z788,(R (R (R Z2770 u113 113) u118 118) u125 125),Z6895,Z788⟩,⟨(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),Z3780,(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123)⟩,⟨(R u109 Z1914 109),(R (R (R Z4768 u12 12) u76 76) u90 90),(R u109 Z1914 109),(R u109 Z1914 109)⟩⟩,⟨⟨(R u7 Z304 7),Z2444,(R Z5608 u106 106),(R u7 Z304 7)⟩,⟨Z940,Z2868,Z7823,Z940⟩,⟨(R u91 Z1585 91),Z3880,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u71 Z2016 71),(R (R (R Z4826 u12 12) u76 76) u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z2082 u100 100),(R (R Z4852 u12 12) u76 76),(R u65 Z21 65)⟩,⟨(R u71 Z370 71),Z2634,(R Z5848 u124 124),(R u71 Z370 71)⟩,⟨Z1076,(R u57 Z3032 57),Z1076,Z1076⟩,⟨Z1729,(R Z4128 u90 90),Z1729,Z1729⟩⟩,⟨⟨(R u65 Z68 65),Z2254,(R (R Z4886 u12 12) u76 76),(R u65 Z68 65)⟩,⟨(R (R Z703 u94 94) u110 110),Z2681,Z6741,(R (R Z703 u94 94) u110 110)⟩,⟨Z1217,Z3427,Z1217,Z1217⟩,⟨Z1829,(R (R Z4750 u12 12) u76 76),Z1829,Z1829⟩⟩,⟨⟨(R Z190 u100 100),(R u62 (R u46 Z2368 46) 62),(R Z5327 u90 90),(R Z190 u100 100)⟩,⟨Z800,Z2836,Z7146,Z800⟩,⟨(R u28 Z1407 28),Z3805,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z1928,(R (R (R (R Z4787 u12 12) u76 76) u90 90) u100 100),Z1928,Z1928⟩⟩,⟨⟨(R u71 Z319 71),Z2498,(R Z5673 u100 100),(R u71 Z319 71)⟩,⟨(R u91 Z952 91),Z2876,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u91 Z1592 91),(R (R Z3976 u12 12) u76 76),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u71 Z2023 71),(R (R Z4831 u12 12) u76 76),(R u71 Z2023 71),(R u71 Z2023 71)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2222,(R (R (R Z4859 u12 12) u76 76) u106 106),(R u65 Z26 65)⟩,⟨Z459,(R (R Z2663 u113 113) u123 123),(R u122 Z6022 122),Z459⟩,⟨(R u71 Z1163 71),(R (R Z3233 u61 61) u64 64),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1773,(R Z4516 u106 106),Z1773,Z1773⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R (R Z2292 u76 76) u100 100) u106 106) u124 124),(R (R (R Z4891 u12 12) u76 76) u114 114),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z739 71),(R (R (R Z2716 u100 100) u114 114) u124 124),Z6858,(R u71 Z739 71)⟩,⟨Z1222,Z3545,Z1222,Z1222⟩,⟨Z1871,(R (R (R Z4758 u12 12) u76 76) u106 106),Z1871,Z1871⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u109 Z2430 109),(R (R Z5375 u90 90) u106 106),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u82 (R u65 Z843 65) 82),Z2856,Z7158,(R u82 (R u65 Z843 65) 82)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z3833,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R (R Z4792 u12 12) u76 76) u90 90),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z2506 u110 110) u128 128),(R (R Z5715 u106 106) u124 124),(R u71 Z327 71)⟩,⟨(R u82 Z1008 82),(R (R Z2925 u118 118) u128 128),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨Z1606,(R (R Z4000 u12 12) u76 76),Z1606,Z1606⟩,⟨Z2044,(R (R Z4835 u12 12) u76 76),Z2044,Z2044⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z2241 u105 105) u123 123),(R (R (R Z4864 u12 12) u76 76) u106 106),(R u65 Z31 65)⟩,⟨(R (R Z514 u12 12) u27 27),Z2667,(R u122 Z6126 122),(R (R Z514 u12 12) u27 27)⟩,⟨(R u71 Z1175 71),Z3318,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z1813 u100 100),(R (R Z4740 u12 12) u76 76),(R Z1813 u100 100),(R Z1813 u100 100)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R Z4901 u12 12) u76 76) u124 124),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z746 71),(R (R Z2744 u54 54) u61 61),Z6866,(R u71 Z746 71)⟩,⟨Z1227,Z3649,Z1227,Z1227⟩,⟨Z1903,(R (R Z4764 u12 12) u76 76),Z1903,Z1903⟩⟩,⟨⟨Z289,Z2435,(R (R Z5401 u90 90) u124 124),Z289⟩,⟨(R (R (R u82 Z914 82) u90 90) u114 114),Z2860,Z7798,(R (R (R u82 Z914 82) u90 90) u114 114)⟩,⟨(R u91 Z1580 91),Z3861,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u71 Z2007 71),(R (R (R Z4796 u12 12) u76 76) u90 90),(R u71 Z2007 71),(R u71 Z2007 71)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z2581 u54 54) u58 58),(R (R Z5759 u106 106) u124 124),(R u7 Z335 7)⟩,⟨Z1032,(R (R Z2930 u118 118) u128 128),Z1032,Z1032⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R Z4014 u12 12) u76 76),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2064,(R (R (R (R Z4839 u12 12) u76 76) u100 100) u106 106),Z2064,Z2064⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z2077 u100 100),(R (R (R Z4846 u12 12) u76 76) u100 100),(R u1 Z17 1)⟩,⟨(R u71 Z367 71),Z2613,(R (R Z5788 u106 106) u124 124),(R u71 Z367 71)⟩,⟨Z1073,(R u57 Z3021 57),Z1073,Z1073⟩,⟨Z1712,(R (R (R Z4044 u12 12) u76 76) u124 124),Z1712,Z1712⟩⟩,⟨⟨(R u1 Z37 1),Z2248,(R (R Z4871 u12 12) u76 76),(R u1 Z37 1)⟩,⟨(R u109 Z641 109),Z2677,(R u122 Z6614 122),(R u109 Z641 109)⟩,⟨Z1210,Z3355,Z1210,Z1210⟩,⟨Z1823,(R (R Z4747 u12 12) u76 76),Z1823,Z1823⟩⟩,⟨⟨(R Z163 u12 12),(R u62 (R u46 Z2364 46) 62),(R Z5138 u106 106),(R Z163 u12 12)⟩,⟨Z794,Z2825,Z6896,Z794⟩,⟨(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),Z3784,(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123)⟩,⟨Z1920,(R (R Z4771 u12 12) u76 76),Z1920,Z1920⟩⟩,⟨⟨(R u7 Z305 7),Z2446,Z5624,(R u7 Z305 7)⟩,⟨(R Z942 u27 27),Z2869,Z7827,(R Z942 u27 27)⟩,⟨(R u91 Z1586 91),Z3881,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u71 Z2019 71),(R (R Z4827 u12 12) u76 76),(R u71 Z2019 71),(R u71 Z2019 71)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u57 Z2086 57),(R (R Z4856 u12 12) u76 76),(R u65 Z22 65)⟩,⟨(R u1 Z389 1),Z2645,(R Z5852 u124 124),(R u1 Z389 1)⟩,⟨(R u82 Z1114 82),(R (R Z3092 u58 58) u64 64),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R (R (R Z1759 u100 100) u106 106) u114 114),Z4140,(R (R (R Z1759 u100 100) u106 106) u114 114),(R (R (R Z1759 u100 100) u106 106) u114 114)⟩⟩,⟨⟨(R u82 (R u65 Z69 65) 82),Z2256,(R (R (R Z4887 u12 12) u76 76) u124 124),(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R Z704 u94 94) u110 110),Z2683,Z6743,(R (R Z704 u94 94) u110 110)⟩,⟨Z1219,Z3428,Z1219,Z1219⟩,⟨Z1831,(R (R (R Z4752 u12 12) u76 76) u90 90),Z1831,Z1831⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z2407,(R (R Z5356 u90 90) u100 100),(R u7 (R u1 Z195 1) 7)⟩,⟨Z804,Z2852,Z7147,Z804⟩,⟨(R u28 Z1409 28),Z3823,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z1931,(R (R (R Z4788 u12 12) u76 76) u90 90),Z1931,Z1931⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z2501 u110 110) u128 128),(R (R Z5678 u100 100) u124 124),(R u71 Z321 71)⟩,⟨Z976,Z2878,Z976,Z976⟩,⟨(R u91 Z1597 91),(R (R (R Z3986 u12 12) u76 76) u90 90),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2030,(R (R (R Z4832 u12 12) u76 76) u114 114),Z2030,Z2030⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z2236 u105 105) u123 123),(R (R (R Z4861 u12 12) u76 76) u106 106),(R u65 Z27 65)⟩,⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z2664 u123 123),(R u122 Z6094 122),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R u71 Z1165 71),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1788,Z4544,Z1788,Z1788⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R (R Z4892 u12 12) u76 76) u114 114) u124 124),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z740 71),(R (R (R Z2718 u100 100) u114 114) u124 124),Z6859,(R u71 Z740 71)⟩,⟨Z1223,Z3563,Z1223,Z1223⟩,⟨(R u109 Z1899 109),(R (R Z4761 u12 12) u76 76),(R u109 Z1899 109),(R u109 Z1899 109)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u109 Z2431 109),(R (R Z5377 u90 90) u106 106),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u82 Z891 82),Z2857,Z7167,(R u82 Z891 82)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z3854,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R (R (R Z4793 u12 12) u76 76) u90 90) u114 114),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩⟩,⟨⟨(R u71 Z329 71),(R u57 Z2509 57),Z5733,(R u71 Z329 71)⟩,⟨(R u82 Z1009 82),(R (R Z2926 u118 118) u128 128),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R (R Z1653 u92 92) u94 94),(R (R (R Z4002 u12 12) u76 76) u100 100),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2047,(R (R (R Z4836 u12 12) u76 76) u124 124),Z2047,Z2047⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2242,(R (R (R Z4865 u12 12) u76 76) u106 106),(R u65 Z32 65)⟩,⟨(R u91 Z535 91),Z2668,(R u122 Z6142 122),(R u91 Z535 91)⟩,⟨Z1182,Z3326,Z1182,Z1182⟩,⟨(R Z1814 u100 100),(R (R (R Z4741 u12 12) u76 76) u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R Z4903 u12 12) u76 76) u124 124),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z748 71),(R (R (R Z2766 u113 113) u118 118) u125 125),Z6874,(R u71 Z748 71)⟩,⟨Z1228,Z3775,Z1228,Z1228⟩,⟨(R u109 Z1905 109),(R (R Z4765 u12 12) u76 76),(R u109 Z1905 109),(R u109 Z1905 109)⟩⟩,⟨⟨Z293,Z2437,(R Z5402 u90 90),Z293⟩,⟨(R (R (R u82 Z915 82) u90 90) u114 114),Z2862,Z7799,(R (R (R u82 Z915 82) u90 90) u114 114)⟩,⟨Z1581,Z3862,Z1581,Z1581⟩,⟨(R u71 Z2010 71),(R (R (R (R Z4797 u12 12) u76 76) u90 90) u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z2582 u18 18) u54 54) u58 58),(R Z5769 u106 106),(R u7 Z340 7)⟩,⟨Z1053,(R u57 Z2946 57),Z1053,Z1053⟩,⟨(R u65 Z1689 65),(R (R Z4022 u12 12) u76 76),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2070,(R (R (R Z4840 u12 12) u76 76) u100 100),Z2070,Z2070⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z2079 u100 100),(R (R (R (R Z4847 u12 12) u76 76) u100 100) u124 124),(R u65 Z19 65)⟩,⟨(R u71 Z368 71),Z2623,(R Z5800 u124 124),(R u71 Z368 71)⟩,⟨Z1074,(R u57 Z3029 57),Z1074,Z1074⟩,⟨Z1724,(R (R Z4046 u12 12) u76 76),Z1724,Z1724⟩⟩,⟨⟨(R u82 (R u65 Z64 65) 82),Z2250,(R (R (R Z4874 u12 12) u76 76) u124 124),(R u82 (R u65 Z64 65) 82)⟩,⟨Z646,Z2678,(R u122 Z6694 122),Z646⟩,⟨Z1213,Z3357,Z1213,Z1213⟩,⟨Z1825,(R (R Z4748 u12 12) u76 76),Z1825,Z1825⟩⟩,⟨⟨Z164,(R u62 (R u46 Z2365 46) 62),Z5141,Z164⟩,⟨Z798,Z2827,Z7050,Z798⟩,⟨(R (R (R u91 Z1392 91) u92 92) u123 123),Z3786,(R (R (R u91 Z1392 91) u92 92) u123 123),(R (R (R u91 Z1392 91) u92 92) u123 123)⟩,⟨Z1924,(R (R (R Z4785 u12 12) u76 76) u90 90),Z1924,Z1924⟩⟩,⟨⟨(R u7 Z314 7),Z2452,(R (R Z5665 u100 100) u106 106),(R u7 Z314 7)⟩,⟨(R u91 Z945 91),Z2874,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u91 Z1590 91),Z3882,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u71 Z2021 71),(R (R (R Z4828 u12 12) u76 76) u106 106),(R u71 Z2021 71),(R u71 Z2021 71)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u46 Z2154 46),(R (R (R Z4857 u12 12) u76 76) u124 124),(R u65 Z23 65)⟩,⟨(R u65 Z418 65),(R (R Z2660 u113 113) u123 123),(R Z5868 u124 124),(R u65 Z418 65)⟩,⟨(R (R Z1126 u94 94) u118 118),Z3211,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),(R Z4264 u90 90),(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩⟩,⟨⟨(R u65 Z70 65),Z2259,(R (R Z4888 u12 12) u76 76),(R u65 Z70 65)⟩,⟨(R u71 Z733 71),Z2699,Z6761,(R u71 Z733 71)⟩,⟨Z1220,Z3498,Z1220,Z1220⟩,⟨Z1833,(R (R Z4755 u12 12) u76 76),Z1833,Z1833⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R u109 Z2428 109),(R (R Z5363 u90 90) u106 106),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z806 u76 76),Z2854,Z7153,(R Z806 u76 76)⟩,⟨(R u28 Z1412 28),Z3829,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z1937,(R (R (R (R Z4789 u12 12) u76 76) u90 90) u106 106),Z1937,Z1937⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z2503 u110 110) u128 128),(R (R Z5691 u100 100) u124 124),(R u71 Z322 71)⟩,⟨(R u28 Z978 28),(R (R Z2900 u54 54) u64 64),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u91 Z1598 91),(R (R (R Z3988 u12 12) u76 76) u90 90),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2041,(R (R Z4833 u12 12) u76 76),Z2041,Z2041⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z2238 u105 105) u123 123),(R (R (R (R Z4862 u12 12) u76 76) u106 106) u114 114),(R u65 Z29 65)⟩,⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R Z2665 u113 113) u123 123),(R u122 Z6118 122),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R u71 Z1169 71),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1805,(R (R (R Z4735 u12 12) u76 76) u90 90),Z1805,Z1805⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R (R Z2294 u76 76) u100 100) u106 106) u124 124),(R (R (R Z4896 u12 12) u76 76) u124 124),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z742 71),(R (R Z2740 u54 54) u61 61),Z6864,(R u71 Z742 71)⟩,⟨Z1225,Z3564,Z1225,Z1225⟩,⟨Z1900,(R (R (R Z4762 u12 12) u76 76) u114 114),Z1900,Z1900⟩⟩,⟨⟨Z270,Z2432,(R (R Z5381 u90 90) u106 106),Z270⟩,⟨(R u82 Z902 82),Z2858,Z7287,(R u82 Z902 82)⟩,⟨Z1553,Z3858,Z1553,Z1553⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R (R Z4794 u12 12) u76 76) u90 90),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩⟩,⟨⟨(R u71 Z332 71),(R u57 Z2512 57),(R Z5736 u124 124),(R u71 Z332 71)⟩,⟨(R u82 Z1012 82),(R (R Z2928 u118 118) u128 128),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z4010 u12 12) u76 76) u106 106),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2058,(R (R Z4837 u12 12) u76 76),Z2058,Z2058⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2243,(R (R (R (R Z4866 u12 12) u76 76) u106 106) u124 124),(R u65 Z33 65)⟩,⟨(R Z541 u76 76),Z2669,(R u122 Z6150 122),(R Z541 u76 76)⟩,⟨Z1197,Z3335,Z1197,Z1197⟩,⟨Z1819,(R (R Z4744 u12 12) u76 76),Z1819,Z1819⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R Z5010 u124 124),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z751 71),(R (R (R Z2767 u113 113) u118 118) u125 125),Z6878,(R u71 Z751 71)⟩,⟨(R u57 Z1242 57),Z3776,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u109 Z1908 109),(R (R (R Z4766 u12 12) u76 76) u124 124),(R u109 Z1908 109),(R u109 Z1908 109)⟩⟩,⟨⟨Z294,(R u109 Z2438 109),(R Z5570 u124 124),Z294⟩,⟨(R (R (R u82 Z916 82) u90 90) u114 114),Z2863,Z7808,(R (R (R u82 Z916 82) u90 90) u114 114)⟩,⟨Z1582,Z3866,Z1582,Z1582⟩,⟨(R u71 Z2012 71),(R (R (R Z4798 u12 12) u76 76) u90 90),(R u71 Z2012 71),(R u71 Z2012 71)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z2584 u18 18) u58 58),(R (R Z5772 u106 106) u124 124),(R u71 Z362 71)⟩,⟨Z1058,(R (R (R u57 Z2948 57) u58 58) u61 61),Z1058,Z1058⟩,⟨(R u65 Z1692 65),(R (R Z4030 u12 12) u76 76),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2071,(R (R (R Z4842 u12 12) u76 76) u100 100),Z2071,Z2071⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10065 ok10065)
