import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s31332 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375457) (lf 7674737335355692335136) (lf 90117)) (node (lf 125906229469349) (lf 8634058096983858167836) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535388921925) (lf 7822338323837052616762) (lf 44535388921925) (lf 44535388921925)) (node (lf 1974441) (lf 7305631303900850290696) (lf 1974441) (lf 1974441))) (node (node (lf 221195) (lf 1376395) (lf 7674728333653995716650) (lf 221195)) (node (lf 11879686309) (lf 117659019165768) (lf 11879686309) (lf 11879686309)) (node (lf 5839167571) (lf 128658296356966) (lf 5839167571) (lf 5839167571)) (node (lf 679987) (lf 5903651734897633214476) (lf 679987) (lf 679987))) (node (node (lf 1812127763) (lf 15033171975) (lf 1812127763) (lf 1812127763)) (node (lf 20938407988) (lf 7822338316140471222316) (lf 20938407988) (lf 20938407988)) (node (lf 14564384981) (lf 8855491109851092566092) (lf 14564384981) (lf 14564384981)) (node (lf 3211529) (lf 6125012668180596998164) (lf 3211529) (lf 3211529))) (node (node (lf 10537361557) (lf 1053965465221333003) (lf 10537361557) (lf 10537361557)) (node (lf 97926090784102505085681668) (lf 8412679166894570913844) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1585320401054597152) (lf 882782501033508876) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3506485) (lf 936857579513495574) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1204359) (lf 3506535) (lf 7674728330355460833316) (lf 1204359)) (node (lf 127004935774371) (lf 963864889532268588) (lf 127004935774371) (lf 127004935774371)) (node (lf 5436465227) (lf 8486529196882861523002) (lf 5436465227) (lf 5436465227)) (node (lf 7315742821) (lf 6494019600652427411464) (lf 7315742821) (lf 7315742821))) (node (node (lf 112711552966797) (lf 12080701492) (lf 7969885249331675054128) (lf 112711552966797)) (node (lf 131953275011216) (lf 1144030864859971668) (lf 131953275011216) (lf 131953275011216)) (node (lf 14698569875) (lf 1008922871206674504) (lf 14698569875) (lf 14698569875)) (node (lf 7986798679) (lf 7010483400919983849484) (lf 7986798679) (lf 7986798679))) (node (node (lf 117110136283283) (lf 17046790270) (lf 117110136283283) (lf 117110136283283)) (node (lf 855786745484361882) (lf 8486484153190006341676) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245066907) (lf 8634112170965712289876) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178773) (lf 8191093040436098662420) (lf 3178773) (lf 3178773))) (node (node (lf 6375596055) (lf 954855490448949276) (lf 6375596055) (lf 6375596055)) (node (lf 56629748359235) (lf 9372026952319524274228) (lf 56629748359235) (lf 56629748359235)) (node (lf 15369789635) (lf 882809988421550142) (lf 15369789635) (lf 15369789635)) (node (lf 3350935) (lf 7010483408616565243930) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3359091) (lf 7305766428382346068006) (lf 4630618117)) (node (lf 11342749833) (lf 12215189558) (lf 11342749833) (lf 11342749833)) (node (lf 16040714443) (lf 125358016593996) (lf 16040714443) (lf 16040714443)) (node (lf 13503584177088541573198) (lf 7969876220142187741192) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 1695889) (lf 1008906381149601846) (lf 8781587032269226901566) (lf 1695889)) (node (lf 12550824099) (lf 1080990365681320038) (lf 12550824099) (lf 12550824099)) (node (lf 1761367) (lf 1035951066443415624) (lf 1761367) (lf 1761367)) (node (lf 1007723) (lf 7305676342096147333132) (lf 1007723) (lf 1007723))) (node (node (lf 14563942537) (lf 131950724382792) (lf 14563942537) (lf 14563942537)) (node (lf 140200551866551) (lf 8855256909476329340980) (lf 140200551866551) (lf 140200551866551)) (node (lf 52232909938719) (lf 8855464093750886432854) (lf 52232909938719) (lf 52232909938719)) (node (lf 3490077) (lf 972862187813158934) (lf 3490077) (lf 3490077))) (node (node (lf 123705863938193) (lf 100066027552796) (lf 123705863938193) (lf 123705863938193)) (node (lf 44535120453701) (lf 8855355989767643299894) (lf 44535120453701) (lf 44535120453701)) (node (lf 125909249589412) (lf 5460866824533992112136) (lf 125909249589412) (lf 125909249589412)) (node (lf 3195211) (lf 7231979445490303877146) (lf 3195211) (lf 3195211)))) (node (node (node (lf 581639) (lf 3539325) (lf 7674755353052736733222) (lf 581639)) (node (lf 8633913990596238000266) (lf 1053944578661236794) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62127843385361) (lf 131955757547606) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856716849) (lf 6051198665889813790732) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5436088337) (lf 1053944576715079738) (lf 8191291226307494019142) (lf 5436088337)) (node (lf 3691405335) (lf 117659287601196) (lf 3691405335) (lf 3691405335)) (node (lf 122609976631495) (lf 8486457149184428113996) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204243271870) (lf 7453367388276404027404) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 120409073868947) (lf 1080980468130512980) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235326147) (lf 1035926877187407924) (lf 15235326147) (lf 15235326147)) (node (lf 140202699612319) (lf 9371981940512506298464) (lf 140202699612319) (lf 140202699612319)) (node (lf 3309863) (lf 855780690384781334) (lf 3309863) (lf 3309863))) (node (node (lf 15235113123) (lf 131951865233436) (lf 15235113123) (lf 15235113123)) (node (lf 99739700883462732043010058) (lf 116560715481146) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577781927) (lf 855758700152012808) (lf 16577781927) (lf 16577781927)) (node (lf 3359063) (lf 8191291202118238208026) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 155659) (lf 3490145) (lf 7305676355290286866468) (lf 155659)) (node (lf 6641602578041397330052) (lf 8634085118581622439964) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12249124497688531386436) (lf 7896161328929044070458) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 109412288176133265261609034) (lf 6493992579054663139336) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1269899) (lf 117659019567190) (lf 8191264189316566958122) (lf 1269899)) (node (lf 792728653582860428) (lf 128654135607368) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107619411) (lf 139653681234026) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 7010456379322219577356) (lf 2023603) (lf 2023603))) (node (node (lf 14161191059) (lf 15301927012) (lf 14161191059) (lf 14161191059)) (node (lf 34638576050203) (lf 8633995055385167888428) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101272277) (lf 8412679184486756958292) (lf 15101272277) (lf 15101272277)) (node (lf 3326217) (lf 7453178241490100633620) (lf 3326217) (lf 3326217))) (node (node (lf 10805813389) (lf 1035953267681312868) (lf 10805813389) (lf 10805813389)) (node (lf 125908377182403) (lf 8634058110177997701172) (lf 125908377182403) (lf 125908377182403)) (node (lf 123709622460577) (lf 909811794976522266) (lf 123709622460577) (lf 123709622460577)) (node (lf 3277113) (lf 936859778536783894) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1597579) (lf 3457387) (lf 8191246171619522560036) (lf 1597579)) (node (lf 1035920284480454790) (lf 1080958479844114476) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5302214727) (lf 9372026955618059157562) (lf 5302214727) (lf 5302214727)) (node (lf 7584194637) (lf 7305703361494888349704) (lf 7584194637) (lf 7584194637))) (node (node (lf 7527046286980976582794) (lf 1080962875944468532) (lf 7305793463174249873470) (lf 7527046286980976582794)) (node (lf 3959857203) (lf 1035945573314510934) (lf 3959857203) (lf 3959857203)) (node (lf 48933972254741) (lf 1080980466318344264) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023655) (lf 7674566187574735667212) (lf 2023655) (lf 2023655))) (node (node (lf 14295408773) (lf 112159514787912) (lf 14295408773) (lf 14295408773)) (node (lf 1482925) (lf 8634085127377715462188) (lf 1482925) (lf 1482925)) (node (lf 122060489244826) (lf 9371999948313946046548) (lf 122060489244826) (lf 122060489244826)) (node (lf 3211543) (lf 7453340371076686266388) (lf 3211543) (lf 3211543))) (node (node (lf 14966595743) (lf 1080956280015552540) (lf 14966595743) (lf 14966595743)) (node (lf 56630151012419) (lf 119858981978166) (lf 56630151012419) (lf 56630151012419)) (node (lf 15504007331) (lf 891820486613844036) (lf 15504007331) (lf 15504007331)) (node (lf 3227973) (lf 7674566195271317061658) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10000343173) (lf 3506547) (lf 8191210143922015158310) (lf 10000343173)) (node (lf 58827831877675) (lf 1008906383364194358) (lf 58827831877675) (lf 58827831877675)) (node (lf 8781650092566125297862) (lf 119860995244116) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192090831) (lf 7674737322161552801800) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1695879) (lf 1035927978913873974) (lf 7969885260326791331908) (lf 1695879)) (node (lf 3557187621) (lf 7527082324569524437036) (lf 3557187621) (lf 3557187621)) (node (lf 52232775720983) (lf 1035953265466703944) (lf 52232775720983) (lf 52232775720983)) (node (lf 208915397509228) (lf 7305703363693911605260) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 14496727176) (lf 1026932874287022156) (lf 14496727176) (lf 14496727176)) (node (lf 139650796044470) (lf 117659824472116) (lf 139650796044470) (lf 139650796044470)) (node (lf 105784551419033653416149022) (lf 9372026971011221946454) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244321) (lf 747687700647411734) (lf 3244321) (lf 3244321))) (node (node (lf 2617548835) (lf 837755297430192156) (lf 2617548835) (lf 2617548835)) (node (lf 44535120453641) (lf 8265105215404137693238) (lf 44535120453641) (lf 44535120453641)) (node (lf 61029808136231) (lf 6272523563778688778248) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457357) (lf 7969849208440028119066) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1122313) (lf 3441023) (lf 7969930279830390702118) (lf 1122313)) (node (lf 26941055131661) (lf 13691584588) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085573325) (lf 128657491050586) (lf 123709085573325) (lf 123709085573325)) (node (lf 1657386792527724592) (lf 7010429357724455305228) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 11879456909) (lf 1105992) (lf 8781650087062056714310) (lf 11879456909)) (node (lf 7986405415) (lf 128654404042796) (lf 7986405415) (lf 7986405415)) (node (lf 1108007568621101266) (lf 8855401037858544992332) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3162371) (lf 7453376395475658784780) (lf 3162371) (lf 3162371))) (node (node (lf 8043618171440365453450) (lf 1008923973604081750) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14161633475) (lf 7822338320538517733428) (lf 14161633475) (lf 14161633475)) (node (lf 9371954918371161194654) (lf 8855473108646722584676) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3244331) (lf 891817184522125334) (lf 3244331) (lf 3244331))) (node (node (lf 55528894341157) (lf 963856087936204828) (lf 55528894341157) (lf 55528894341157)) (node (lf 129206509478091) (lf 125356808634426) (lf 129206509478091) (lf 129206509478091)) (node (lf 127008828350631) (lf 936823494652641288) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490135) (lf 7010510433512864399392) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 548883) (lf 3424613) (lf 7674638258362913259556) (lf 548883)) (node (lf 8412526040113556504708) (lf 9371972895929856196636) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912724082829) (lf 8265105217603160948794) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407411765419) (lf 7674584199774221926408) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 80999653353768227677749252) (lf 126455112589414) (lf 7453340386469849055280) (lf 80999653353768227677749252)) (node (lf 1369155862660481040) (lf 1008918477992099916) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 14430150867) (lf 981896874993221704) (lf 14430150867) (lf 14430150867)) (node (lf 135255098540210) (lf 7674539165976971395084) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1220629) (lf 15435874315) (lf 1220629) (lf 1220629)) (node (lf 12819325099) (lf 8412670155297269645356) (lf 12819325099) (lf 12819325099)) (node (lf 1794139) (lf 8412697198885266473044) (lf 1794139) (lf 1794139)) (node (lf 3260685) (lf 7010483405318030360596) (lf 3260685) (lf 3260685))) (node (node (lf 2214846491) (lf 1144046255204073483) (lf 2214846491) (lf 2214846491)) (node (lf 125908377182341) (lf 8855446060660679245876) (lf 125908377182341) (lf 125908377182341)) (node (lf 1013431976446263456) (lf 891802894427799588) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3440955) (lf 972891874627551254) (lf 3440955) (lf 3440955)))) (node (node (node (lf 7158066364012550996100) (lf 3309935) (lf 7969930278730879074340) (lf 7158066364012550996100)) (node (lf 97318121824421) (lf 98967321378868) (lf 97318121824421) (lf 97318121824421)) (node (lf 7449731143) (lf 14630469704) (lf 7449731143) (lf 7449731143)) (node (lf 7315497005) (lf 7453340364479616499720) (lf 7315497005) (lf 7315497005))) (node (node (lf 647185) (lf 12214255627) (lf 7674737351848366751806) (lf 647185)) (node (lf 3959840787) (lf 1035951070872649824) (lf 3959840787) (lf 3959840787)) (node (lf 12544308436063486509076) (lf 1035945568885194824) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 17114783959) (lf 7305649320498383061004) (lf 17114783959) (lf 17114783959))) (node (node (lf 10256632915856606773254) (lf 117656804573256) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564735) (lf 8855464070661142249516) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 8855419057754612645974) (lf 1826911) (lf 1826911)) (node (lf 3326231) (lf 7674728321559367811092) (lf 3326231) (lf 3326231))) (node (node (lf 1318945) (lf 8486276978811053899804) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768226848774) (lf 128655075131446) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1876069) (lf 972886379418288198) (lf 1876069) (lf 1876069)) (node (lf 3260743) (lf 7305676349792728727578) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074117765) (lf 3187075) (lf 7674728331454972461094) (lf 11074117765)) (node (lf 90068884532266470469812234) (lf 1080963977402253366) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 53331750412361) (lf 128657088397396) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773485263) (lf 8191264170624869285896) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1140957193) (lf 12483387450) (lf 7969930296323065118788) (lf 1140957193)) (node (lf 11363716796102272647188) (lf 100067101294636) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 65426780905495) (lf 1053968763756265544) (lf 65426780905495) (lf 65426780905495)) (node (lf 14093884496544902529086) (lf 7231979437793722482700) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 85231410240267290920763402) (lf 963886874261880843) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1597507) (lf 128654940913716) (lf 1597507) (lf 1597507)) (node (lf 123710025195727) (lf 9371972930014716657754) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178789) (lf 891803990382395414) (lf 3178789) (lf 3178789))) (node (node (lf 11208532131) (lf 112160655638556) (lf 11208532131) (lf 11208532131)) (node (lf 48933166948361) (lf 8855446061760190873654) (lf 48933166948361) (lf 48933166948361)) (node (lf 13208400242012120989734) (lf 7453115184498247565320) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3244369) (lf 7453376403172240179226) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1188989884648439812) (lf 9060286475) (lf 7305703380186586021930) (lf 1188989884648439812)) (node (lf 26941055082509) (lf 15033761888) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085556881) (lf 126458870415456) (lf 123709085556881) (lf 123709085556881)) (node (lf 16174948529) (lf 7674512144379207122956) (lf 16174948529) (lf 16174948529))) (node (node (lf 14026940553) (lf 14228185172) (lf 8781650092559614853200) (lf 14026940553)) (node (lf 135802505322663) (lf 954857684640268332) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777753) (lf 8855446073854818779212) (lf 1777753) (lf 1777753)) (node (lf 3227907) (lf 7969930265536739541004) (lf 3227907) (lf 3227907))) (node (node (lf 18143888236557) (lf 1080981567642140758) (lf 18143888236557) (lf 18143888236557)) (node (lf 55530236715075) (lf 8855355988668131672116) (lf 55530236715075) (lf 55530236715075)) (node (lf 1843297) (lf 9372026978707803340900) (lf 1843297) (lf 1843297)) (node (lf 3457325) (lf 999903577189629974) (lf 3457325) (lf 3457325))) (node (node (lf 10773348927598900822020) (lf 1080949679992668188) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 129207314800843) (lf 918836583665827898) (lf 129207314800843) (lf 129207314800843)) (node (lf 9076870067985174806694) (lf 5903651732698609958920) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359067) (lf 7231979448788838760480) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138821) (lf 3359079) (lf 7969849213937586257956) (lf 1138821)) (node (lf 1324114368157466630) (lf 11544100908) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 114362968260748) (lf 8634058113476532584506) (lf 114362968260748) (lf 114362968260748)) (node (lf 130857655943338) (lf 7305658325498614562824) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 112710479126669) (lf 11543085067) (lf 7305793455477668479024) (lf 112710479126669)) (node (lf 132503030800529) (lf 1008922876038611028) (lf 132503030800529) (lf 132503030800529)) (node (lf 14698602707) (lf 1053954470104891464) (lf 14698602707) (lf 14698602707)) (node (lf 2023543) (lf 6051252709085342334988) (lf 2023543) (lf 2023543))) (node (node (lf 10182981046450943836164) (lf 16107233392) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12550758555) (lf 8412679162496524402732) (lf 12550758555) (lf 12550758555)) (node (lf 12765696389844702937114) (lf 8634085149367948017748) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3244303) (lf 7674566191972782178324) (lf 3244303) (lf 3244303))) (node (node (lf 2080595991) (lf 837761900137103388) (lf 2080595991) (lf 2080595991)) (node (lf 1026937276495052932) (lf 9371972909123995729972) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7181475939) (lf 855777395541000234) (lf 7181475939) (lf 7181475939)) (node (lf 3162431) (lf 1071978764487606294) (lf 3162431) (lf 3162431)))) (node (node (node (lf 2483101701) (lf 3441009) (lf 7453250308979743342630) (lf 2483101701)) (node (lf 11879653543) (lf 1026919682362081332) (lf 11879653543) (lf 11879653543)) (node (lf 14966989007) (lf 15704342600) (lf 14966989007) (lf 14966989007)) (node (lf 69826572574823) (lf 8781505937789120135176) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 9961593097067841011718) (lf 954863185621057590) (lf 7674755366246876266558) (lf 9961593097067841011718)) (node (lf 12148170899) (lf 1035953269895905380) (lf 12148170899) (lf 12148170899)) (node (lf 118761551708356) (lf 1035947767908483144) (lf 118761551708356) (lf 118761551708356)) (node (lf 16577650871) (lf 7969741114352389636108) (lf 16577650871) (lf 16577650871))) (node (node (lf 84023517546408279781031942) (lf 126452897726536) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1432179320012849182) (lf 8855491092258906521644) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 53332690001999) (lf 8634085150467459645526) (lf 53332690001999) (lf 53332690001999)) (node (lf 3277083) (lf 8191327227616722354196) (lf 3277083) (lf 3277083))) (node (node (lf 10805829789) (lf 8043591149838238384156) (lf 10805829789) (lf 10805829789)) (node (lf 1035941177349128326) (lf 1035927976699035702) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 107598678076771388835266596) (lf 972891876573773904) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3424585) (lf 8781415875692177211418) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13221798021) (lf 3416479) (lf 7674737338654227218470) (lf 13221798021)) (node (lf 129205167022243) (lf 918836589839876154) (lf 129205167022243) (lf 129205167022243)) (node (lf 62127843418185) (lf 123159664394326) (lf 62127843418185) (lf 62127843418185)) (node (lf 1144046262788374734) (lf 8191327221019652587528) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 2214731785) (lf 954865381221548043) (lf 7969903275824812474438) (lf 2214731785)) (node (lf 12148056213) (lf 102266124582956) (lf 12148056213) (lf 12148056213)) (node (lf 103367511432038939215052822) (lf 1144042956669141064) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204310388927) (lf 7969849200743446724620) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 120407194837147) (lf 1035944471856726100) (lf 120407194837147) (lf 120407194837147)) (node (lf 97322144410151951708749891) (lf 954862082686779444) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 122610245099727) (lf 8855464099248444571744) (lf 122610245099727) (lf 122610245099727)) (node (lf 3162407) (lf 999890383049900054) (lf 3162407) (lf 3162407))) (node (node (lf 11476983971) (lf 123155772080156) (lf 11476983971) (lf 11476983971)) (node (lf 12101460473106039095304) (lf 9371972910223507357750) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16577847527) (lf 5903624711100845686792) (lf 16577847527) (lf 16577847527)) (node (lf 3424597) (lf 7674755346455666966554) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11342585993) (lf 1053928081825431563) (lf 7674701312056231444522) (lf 11342585993)) (node (lf 11879686315) (lf 16107503728) (lf 11879686315) (lf 11879686315)) (node (lf 1080978823360118928) (lf 126459138850916) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1007715) (lf 765688905285681164) (lf 1007715) (lf 1007715))) (node (node (lf 7674638256168252833928) (lf 14362402902) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 135252212596902) (lf 1035922479140896812) (lf 135252212596902) (lf 135252212596902)) (node (lf 53332287332425) (lf 8855464088253328293964) (lf 53332287332425) (lf 53332287332425)) (node (lf 3318163) (lf 8781650055176219508748) (lf 3318163) (lf 3318163))) (node (node (lf 1279039888305586188) (lf 1080983766665396314) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 55530505183301) (lf 8412670159695316156468) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332287299617) (lf 909801899774525448) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244337) (lf 936856480001851414) (lf 3244337) (lf 3244337))) (node (node (lf 125905692565667) (lf 8412670146501176623132) (lf 125905692565667) (lf 125905692565667)) (node (lf 8634058124478226456714) (lf 1035930175722291258) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1892521) (lf 7453178234893030866952) (lf 1892521) (lf 1892521)) (node (lf 3490139) (lf 7969849211738563002400) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 155653) (lf 3408225) (lf 7969885240535582031904) (lf 155653)) (node (lf 125905424130181) (lf 8855419025868775440412) (lf 125905424130181) (lf 125905424130181)) (node (lf 44535388921869) (lf 8412634134196832010298) (lf 44535388921869) (lf 44535388921869)) (node (lf 131956832239784) (lf 7453205256490795139080) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 352267) (lf 11275395144) (lf 7453376411968333201450) (lf 352267)) (node (lf 97318390243469) (lf 123156577386568) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107603027) (lf 131956831289446) (lf 6107603027) (lf 6107603027)) (node (lf 111830139851395718072385586) (lf 6051225687487578062860) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5570256915) (lf 15033491552) (lf 5570256915) (lf 5570256915)) (node (lf 2555958) (lf 7896125292435443646508) (lf 2555958) (lf 2555958)) (node (lf 15101272279) (lf 9372026965513663807564) (lf 15101272279) (lf 15101272279)) (node (lf 3227913) (lf 7010456383720266088468) (lf 3227913) (lf 3227913))) (node (node (lf 10537361549) (lf 1080987063388209163) (lf 10537361549) (lf 10537361549)) (node (lf 97926681079912863791333380) (lf 8634040095779488186420) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025179345) (lf 882786899080019988) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522869) (lf 972886377069330454) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597575) (lf 3359083) (lf 7969876235535350530084) (lf 1597575)) (node (lf 127005875314855) (lf 1008900885806055468) (lf 127005875314855) (lf 127005875314855)) (node (lf 5436465223) (lf 8634103149472806371386) (lf 5436465223) (lf 5436465223)) (node (lf 7315742797) (lf 7453250292487068925960) (lf 7315742797) (lf 7315742797))) (node (node (lf 6346382602072256233604) (lf 12080021515) (lf 8191246178216592326704) (lf 6346382602072256233604)) (node (lf 131953274978448) (lf 981902377785966678) (lf 131953274978448) (lf 131953274978448)) (node (lf 8043744303020015894674) (lf 1026937269984591944) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986798647) (lf 7231844329804901122060) (lf 7986798647) (lf 7986798647))) (node (node (lf 12147990677) (lf 112155286896647) (lf 12147990677) (lf 12147990677)) (node (lf 1532085) (lf 8634058105779951190060) (lf 1532085) (lf 1532085)) (node (lf 122610245001371) (lf 8855473099850629562452) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195157) (lf 7010510426915794632724) (lf 3195157) (lf 3195157))) (node (node (lf 6375858207) (lf 963862689703706652) (lf 6375858207) (lf 6375858207)) (node (lf 56630151028807) (lf 12214403126) (lf 56630151028807) (lf 56630151028807)) (node (lf 15369789603) (lf 936853183950094398) (lf 15369789603) (lf 15369789603)) (node (lf 3547567) (lf 7231844337501482516506) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 3391859) (lf 7453340380972290916390) (lf 2483200005)) (node (lf 11879653513) (lf 100066833006646) (lf 11879653513) (lf 11879653513)) (node (lf 14966972615) (lf 131955086458956) (lf 14966972615) (lf 14966972615)) (node (lf 13503584177088541540430) (lf 8191237149027105013768) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 1302667) (lf 1008906381418037302) (lf 8191327250706466537534) (lf 1302667)) (node (lf 12550824083) (lf 1144040760464621670) (lf 12550824083) (lf 12550824083)) (node (lf 52232775721043) (lf 1053965465221333064) (lf 52232775721043) (lf 52232775721043)) (node (lf 1007707) (lf 7453250294686092181516) (lf 1007707) (lf 1007707))) (node (node (lf 10738630792) (lf 139647037456456) (lf 10738630792) (lf 10738630792)) (node (lf 140200551866527) (lf 8855274923874838855732) (lf 140200551866527) (lf 140200551866527)) (node (lf 69825364451359) (lf 9371972927815693402198) (lf 69825364451359) (lf 69825364451359)) (node (lf 3522845) (lf 999883785980035094) (lf 3522845) (lf 3522845))) (node (node (lf 15100813457) (lf 8412535038512355262492) (lf 15100813457) (lf 15100813457)) (node (lf 48933166964805) (lf 7896161326730020814902) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892455) (lf 5682227753418909384712) (lf 1892455) (lf 1892455)) (node (lf 3244363) (lf 7305766421785276301338) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1122439) (lf 3359103) (lf 7969903258232626429990) (lf 1122439)) (node (lf 1053944578863022218) (lf 1080966176425508922) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 101553310987325458780586000) (lf 139652339056726) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 62129722499121) (lf 6124985642184786214924) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5436219409) (lf 1080966174210916410) (lf 8781587036667273412678) (lf 5436219409)) (node (lf 4228309031) (lf 123156845821996) (lf 4228309031) (lf 4228309031)) (node (lf 135804653068487) (lf 8634031101774372962380) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204243140798) (lf 7674728317161321299980) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 6862900449933387776138) (lf 981902372551442443) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13624729795) (lf 1053941275965325364) (lf 13624729795) (lf 13624729795)) (node (lf 140202699579551) (lf 8855491120846208843872) (lf 140202699579551) (lf 140202699579551)) (node (lf 3326247) (lf 891809487940616214) (lf 3326247) (lf 3326247))) (node (node (lf 8338730055520019054755) (lf 139648446742556) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291179273090748661770) (lf 117660227125306) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15503777959) (lf 882780298318888968) (lf 15503777959) (lf 15503777959)) (node (lf 3408215) (lf 8191327230915257237530) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 286731) (lf 3514795) (lf 7453250307880231714852) (lf 286731)) (node (lf 8412526040113757855906) (lf 8486529180390187106332) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12249124496039062568972) (lf 8043735281518988918842) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 109412288176133265261609002) (lf 7231862342004387381256) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1400971) (lf 123156577706080) (lf 7969930282029413957674) (lf 1400971)) (node (lf 1450033) (lf 139649252048968) (lf 1450033) (lf 1450033)) (node (lf 5839151171) (lf 139654083887216) (lf 5839151171) (lf 5839151171)) (node (lf 1859795) (lf 7231817308207136849932) (lf 1859795) (lf 1859795))) (node (node (lf 12013756563) (lf 15301640203) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957909034) (lf 8855355984270085161004) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101272277) (lf 8634040113371674230868) (lf 15101272277) (lf 15101272277)) (node (lf 3178765) (lf 7674539170375017906196) (lf 3178765) (lf 3178765))) (node (node (lf 10537312397) (lf 1080989263955099748) (lf 10537312397) (lf 10537312397)) (node (lf 125908377247941) (lf 8412724202890844700724) (lf 125908377247941) (lf 125908377247941)) (node (lf 123709958062288) (lf 909811795379175450) (lf 123709958062288) (lf 123709958062288)) (node (lf 3309881) (lf 972888576092618774) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1335443) (lf 3162479) (lf 7674755351953225105444) (lf 1335443)) (node (lf 8486322021408760414342) (lf 1144008874627416108) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6375989323) (lf 13690830920) (lf 6375989323) (lf 6375989323)) (node (lf 7584194605) (lf 7674638242969750470664) (lf 7584194605) (lf 7584194605))) (node (node (lf 7527046286980775231620) (lf 1144013269854748683) (lf 7674728344649111994430) (lf 7527046286980775231620)) (node (lf 3557187619) (lf 1080981569588297814) (lf 3557187619) (lf 3557187619)) (node (lf 12544308436063486623812) (lf 1144030862041055304) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023639) (lf 8781370831999322030092) (lf 2023639) (lf 2023639))) (node (node (lf 14295670933) (lf 116553870278663) (lf 14295670933) (lf 14295670933)) (node (lf 1482909) (lf 8855446056262632734764) (lf 1482909) (lf 1482909)) (node (lf 122060489179290) (lf 9372026969911710318676) (lf 122060489179290) (lf 122060489179290)) (node (lf 3227927) (lf 8191210134026410508308) (lf 3227927) (lf 3227927))) (node (node (lf 12819095707) (lf 1144006674798854172) (lf 12819095707) (lf 12819095707)) (node (lf 56630687948871) (lf 123157516910646) (lf 56630687948871) (lf 56630687948871)) (node (lf 15772442819) (lf 936856482887630916) (lf 15772442819) (lf 15772442819)) (node (lf 3162439) (lf 7453223280784909303834) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074084997) (lf 3539315) (lf 8781505954281794551846) (lf 11074084997)) (node (lf 10994520700901422022666) (lf 1026920781873709110) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1712209) (lf 123159530176596) (lf 1712209) (lf 1712209)) (node (lf 140203907735783) (lf 7969885227341442498568) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1695903) (lf 1035927979182309430) (lf 8191246189211708604484) (lf 1695903)) (node (lf 3557187605) (lf 8412526040109193527340) (lf 3557187605) (lf 3557187605)) (node (lf 48934106488855) (lf 1053967664244621384) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089087) (lf 7674638245168773726220) (lf 2089087) (lf 2089087))) (node (node (lf 14496825480) (lf 1080976068271767559) (lf 14496825480) (lf 14496825480)) (node (lf 139650796044446) (lf 123157382692916) (lf 139650796044446) (lf 139650796044446)) (node (lf 105785658228184424664121374) (lf 8412724223781565628506) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277089) (lf 855774093314916374) (lf 3277089) (lf 3277089))) (node (node (lf 2885984291) (lf 8855274910680699322396) (lf 2885984291) (lf 2885984291)) (node (lf 48933166964745) (lf 8412679167994082541622) (lf 48933166964745) (lf 48933166964745)) (node (lf 13208400242012121219142) (lf 6493884492663606050824) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490125) (lf 8191210137324945391642) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1188959098322862084) (lf 3473791) (lf 8191291208715307974694) (lf 1188959098322862084)) (node (lf 24741897609229) (lf 14228455508) (lf 24741897609229) (lf 24741897609229)) (node (lf 132505178595533) (lf 131956025983066) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175194321) (lf 7231790286609372577804) (lf 16175194321) (lf 16175194321))) (node (node (lf 14026940557) (lf 589835) (lf 8191327257303536304202) (lf 14026940557)) (node (lf 7986405399) (lf 131952938975276) (lf 7986405399) (lf 7986405399)) (node (lf 1108004270019068102) (lf 9371909871923351961676) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3187075) (lf 7674737324360576057356) (lf 3187075) (lf 3187075))) (node (node (lf 8043618172539877081226) (lf 1026938371845161046) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15235375299) (lf 8412634130898297126964) (lf 15235375299) (lf 15235375299)) (node (lf 9371954918371161129118) (lf 9371981942711529554020) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3260715) (lf 909831583300042774) (lf 3260715) (lf 3260715))) (node (node (lf 55528894275589) (lf 1026906483658915868) (lf 55528894275589) (lf 55528894275589)) (node (lf 120410282221763) (lf 126456320278586) (lf 120410282221763) (lf 120410282221763)) (node (lf 135805726941351) (lf 972852292208476168) (lf 135805726941351) (lf 135805726941351)) (node (lf 3178841) (lf 7453232291282698944544) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 548899) (lf 3457381) (lf 7231979450987862016036) (lf 548899)) (node (lf 8412526040113757855876) (lf 8634112140179386712092) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 114912724033677) (lf 8412679170193105797178) (lf 114912724033677) (lf 114912724033677)) (node (lf 129207851638955) (lf 6272640657369000624136) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 81000833945388945089052676) (lf 126455112622182) (lf 7969849220534656024624) (lf 81000833945388945089052676)) (node (lf 167133284016144) (lf 1026932876501614668) (lf 167133284016144) (lf 167133284016144)) (node (lf 14698586323) (lf 1008918473160097864) (lf 14698586323) (lf 14698586323)) (node (lf 958565) (lf 7969687071156861091852) (lf 958565) (lf 958565))) (node (node (lf 46731190509573) (lf 15704342539) (lf 46731190509573) (lf 46731190509573)) (node (lf 12819325083) (lf 8486457131592242069548) (lf 12819325083) (lf 12819325083)) (node (lf 52232909840411) (lf 9371927890719907987540) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293453) (lf 7231844334202947633172) (lf 3293453) (lf 3293453))) (node (node (lf 2214846487) (lf 774711505353801756) (lf 2214846487) (lf 2214846487)) (node (lf 1026937276964839618) (lf 8486529193584326639668) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 123709555343520) (lf 909818392046288934) (lf 123709555343520) (lf 123709555343520)) (node (lf 3473723) (lf 999913472794427414) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1089541) (lf 3342703) (lf 8191327236412815376420) (lf 1089541)) (node (lf 92919941079177) (lf 954862088324022324) (lf 92919941079177) (lf 92919941079177)) (node (lf 7449862223) (lf 15033172040) (lf 7449862223) (lf 7449862223)) (node (lf 1957999) (lf 7674701293364533772296) (lf 1957999) (lf 1957999))) (node (node (lf 253963) (lf 12214951990) (lf 7969885257028256448574) (lf 253963)) (node (lf 12282405043) (lf 1053965469382164576) (lf 12282405043) (lf 12282405043)) (node (lf 119311307530437) (lf 1053959967663112264) (lf 119311307530437) (lf 119311307530437)) (node (lf 17114783927) (lf 7674584201973245181964) (lf 17114783927) (lf 17114783927))) (node (node (lf 10256777031044682629126) (lf 119856096297032) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 34638576148511) (lf 9371972904725949218860) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332690034775) (lf 9371927891819419615318) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162395) (lf 7969876226739257507860) (lf 3162395) (lf 3162395))) (node (node (lf 1297054836638056464) (lf 8633850931400998748188) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 98531217821735768159698950) (lf 131953610063926) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13134604257418382426180) (lf 1071965570817966150) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3293511) (lf 7453250302382673575962) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 7969876236634862157862) (lf 13221601413)) (node (lf 10994736881380117200906) (lf 1144014372185554998) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 62127843434569) (lf 131955623329876) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203773452495) (lf 8781559980984648679432) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 2214731789) (lf 102263641669690) (lf 8191291225207982391364) (lf 2214731789)) (node (lf 12148170917) (lf 7822239236948668891180) (lf 12148170917) (lf 12148170917)) (node (lf 103367511432038939215151174) (lf 1080990361923141704) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 14093884496544902398014) (lf 7305766414088694906892) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 85232590831888008332066826) (lf 1008922874092453972) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4765294659) (lf 131953475846196) (lf 4765294659) (lf 4765294659)) (node (lf 140202833862875) (lf 9371999951612480929882) (lf 140202833862875) (lf 140202833862875)) (node (lf 3195173) (lf 909818389160312854) (lf 3195173) (lf 3195173))) (node (node (lf 11476967587) (lf 116558702215196) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852041) (lf 8486529194683838267446) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911075) (lf 7674476113383164837896) (lf 16040911075) (lf 16040911075)) (node (lf 3342673) (lf 7674737332057157451802) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1188989885118226438) (lf 10469212171) (lf 7453277332776530870314) (lf 1188989885118226438)) (node (lf 59926672416805) (lf 15302197348) (lf 59926672416805) (lf 59926672416805)) (node (lf 132505178579089) (lf 128657893703776) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507124760752) (lf 7969660049559096819724) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 11879587985) (lf 14227767307) (lf 8781650096957661364312) (lf 11879587985)) (node (lf 104465887019174) (lf 963864884029227052) (lf 104465887019174) (lf 104465887019174)) (node (lf 53332287348821) (lf 9371954907919625748556) (lf 53332287348821) (lf 53332287348821)) (node (lf 3252619) (lf 8191291194421656813580) (lf 3252619) (lf 3252619))) (node (node (lf 15944730714125) (lf 1144031961552699403) (lf 15944730714125) (lf 15944730714125)) (node (lf 46734412128323) (lf 9371864822732938641460) (lf 46734412128323) (lf 46734412128323)) (node (lf 53332690018385) (lf 855758703843328008) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522861) (lf 1071961172301299734) (lf 3522861) (lf 3522861))) (node (node (lf 95119098552483) (lf 8265060165114212745244) (lf 95119098552483) (lf 95119098552483)) (node (lf 129207314768067) (lf 954865381221662778) (lf 129207314768067) (lf 129207314768067)) (node (lf 1892581) (lf 6272586614173472079880) (lf 1892581) (lf 1892581)) (node (lf 3391835) (lf 7305766425083811184672) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204357) (lf 3408231) (lf 8191210142822503530532) (lf 1204357)) (node (lf 1324114369164140550) (lf 94569274867756) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 112713499443340) (lf 9371927876426256826426) (lf 112713499443340) (lf 112713499443340)) (node (lf 129207784521898) (lf 7453232278088559411208) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 112711552868493) (lf 11543863340) (lf 7674728336952530599984) (lf 112711552868493)) (node (lf 97318323159184) (lf 1026937274548125780) (lf 97318323159184) (lf 97318323159184)) (node (lf 14430134467) (lf 1080976068271767624) (lf 14430134467) (lf 14430134467)) (node (lf 8523800679) (lf 6125039685380314759180) (lf 8523800679) (lf 8523800679))) (node (node (lf 10182981059645083369476) (lf 16107044875) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 105015911276699) (lf 8634040091381441675308) (lf 105015911276699) (lf 105015911276699)) (node (lf 12765696388194831515674) (lf 8634103163766457532500) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3260687) (lf 7231862348601457147924) (lf 3260687) (lf 3260687))) (node (node (lf 4228112411) (lf 11275567132) (lf 4228112411) (lf 4228112411)) (node (lf 1026937276964839556) (lf 8855473082258443518004) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7181492323) (lf 882798993707925546) (lf 7181492323) (lf 7181492323)) (node (lf 3211583) (lf 6051252716781923729434) (lf 3211583) (lf 3211583)))) (node (node (node (lf 4630585349) (lf 3457393) (lf 7010555472807673069606) (lf 4630585349)) (node (lf 11342766217) (lf 1035926881616838708) (lf 11342766217) (lf 11342766217)) (node (lf 16040730831) (lf 16107044936) (lf 16040730831) (lf 16040730831)) (node (lf 62129856897103) (lf 7305793433487435923464) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1187979) (lf 954863185889493046) (lf 7969903271426765963326) (lf 1187979)) (node (lf 12550856883) (lf 1053967668405420132) (lf 12550856883) (lf 12550856883)) (node (lf 118761551708308) (lf 1053962166686400584) (lf 118761551708308) (lf 118761551708308)) (node (lf 2023641) (lf 8191102043237306908684) (lf 2023641) (lf 2023641))) (node (node (lf 10805747849) (lf 128651921014856) (lf 10805747849) (lf 10805747849)) (node (lf 11732696719070832541726) (lf 9371999926323713490988) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 69825498701911) (lf 8855446079352376918102) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293467) (lf 792718200033984534) (lf 3293467) (lf 3293467))) (node (node (lf 15100813471) (lf 8264952078723155656732) (lf 15100813471) (lf 15100813471)) (node (lf 1035945575395639430) (lf 1080963973643829302) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13134604257418382180388) (lf 972891876976427088) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3457353) (lf 7305703371390492999706) (lf 3457353) (lf 3457353)))) (node (node (node (lf 73735) (lf 3441021) (lf 7969885243834116915238) (lf 73735)) (node (lf 837764100167843978) (lf 963872586113663034) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 62128917192781) (lf 125358687682646) (lf 62128917192781) (lf 62128917192781)) (node (lf 1144046262788341966) (lf 666609712141336588) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 3288473609) (lf 963872580610506763) (lf 8191264204709729747014) (lf 3288473609)) (node (lf 99517749035156) (lf 9371783753541599313964) (lf 99517749035156) (lf 99517749035156)) (node (lf 119311441748167) (lf 1144046255204073544) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204310257855) (lf 8191210129628363997196) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 120407060603027) (lf 1053958870097805396) (lf 120407060603027) (lf 120407060603027)) (node (lf 13356277955) (lf 963869282075738164) (lf 13356277955) (lf 13356277955)) (node (lf 140202699612375) (lf 9371972933313251541088) (lf 140202699612375) (lf 140202699612375)) (node (lf 3211559) (lf 1071947978161569814) (lf 3211559) (lf 3211559))) (node (node (lf 12013854883) (lf 125354795368476) (lf 12013854883) (lf 12013854883)) (node (lf 12101460473106039078920) (lf 8634112154473037873206) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16040911047) (lf 7453151213295266594824) (lf 16040911047) (lf 16040911047)) (node (lf 3473749) (lf 7969903251635556663322) (lf 3473749) (lf 3473749)))) (node (node (node (lf 756683911430455428) (lf 100066833522742) (lf 7969849217236121141290) (lf 756683911430455428)) (node (lf 11611234469) (lf 17047027838) (lf 11611234469) (lf 11611234469)) (node (lf 1080987069898670224) (lf 128658162139236) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1007699) (lf 855760899175268364) (lf 1007699) (lf 1007699))) (node (node (lf 1204243) (lf 14362001419) (lf 1204243) (lf 1204243)) (node (lf 135252682399910) (lf 1053936877918814252) (lf 135252682399910) (lf 135252682399910)) (node (lf 1549291054346977364) (lf 9371972922318135263308) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 3350935) (lf 855765297221779476) (lf 3350935) (lf 3350935))) (node (node (lf 88521223397525) (lf 1144034160575987723) (lf 88521223397525) (lf 88521223397525)) (node (lf 55531042054213) (lf 8486457135990288580660) (lf 55531042054213) (lf 55531042054213)) (node (lf 1585320401457315920) (lf 666609718516678668) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309873) (lf 972885277557686294) (lf 3309873) (lf 3309873))) (node (node (lf 125906229436579) (lf 8855392004271011168284) (lf 125906229436579) (lf 125906229436579)) (node (lf 8634058123378647646346) (lf 1053944574500208698) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1974501) (lf 7674539163777948139528) (lf 1974501) (lf 1974501)) (node (lf 3162463) (lf 8191210140623480274976) (lf 3162463) (lf 3162463)))))) (node (node (node (node (node (lf 286725) (lf 3440993) (lf 7010510435711887654948) (lf 286725)) (node (lf 125905692565637) (lf 8412724189696705167388) (lf 125905692565637) (lf 125905692565637)) (node (lf 42336231399437) (lf 8855355991966666555450) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925227) (lf 7674566185375712411656) (lf 1925227) (lf 1925227))) (node (node (lf 614411) (lf 11275427912) (lf 7674737340853250474026) (lf 614411)) (node (lf 11879686285) (lf 125355600674888) (lf 11879686285) (lf 11879686285)) (node (lf 5704933443) (lf 139653412798566) (lf 5704933443) (lf 5704933443)) (node (lf 2023651) (lf 6125012663782550487052) (lf 2023651) (lf 2023651))) (node (node (lf 10403094675) (lf 15033171979) (lf 10403094675) (lf 10403094675)) (node (lf 2555956) (lf 8412634126500250615852) (lf 2555956) (lf 2555956)) (node (lf 15101272279) (lf 8043744303011894837332) (lf 15101272279) (lf 15101272279)) (node (lf 3260681) (lf 7231817312605183361044) (lf 3260681) (lf 3260681))) (node (node (lf 88521223348365) (lf 1080987065200279648) (lf 88521223348365) (lf 88521223348365)) (node (lf 117111747289283) (lf 8855401024664405458996) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025179297) (lf 104461456883734) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178809) (lf 999907975236206614) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1204363) (lf 3391851) (lf 7674737337554715590692) (lf 1204363)) (node (lf 127005875298467) (lf 1026915284315570220) (lf 127005875298467) (lf 127005875298467)) (node (lf 6376005711) (lf 8855464078357723643962) (lf 6376005711) (lf 6376005711)) (node (lf 7315742765) (lf 7674611221371986198536) (lf 7315742765) (lf 7315742765))) (node (node (lf 7526974222789667537028) (lf 981883680853491723) (lf 7969930285327948841008) (lf 7526974222789667537028)) (node (lf 1466419) (lf 1008923975550238806) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 1035944469373550664) (lf 1744981) (lf 1744981)) (node (lf 7986667575) (lf 7305631306099873546252) (lf 7986667575) (lf 7986667575))) (node (node (lf 14295474325) (lf 112159246352456) (lf 14295474325) (lf 14295474325)) (node (lf 1532077) (lf 8412724198492798189612) (lf 1532077) (lf 1532077)) (node (lf 120410684874907) (lf 9371981933915436531796) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227925) (lf 7453232284685629177876) (lf 3227925) (lf 3227925))) (node (node (lf 10805829787) (lf 1008898685977493532) (lf 10805829787) (lf 10805829787)) (node (lf 56630687899719) (lf 116560447045686) (lf 56630687899719) (lf 56630687899719)) (node (lf 15772475619) (lf 972881980969123902) (lf 15772475619) (lf 15772475619)) (node (lf 3457347) (lf 7305631313796454940698) (lf 3457347) (lf 3457347)))) (node (node (node (lf 4630814725) (lf 3424627) (lf 7674701309857208188966) (lf 4630814725)) (node (lf 792726454291169416) (lf 954863187835650102) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 16040714439) (lf 139651667968076) (lf 16040714439) (lf 16040714439)) (node (lf 132507192090855) (lf 8781532959386884407304) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1695883) (lf 1026920779659116598) (lf 8781623061066245931070) (lf 1695883)) (node (lf 6863008549520194945170) (lf 1080992564704575594) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48934106587159) (lf 1080987063388209224) (lf 48934106587159) (lf 48934106587159)) (node (lf 1007675) (lf 7674611223571009454092) (lf 1007675) (lf 1007675))) (node (node (lf 118757994430600) (lf 139646433034251) (lf 118757994430600) (lf 118757994430600)) (node (lf 140200551833759) (lf 12080185396) (lf 140200551833759) (lf 140200551833759)) (node (lf 69825364418639) (lf 8634112172065223917654) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178785) (lf 855771894291628054) (lf 3178785) (lf 3178785))) (node (node (lf 1008894837821505680) (lf 8855256896282189807644) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 40136939708425) (lf 8412670160794827784246) (lf 40136939708425) (lf 40136939708425)) (node (lf 61029808365607) (lf 5903588682303826657288) (lf 61029808365607) (lf 61029808365607)) (node (lf 3293515) (lf 7453340374375221149722) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1368199) (lf 3383707) (lf 8191264187117543702566) (lf 1368199)) (node (lf 1417261) (lf 1144016571208810554) (lf 1417261) (lf 1417261)) (node (lf 101553901283135817486237712) (lf 125358956118106) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1657386792662171728) (lf 6272559594774731063308) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 9731940489) (lf 1080966174479351866) (lf 8191327255104513048646) (lf 9731940489)) (node (lf 4228309015) (lf 125355869110316) (lf 4228309015) (lf 4228309015)) (node (lf 9076798002144061571270) (lf 8855392030659290234956) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140203706269886) (lf 7969876222341210996748) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 8043492070650799079562) (lf 1008923973335646294) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14161600707) (lf 1080962874132201524) (lf 14161600707) (lf 14161600707)) (node (lf 9371954918371161194702) (lf 9372026976508780085344) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3162411) (lf 909823886718533654) (lf 3162411) (lf 3162411))) (node (node (lf 1351717) (lf 918820090991411228) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385788735498) (lf 119859250413626) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407143526599) (lf 891787497707847688) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424599) (lf 8781650062872800903194) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548875) (lf 3375461) (lf 7674611236765148987428) (lf 548875)) (node (lf 8412490009117514285188) (lf 8634103132980131954716) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12249124497688531337228) (lf 8412670162993851039802) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 131407411962059) (lf 7305649318299359805448) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1663115) (lf 125355600961636) (lf 7231979457584931782704) (lf 1663115)) (node (lf 167129056116752) (lf 954875282463555660) (lf 167129056116752) (lf 167129056116752)) (node (lf 5839151123) (lf 954875276826345544) (lf 5839151123) (lf 5839151123)) (node (lf 1859763) (lf 7305604284502109274124) (lf 1859763) (lf 1859763))) (node (node (lf 14161240211) (lf 15301959780) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751532957909018) (lf 9371864818334892130348) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1777877) (lf 9371909876321398472788) (lf 1777877) (lf 1777877)) (node (lf 3195149) (lf 6051252713483388846100) (lf 3195149) (lf 3195149))) (node (node (lf 720662262378037388) (lf 1080990363466727526) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 117111747289221) (lf 8486511179185817124916) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709958062240) (lf 882793496149786656) (lf 123709958062240) (lf 123709958062240)) (node (lf 3359035) (lf 999910174259494934) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597587) (lf 3244399) (lf 8191264186018032074788) (lf 1597587)) (node (lf 1035927981128999046) (lf 819754099502661684) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 7449731147) (lf 14227767368) (lf 7449731147) (lf 7449731147)) (node (lf 7315693645) (lf 7231979435594699227144) (lf 7315693645) (lf 7315693645))) (node (node (lf 139275) (lf 837769595577647158) (lf 7969876249829001691198) (lf 139275)) (node (lf 3557187603) (lf 1144031964371599446) (lf 3557187603) (lf 3557187603)) (node (lf 12544308436063486623764) (lf 1008923970718318664) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2023607) (lf 6125057699778824273932) (lf 2023607) (lf 2023607))) (node (node (lf 117110136283269) (lf 116557292929096) (lf 117110136283269) (lf 117110136283269)) (node (lf 1417373) (lf 8486529189186280128556) (lf 1417373) (lf 1417373)) (node (lf 120410617757850) (lf 8412697199984778100822) (lf 120410617757850) (lf 120410617757850)) (node (lf 3277079) (lf 8781505944386189901844) (lf 3277079) (lf 3277079))) (node (node (lf 14966579355) (lf 8043555121041219354652) (lf 14966579355) (lf 14966579355)) (node (lf 98530627489893313900199942) (lf 125356540198966) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15772442787) (lf 936857581996605510) (lf 15772442787) (lf 15772442787)) (node (lf 3211591) (lf 6272640667264605274138) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221568645) (lf 3252619) (lf 7305793449980110340134) (lf 13221568645)) (node (lf 10994736873683535806474) (lf 1035927981128466486) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 53331750412365) (lf 125358553464916) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203907735759) (lf 8191246156226359771144) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 927828394321723526) (lf 1080963975187660854) (lf 8781541999571487998020) (lf 927828394321723526)) (node (lf 29140480991253) (lf 8633886968994110799916) (lf 29140480991253) (lf 29140480991253)) (node (lf 47834326425623) (lf 1080989262411497544) (lf 47834326425623) (lf 47834326425623)) (node (lf 69826438225983) (lf 7969786150348663422988) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1269787) (lf 1080976068271767563) (lf 1269787) (lf 1269787)) (node (lf 139650796011678) (lf 125356405981236) (lf 139650796011678) (lf 139650796011678)) (node (lf 105785658228184424395685918) (lf 8486529214475047567450) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3293473) (lf 909817289648668694) (lf 3293473) (lf 3293473))) (node (node (lf 2886000675) (lf 9371783744745506291740) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852101) (lf 8855401025763917086774) (lf 48933703852101) (lf 48933703852101)) (node (lf 13208400242012121219110) (lf 7231754255613330292744) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3178833) (lf 7453367395972985421850) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9740205138888510980100) (lf 3506559) (lf 8781587019075087368230) (lf 9740205138888510980100)) (node (lf 59926403964965) (lf 14362673238) (lf 59926403964965) (lf 59926403964965)) (node (lf 132506252353743) (lf 139652607492186) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194289) (lf 7305577262904345001996) (lf 16175194289) (lf 16175194289))) (node (node (lf 10805715081) (lf 13690830859) (lf 8191327260602071187536) (lf 10805715081)) (node (lf 34638307581975) (lf 139649520484396) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108007568621101254) (lf 8412724216084984234060) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3195139) (lf 7969885229540465754124) (lf 3195139) (lf 3195139))) (node (node (lf 1286173) (lf 1080981567373705302) (lf 1286173) (lf 1286173)) (node (lf 8338874188302428700867) (lf 8486421107193269551156) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9371954918370892693662) (lf 8855491123045232099428) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3309867) (lf 936853181466918934) (lf 3309867) (lf 3309867))) (node (node (lf 10773132750418740527108) (lf 1035913683047874588) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 129206375243971) (lf 128655343566906) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407143297191) (lf 999873890375352328) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211609) (lf 7010528447911373914144) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506533) (lf 7305766427282834440228) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 9371999917527620468764) (lf 1368103) (lf 1368103)) (node (lf 114362968260804) (lf 8855401027962940342330) (lf 114362968260804) (lf 114362968260804)) (node (lf 130857656139978) (lf 7010510420318724866056) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 81000834017446539126980612) (lf 128654135877738) (lf 8191210149419573297200) (lf 81000834017446539126980612)) (node (lf 97318390276241) (lf 1080976072030158924) (lf 97318390276241) (lf 97318390276241)) (node (lf 14295916739) (lf 1026932871938015304) (lf 14295916739) (lf 14295916739)) (node (lf 958549) (lf 8191048000041778364428) (lf 958549) (lf 958549))) (node (node (lf 46732801187861) (lf 15704612970) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824107) (lf 8634031084182186917932) (lf 12550824107) (lf 12550824107)) (node (lf 12765696389844703002698) (lf 8412724220483030745172) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3162383) (lf 7305631310497920057364) (lf 3162383) (lf 3162383))) (node (node (lf 4228128799) (lf 810740302372831260) (lf 4228128799) (lf 4228128799)) (node (lf 954875284410613892) (lf 8634103146174271488052) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1859683) (lf 909818392448942118) (lf 1859683) (lf 1859683)) (node (lf 3506491) (lf 1071971067906097174) (lf 3506491) (lf 3506491)))) (node (node (node (lf 872488965) (lf 3375473) (lf 8781623046772594769956) (lf 872488965)) (node (lf 11342766245) (lf 963869287578779700) (lf 11342766245) (lf 11342766245)) (node (lf 14027448523) (lf 15301640264) (lf 14027448523) (lf 14027448523)) (node (lf 62129856929895) (lf 7969849198544423469064) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 647179) (lf 100064618414134) (lf 8191246185913173721150) (lf 647179)) (node (lf 12550840499) (lf 1080987067146436704) (lf 12550840499) (lf 12550840499)) (node (lf 117112149942421) (lf 1080981565829988424) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781975) (lf 7010510422517748121612) (lf 16577781975) (lf 16577781975))) (node (node (lf 10256777044238822162438) (lf 123154631229512) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 69823216705591) (lf 8634112148975479734316) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690034767) (lf 8412724221582542372950) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195163) (lf 7969885233938512265236) (lf 3195163) (lf 3195163))) (node (node (lf 10625756950164884652048) (lf 9371720694350722990108) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 118211393151171) (lf 139650191573046) (lf 118211393151171) (lf 118211393151171)) (node (lf 13134604257418382426148) (lf 936859781019861066) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3342663) (lf 7674611231267590848538) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074183301) (lf 3375485) (lf 8191237165519779430438) (lf 11074183301)) (node (lf 129204227498147) (lf 12483625018) (lf 129204227498147) (lf 129204227498147)) (node (lf 62128917192783) (lf 139652204838996) (lf 62128917192783) (lf 62128917192783)) (node (lf 1144046262788374758) (lf 7969930263337716285448) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 3288473613) (lf 102259413696523) (lf 8191327254005001420868) (lf 3288473613)) (node (lf 12148170901) (lf 8412535047308448284716) (lf 12148170901) (lf 12148170901)) (node (lf 103367511432038939215151126) (lf 1144040757645852744) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14093884496544365527102) (lf 7453340366678639755276) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 85232590957989897477251082) (lf 1026937272333533268) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 5033730115) (lf 139650057355316) (lf 5033730115) (lf 5033730115)) (node (lf 123710025195679) (lf 8486529217773582450784) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227941) (lf 936839987327189014) (lf 3227941) (lf 3227941))) (node (node (lf 12013838499) (lf 117658213859356) (lf 12013838499) (lf 12013838499)) (node (lf 12101460473106039095364) (lf 8634103147273783115830) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15504007367) (lf 7969624018563054534664) (lf 15504007367) (lf 15504007367)) (node (lf 3375445) (lf 7969885237237047148570) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9731907717) (lf 10470121500) (lf 7231979454286396899370) (lf 9731907717)) (node (lf 11068532857727317475340) (lf 15436415078) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1080987069898670284) (lf 131956428636256) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1007735) (lf 8191020978444014092300) (lf 1007735) (lf 1007735))) (node (node (lf 14027071633) (lf 14228217940) (lf 14027071633) (lf 14027071633)) (node (lf 1107989974220161190) (lf 1008900880974020652) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 48934106603593) (lf 8486529206778466173004) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260675) (lf 8191327223218675843084) (lf 3260675) (lf 3260675))) (node (node (lf 18143888187405) (lf 1026940570868416602) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042021443) (lf 7896161325630509187124) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332690018337) (lf 882780302010253320) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178801) (lf 891820483057057814) (lf 3178801) (lf 3178801))) (node (node (lf 99517145063587) (lf 8412634117704157593628) (lf 99517145063587) (lf 99517145063587)) (node (lf 8043708269824413548682) (lf 981886979388538938) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1974503) (lf 7231817306008113594376) (lf 1974503) (lf 1974503)) (node (lf 3440987) (lf 7453340377673756033056) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1335429) (lf 3424615) (lf 8781505953182282924068) (lf 1335429)) (node (lf 10847144912192639614982) (lf 918828893258481708) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114362968211596) (lf 8412724206189379584058) (lf 114362968211596) (lf 114362968211596)) (node (lf 1071985919098699946) (lf 7674593206973476683784) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 112710479093893) (lf 94567328710700) (lf 7969876242132420296752) (lf 112710479093893)) (node (lf 131953275011240) (lf 1035944473802883156) (lf 131953275011240) (lf 131953275011240)) (node (lf 14430134419) (lf 963886874261880904) (lf 14430134419) (lf 14430134419)) (node (lf 8523800663) (lf 6272613637970259607564) (lf 8523800663) (lf 8523800663))) (node (node (lf 12147925139) (lf 17046757502) (lf 12147925139) (lf 12147925139)) (node (lf 105015911211163) (lf 8855401020266358947884) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584825607806998102042) (lf 8855464092651374805076) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3293455) (lf 7305649324896429572116) (lf 3293455) (lf 3293455))) (node (node (lf 6375596059) (lf 92369446305820) (lf 6375596059) (lf 6375596059)) (node (lf 1630279) (lf 9371981916323250487348) (lf 1630279) (lf 1630279)) (node (lf 6913024067) (lf 909820591069544490) (lf 6913024067) (lf 6913024067)) (node (lf 3277119) (lf 6125039693076896153626) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 7453277330577507614758) (lf 1409392645)) (node (lf 97318121808009) (lf 1080962877890625588) (lf 97318121808009) (lf 97318121808009)) (node (lf 13893198023) (lf 17046683720) (lf 13893198023) (lf 13893198023)) (node (lf 69826438324327) (lf 7453367386077380771848) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1187975) (lf 963870384875814966) (lf 7969930293024530235454) (lf 1187975)) (node (lf 12282388643) (lf 1080989266169692260) (lf 12282388643) (lf 12282388643)) (node (lf 117112082825364) (lf 1080983764853276744) (lf 117112082825364) (lf 117112082825364)) (node (lf 2015448) (lf 7010528436916257636364) (lf 2015448) (lf 2015448))) (node (node (lf 14563942549) (lf 128652189450312) (lf 14563942549) (lf 14563942549)) (node (lf 1432213954964668446) (lf 100067638165556) (lf 1432213954964668446) (lf 1432213954964668446)) (node (lf 53332690001951) (lf 9371954913417183887446) (lf 53332690001951) (lf 53332690001951)) (node (lf 3375389) (lf 855768595756695574) (lf 3375389) (lf 3375389))) (node (node (lf 10805813393) (lf 8486313007608072929308) (lf 10805813393) (lf 10805813393)) (node (lf 1035945575865442438) (lf 7822338321638029361206) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15369789605) (lf 999913474338046032) (lf 15369789605) (lf 15369789605)) (node (lf 3490121) (lf 7453277323980437848090) (lf 3490121) (lf 3490121)))) (node (node (node (lf 188423) (lf 3473789) (lf 8191246172719034187814) (lf 188423)) (node (lf 1053936882281627786) (lf 1008908582387449914) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 62128917192777) (lf 126458199326806) (lf 62128917192777) (lf 62128917192777)) (node (lf 1144045712696983758) (lf 5682263784414951669772) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 5435957257) (lf 981886979388424203) (lf 8781560015069509140550) (lf 5435957257)) (node (lf 1499191) (lf 11543314476) (lf 1499191) (lf 1499191)) (node (lf 122610110881991) (lf 8265096220299510841420) (lf 122610110881991) (lf 122610110881991)) (node (lf 140203773386943) (lf 8781505939988143390732) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 120407194820755) (lf 1053958868151468043) (lf 120407194820755) (lf 120407194820755)) (node (lf 13624713411) (lf 1008905279020531764) (lf 13624713411) (lf 13624713411)) (node (lf 122610245099679) (lf 8634112177562782056544) (lf 122610245099679) (lf 122610245099679)) (node (lf 3227943) (lf 855777391849848854) (lf 3227943) (lf 3227943))) (node (node (lf 15235080355) (lf 126454307012636) (lf 15235080355) (lf 15235080355)) (node (lf 1663051) (lf 9372026953419035902006) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 693629111150755848) (lf 16040911015) (lf 16040911015)) (node (lf 3490133) (lf 8191264180520473935898) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1138699) (lf 1376391) (lf 8781505956480817807402) (lf 1138699)) (node (lf 95119232770189) (lf 112161460944968) (lf 95119232770189) (lf 95119232770189)) (node (lf 1080987069898653840) (lf 131956697071716) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 811091) (lf 891789696731103244) (lf 811091) (lf 811091))) (node (node (lf 1543675923) (lf 14630469643) (lf 1543675923) (lf 1543675923)) (node (lf 1107989974220161190) (lf 1080958476085690412) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1549291054346977352) (lf 8634112166567665778764) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3482023) (lf 909808493555531796) (lf 3482023) (lf 3482023))) (node (node (lf 88521223397517) (lf 1035951068658057312) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042086981) (lf 8855392017465150701620) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457315872) (lf 666609718919331852) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3391797) (lf 999906875724562454) (lf 3391797) (lf 3391797))) (node (node (lf 95119098552453) (lf 8855401011470265925660) (lf 95119098552453) (lf 95119098552453)) (node (lf 8634058124478159274122) (lf 1080966172667084858) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175112361) (lf 8191047997842755108872) (lf 16175112361) (lf 16175112361)) (node (lf 3318163) (lf 7305793446681575456800) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 548869) (lf 3473761) (lf 7453232293481722200100) (lf 548869)) (node (lf 125906229436549) (lf 8486511165991677591580) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535388872717) (lf 9371864826031473524794) (lf 44535388872717) (lf 44535388872717)) (node (lf 61030076604459) (lf 6272631650169745866760) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1155211) (lf 116559507939412) (lf 7674755355251759988778) (lf 1155211)) (node (lf 11611185293) (lf 126455112319048) (lf 11611185293) (lf 11611185293)) (node (lf 5704933395) (lf 131957099724906) (lf 5704933395) (lf 5704933395)) (node (lf 2023635) (lf 6272586616372495335436) (lf 2023635) (lf 2023635))) (node (node (lf 12013707411) (lf 15301640199) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 8486421102795223040044) (lf 1531963) (lf 1531963)) (node (lf 1777879) (lf 8265105231896812109908) (lf 1777879) (lf 1777879)) (node (lf 3293449) (lf 7305604288900155785236) (lf 3293449) (lf 3293449))) (node (node (lf 10805813397) (lf 1144037459110920203) (lf 10805813397) (lf 10805813397)) (node (lf 125907840311491) (lf 8412697181293080428596) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025113761) (lf 765696606900404250) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227961) (lf 1071965570347876374) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1335435) (lf 3441003) (lf 7969885242734605287460) (lf 1335435)) (node (lf 819747502366670982) (lf 1035922483570327596) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 7449747535) (lf 9371999934020294885434) (lf 7449747535) (lf 7449747535)) (node (lf 7584194661) (lf 7231916385199915925512) (lf 7584194661) (lf 7584194661))) (node (node (lf 7527046280383705464964) (lf 1053941275965161483) (lf 8781623053369664536624) (lf 7527046280383705464964)) (node (lf 3691421747) (lf 1026938374059753558) (lf 3691421747) (lf 3691421747)) (node (lf 46734814781461) (lf 1053958868151468104) (lf 46734814781461) (lf 46734814781461)) (node (lf 2089207) (lf 7453205258689818394636) (lf 2089207) (lf 2089207))) (node (node (lf 12147925125) (lf 112155286896651) (lf 12147925125) (lf 12147925125)) (node (lf 1532061) (lf 8486511174787770613804) (lf 1532061) (lf 1532061)) (node (lf 122060489244874) (lf 8855491114249139077204) (lf 122060489244874) (lf 122060489244874)) (node (lf 3162391) (lf 7453250299084138692628) (lf 3162391) (lf 3162391))) (node (node (lf 12819112095) (lf 1026913084487008284) (lf 12819112095) (lf 12819112095)) (node (lf 47834057990211) (lf 117659958689846) (lf 47834057990211) (lf 47834057990211)) (node (lf 15504007363) (lf 999903578733396030) (lf 15504007363) (lf 15504007363)) (node (lf 3178821) (lf 7453205266386399789082) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9463472261) (lf 3473779) (lf 7969849215037097885734) (lf 9463472261)) (node (lf 1400875) (lf 963870387090407478) (lf 1400875) (lf 1400875)) (node (lf 16040845519) (lf 117661971955796) (lf 16040845519) (lf 16040845519)) (node (lf 140203907735787) (lf 7453376393276635529224) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1302663) (lf 1026920779927552054) (lf 7674737355146901635140) (lf 1302663)) (node (lf 1482805) (lf 1144046258022760560) (lf 1482805) (lf 1482805)) (node (lf 52232775721031) (lf 1144037459110920264) (lf 52232775721031) (lf 52232775721031)) (node (lf 1007725) (lf 8191120057635816423436) (lf 1007725) (lf 1007725))) (node (node (lf 14496825492) (lf 954875280248963148) (lf 14496825492) (lf 14496825492)) (node (lf 105015844192414) (lf 116560312827956) (lf 105015844192414) (lf 105015844192414)) (node (lf 69825364418591) (lf 8855473100950141190230) (lf 69825364418591) (lf 69825364418591)) (node (lf 3211553) (lf 909815090625380374) (lf 3211553) (lf 3211553))) (node (node (lf 1335331) (lf 102265050841116) (lf 1335331) (lf 1335331)) (node (lf 48933703852103) (lf 8486457137089800208438) (lf 48933703852103) (lf 48933703852103)) (node (lf 56631493189671) (lf 6051162634893771505672) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342667) (lf 7674701303260138422298) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1630343) (lf 3408255) (lf 8781559997477323096102) (lf 1630343)) (node (lf 26941055131685) (lf 1376328) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553901350691461298454544) (lf 126458467762266) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1657386792662171696) (lf 6493920523659648335884) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 10805715085) (lf 1144016568389681163) (lf 8781623065464292442182) (lf 10805715085)) (node (lf 3691307031) (lf 126455380754476) (lf 3691307031) (lf 3691307031)) (node (lf 999917878962176198) (lf 9371900864724097204300) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1148553160883421374) (lf 8781532961585907662860) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 8043618172539944263818) (lf 1008923970718318603) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 15235342531) (lf 1144013269854912564) (lf 15235342531) (lf 15235342531)) (node (lf 8265145767599913156766) (lf 8634112179761805312100) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3195179) (lf 999895880608120854) (lf 3195179) (lf 3195179))) (node (node (lf 55528894275619) (lf 954848888547246108) (lf 55528894275619) (lf 55528894275619)) (node (lf 120410416455883) (lf 123157785346106) (lf 120410416455883) (lf 120410416455883)) (node (lf 131407143526567) (lf 909801896485765128) (lf 131407143526567) (lf 131407143526567)) (node (lf 3473751) (lf 7453223284083444187168) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 286739) (lf 3391845) (lf 7305703376888051138596) (lf 286739)) (node (lf 8412526037914533249156) (lf 8855464061865049227292) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 114912724082885) (lf 8634031091878768312378) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407411962027) (lf 7453223270889304653832) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 42334217805837) (lf 125355600994404) (lf 7305766433879904206896) (lf 42334217805837)) (node (lf 167133284016172) (lf 963882481718313036) (lf 167133284016172) (lf 167133284016172)) (node (lf 6107586627) (lf 963882476215304264) (lf 6107586627) (lf 6107586627)) (node (lf 1728691) (lf 7453178237092054122508) (lf 1728691) (lf 1728691))) (node (node (lf 945853788618653843) (lf 15436144742) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 11585104749883086422042) (lf 7896161321232462676012) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1843417) (lf 8265123246295321624660) (lf 1843417) (lf 1843417)) (node (lf 3244301) (lf 6125039689778361270292) (lf 3244301) (lf 3244301))) (node (node (lf 1302559) (lf 1080990363735162982) (lf 1302559) (lf 1302559)) (node (lf 125907840311429) (lf 8634085131775761973300) (lf 125907840311429) (lf 125907840311429)) (node (lf 123709957996704) (lf 882795695173042212) (lf 123709957996704) (lf 123709957996704)) (node (lf 3391803) (lf 1071967769371164694) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597603) (lf 3285391) (lf 8781559996377811468324) (lf 1597603)) (node (lf 1035927981061849222) (lf 12080971828) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989319) (lf 14362001480) (lf 6375989319) (lf 6375989319)) (node (lf 7315693613) (lf 7305766411889671651336) (lf 7315693613) (lf 7315693613))) (node (node (lf 253969) (lf 12214919222) (lf 8781532989073698357310) (lf 253969)) (node (lf 3959873587) (lf 1008926174573494362) (lf 3959873587) (lf 3959873587)) (node (lf 12544308434414017740820) (lf 1026938369496236104) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17114783975) (lf 6272631652368769122316) (lf 17114783975) (lf 17114783975))) (node (node (lf 7822230220957683957892) (lf 116553870278667) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 102266662387868) (lf 8634103141776224976940) (lf 102266662387868) (lf 102266662387868)) (node (lf 999919527894007962) (lf 8486484176279750525014) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293463) (lf 7305793440084505690132) (lf 3293463) (lf 3293463))) (node (node (lf 14966841503) (lf 8412490002516081475612) (lf 14966841503) (lf 14966841503)) (node (lf 98531217785703672605851654) (lf 126456051843126) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8634112179769926238370) (lf 936857582399258694) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3227975) (lf 7453232287984164061210) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000375941) (lf 3449251) (lf 7453367402570055188518) (lf 10000375941)) (node (lf 10994736881380184383498) (lf 1053942379637981238) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 62127843434573) (lf 126458065109076) (lf 62127843434573) (lf 62127843434573)) (node (lf 140203773485287) (lf 7674755336560062316552) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1187857) (lf 12482723851) (lf 7674755369545411149892) (lf 1187857)) (node (lf 3557072917) (lf 8855247897879028072492) (lf 3557072917) (lf 3557072917)) (node (lf 52232641372183) (lf 1144039658134208584) (lf 52232641372183) (lf 52232641372183)) (node (lf 14093884496544902529118) (lf 8191147079233580695564) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 50031738724379) (lf 963886877550231636) (lf 50031738724379) (lf 50031738724379)) (node (lf 1144019321196298398) (lf 126455917625396) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 123710025195735) (lf 8855464095949909688410) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326241) (lf 855775192826560534) (lf 3326241) (lf 3326241))) (node (node (lf 6644129827) (lf 10469572636) (lf 6644129827) (lf 6644129827)) (node (lf 44535120437257) (lf 8412724203990356328502) (lf 44535120437257) (lf 44535120437257)) (node (lf 13208400238163494748198) (lf 7305541231908302716936) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3211601) (lf 7674728324857902694426) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9740205138888510980100) (lf 3539327) (lf 8191327237512327004198) (lf 9740205138888510980100)) (node (lf 59926403964941) (lf 14631108698) (lf 59926403964941) (lf 59926403964941)) (node (lf 132506252353741) (lf 125359358771296) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507191877809) (lf 7453151215494289850380) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11879456905) (lf 13691347020) (lf 8781623070961850581072) (lf 11879456905)) (node (lf 105015642841255) (lf 918828887084433452) (lf 105015642841255) (lf 105015642841255)) (node (lf 1108007568553951430) (lf 8486511192379956658252) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3219847) (lf 8191246158425383026700) (lf 3219847) (lf 3219847))) (node (node (lf 18143888236565) (lf 1080981565829988363) (lf 18143888236565) (lf 18143888236565)) (node (lf 1613893) (lf 8633995059783214399540) (lf 1613893) (lf 1613893)) (node (lf 9371950412022486253726) (lf 9371999957110039068772) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3326251) (lf 972881979022753814) (lf 3326251) (lf 3326251))) (node (node (lf 10773348923200854310916) (lf 1053928081825792028) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 129207314784459) (lf 131953878499386) (lf 129207314784459) (lf 129207314784459)) (node (lf 135805189808295) (lf 1071931485487022088) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342681) (lf 7453250305681208459296) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1106053) (lf 3539301) (lf 7453340379872779288612) (lf 1106053)) (node (lf 1324087979878400006) (lf 819749701456150572) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 936861435992506508) (lf 9371909862027747311674) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 130857656139946) (lf 7231871349203642138632) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 112709673787525) (lf 131952670728304) (lf 8781505959779352690736) (lf 112709673787525)) (node (lf 132503030833297) (lf 963886879764824148) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295916691) (lf 1035940071326974024) (lf 14295916691) (lf 14295916691)) (node (lf 958517) (lf 8781343810401557757964) (lf 958517) (lf 958517))) (node (node (lf 10182836931262867980292) (lf 16107044871) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12550824091) (lf 9371900847131911159852) (lf 12550824091) (lf 12550824091)) (node (lf 12765696389844703002650) (lf 8486511196778003169364) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3211535) (lf 7453205263087864905748) (lf 3211535) (lf 3211535))) (node (node (lf 6375612447) (lf 819747501627588636) (lf 6375612447) (lf 6375612447)) (node (lf 1026932878448541828) (lf 8855464075059188760628) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6913040483) (lf 936839990213214246) (lf 6913040483) (lf 6913040483)) (node (lf 3522875) (lf 999917870841004054) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409359877) (lf 3408241) (lf 7010528451209908797478) (lf 1409359877)) (node (lf 97318121824393) (lf 1008905283852566580) (lf 97318121824393) (lf 97318121824393)) (node (lf 14027448519) (lf 15435874376) (lf 14027448519) (lf 14027448519)) (node (lf 69826572574827) (lf 8191210127429340741640) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 647199) (lf 918834388870463542) (lf 8781541996272953114686) (lf 647199)) (node (lf 12148170915) (lf 1144037461929738336) (lf 12148170915) (lf 12148170915)) (node (lf 119311307415701) (lf 1026940568519524424) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577781943) (lf 7453232280287582666764) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256777044239291965446) (lf 125353386082376) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 69823216672799) (lf 8855473077860397006892) (lf 69823216672799) (lf 69823216672799)) (node (lf 69825498701915) (lf 8486511197877514797142) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244315) (lf 7674755343157132083220) (lf 3244315) (lf 3244315))) (node (node (lf 1297089471455674384) (lf 810733699665920028) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 963883583311200390) (lf 954863182198407222) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13134604253569890156580) (lf 936859781422514250) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3408201) (lf 8191120065332397817882) (lf 3408201) (lf 3408201)))) (node (node (node (lf 13221666949) (lf 3391869) (lf 7453376409769309945894) (lf 13221666949)) (node (lf 129205167038635) (lf 102265856262202) (lf 129205167038635) (lf 129205167038635)) (node (lf 53331750395977) (lf 119861129461846) (lf 53331750395977) (lf 53331750395977)) (node (lf 1080995317913796814) (lf 8191291192222633558024) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 5435957261) (lf 102263910105146) (lf 8781623064364780814404) (lf 5435957261)) (node (lf 99517816152213) (lf 8633895976193365557292) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511405016791359471638) (lf 1080992560946430024) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 140204310388959) (lf 7674701295563557027852) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 85232590957989897410068490) (lf 1035944471588290644) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033746499) (lf 918833285130944564) (lf 5033746499) (lf 5033746499)) (node (lf 140202833862871) (lf 8634103170363527299168) (lf 140202833862871) (lf 140202833862871)) (node (lf 3309861) (lf 972868784883023894) (lf 3309861) (lf 3309861))) (node (node (lf 15235063971) (lf 119857237147676) (lf 15235063971) (lf 15235063971)) (node (lf 12101460469257547055112) (lf 8855464076158700388406) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15504007335) (lf 5682263782215928414216) (lf 15504007335) (lf 15504007335)) (node (lf 3391829) (lf 8191246166121964421146) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11342520453) (lf 85771235688476) (lf 7453340383171314171946) (lf 11342520453)) (node (lf 97318390292645) (lf 15704850538) (lf 97318390292645) (lf 97318390292645)) (node (lf 1008921229322190992) (lf 139653010145376) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 974947) (lf 8781316788803793485836) (lf 974947) (lf 974947))) (node (node (lf 14027202705) (lf 14362001415) (lf 14027202705) (lf 14027202705)) (node (lf 135252682399922) (lf 1026915279751938092) (lf 135252682399922) (lf 135252682399922)) (node (lf 53332287348809) (lf 8634103159368411021388) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293443) (lf 8781623033578455236620) (lf 3293443) (lf 3293443))) (node (node (lf 1279038238836817932) (lf 1053962166686400523) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 46734412161093) (lf 8265096207105371308084) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332689952801) (lf 909801899371872264) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211569) (lf 909834881834975254) (lf 3211569) (lf 3211569))) (node (node (lf 125905424130211) (lf 8855355975473992138780) (lf 125905424130211) (lf 125905424130211)) (node (lf 8634004080183119200394) (lf 1026922976333332538) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175128745) (lf 7305604282303086018568) (lf 16175128745) (lf 16175128745)) (node (lf 3473755) (lf 7674701306558673305632) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1597573) (lf 3457383) (lf 7305793448880598712356) (lf 1597573)) (node (lf 100616656707747) (lf 954857690277511212) (lf 100616656707747) (lf 100616656707747)) (node (lf 1695823) (lf 8855446063959214129210) (lf 1695823) (lf 1695823)) (node (lf 7584194667) (lf 8781397851398063046664) (lf 7584194667) (lf 7584194667))) (node (node (lf 112711552835717) (lf 1144008871808172043) (lf 7674737344151785357360) (lf 112711552835717)) (node (lf 1080961228892078224) (lf 1080980470076670036) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14698569923) (lf 981901273039798344) (lf 14698569923) (lf 14698569923)) (node (lf 8523800631) (lf 6493974566855176880140) (lf 8523800631) (lf 8523800631))) (node (node (lf 14295408787) (lf 17046683659) (lf 14295408787) (lf 14295408787)) (node (lf 102816351084699) (lf 8412697176895033917484) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245066955) (lf 9371972926716181774420) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326223) (lf 7674584206371291693076) (lf 3326223) (lf 3326223))) (node (node (lf 4228112407) (lf 918826693429919772) (lf 4228112407) (lf 4228112407)) (node (lf 47833655337027) (lf 9371999930721760002100) (lf 47833655337027) (lf 47833655337027)) (node (lf 15772459235) (lf 909820591472197674) (lf 15772459235) (lf 15772459235)) (node (lf 3309887) (lf 6272613645666841002010) (lf 3309887) (lf 3309887)))) (node (node (node (lf 2483134469) (lf 3506545) (lf 7231979452087373643814) (lf 2483134469)) (node (lf 11879653541) (lf 1144013272673927220) (lf 11879653541) (lf 11879653541)) (node (lf 14966972619) (lf 116561923440716) (lf 14966972619) (lf 14966972619)) (node (lf 13503521126143666995278) (lf 7674728314962298044424) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1302673) (lf 963870385144250422) (lf 8191291221909447508030) (lf 1302673)) (node (lf 12282388627) (lf 1053968767917047910) (lf 12282388627) (lf 12282388627)) (node (lf 118761551593620) (lf 1026943867054456904) (lf 118761551593620) (lf 118761551593620)) (node (lf 1040507) (lf 7231889365801174908940) (lf 1040507) (lf 1040507))) (node (node (lf 14563844233) (lf 131950455947336) (lf 14563844233) (lf 14563844233)) (node (lf 105015911309471) (lf 8412535051706494795828) (lf 105015911309471) (lf 105015911309471)) (node (lf 69825364451415) (lf 8634103164865969160278) (lf 69825364451415) (lf 69825364451415)) (node (lf 3473693) (lf 909811792090447894) (lf 3473693) (lf 3473693))) (node (node (lf 15100813469) (lf 9371756723147742019612) (lf 15100813469) (lf 15100813469)) (node (lf 8486466157489704943750) (lf 8412634131997808754742) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15369543845) (lf 999913474740699216) (lf 15369543845) (lf 15369543845)) (node (lf 3162443) (lf 8191147086930162090010) (lf 3162443) (lf 3162443)))) (node (node (node (lf 319495) (lf 3506557) (lf 8781541983078813581350) (lf 319495)) (node (lf 1053944578930204810) (lf 1035930180151722042) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 53331750363153) (lf 128657222615126) (lf 53331750363153) (lf 53331750363153)) (node (lf 1974385) (lf 5903624713299868942348) (lf 1974385) (lf 1974385))) (node (node (lf 3288604689) (lf 1026922976333217803) (lf 7969930297422576746566) (lf 3288604689)) (node (lf 3691405351) (lf 116559775957036) (lf 3691405351) (lf 3691405351)) (node (lf 135804250415303) (lf 8412670172889455689804) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204243271902) (lf 7305793435686459179020) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 120409073901723) (lf 1080980467862077524) (lf 120409073901723) (lf 120409073901723)) (node (lf 14161584323) (lf 1026919677798449204) (lf 14161584323) (lf 14161584323)) (node (lf 140202699612367) (lf 8855473106447699329120) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260711) (lf 909820588183601174) (lf 3260711) (lf 3260711))) (node (node (lf 12013887651) (lf 128653330300956) (lf 12013887651) (lf 12013887651)) (node (lf 58829979623499) (lf 12482838586) (lf 58829979623499) (lf 58829979623499)) (node (lf 16577781959) (lf 765686706262425608) (lf 16577781959) (lf 16577781959)) (node (lf 3539285) (lf 8781559990880253329434) (lf 3539285) (lf 3539285)))) (node (node (node (lf 106507) (lf 1376267) (lf 7305793452179133595690) (lf 106507)) (node (lf 11611234445) (lf 116559507521608) (lf 11611234445) (lf 11611234445)) (node (lf 1728595) (lf 139653278580836) (lf 1728595) (lf 1728595)) (node (lf 811059) (lf 909804095509020684) (lf 811059) (lf 811059))) (node (node (lf 1812111379) (lf 14630871130) (lf 1812111379) (lf 1812111379)) (node (lf 20938407988) (lf 1144008871808401452) (lf 20938407988) (lf 20938407988)) (node (lf 14564384981) (lf 8855473095452583051340) (lf 14564384981) (lf 14564384981)) (node (lf 3178761) (lf 6051225691885624573972) (lf 3178761) (lf 3178761))) (node (node (lf 10805813403) (lf 1035951068926492768) (lf 10805813403) (lf 10805813403)) (node (lf 55531042021381) (lf 9371900851529957670964) (lf 55531042021381) (lf 55531042021381)) (node (lf 12986944728738332016672) (lf 855760903269236748) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3424565) (lf 909835981346619414) (lf 3424565) (lf 3424565))) (node (node (lf 99517145063557) (lf 8412697168098940895260) (lf 99517145063557) (lf 99517145063557)) (node (lf 1679437) (lf 1144016568389795898) (lf 1679437) (lf 1679437)) (node (lf 1876137) (lf 7231844327605877866504) (lf 1876137) (lf 1876137)) (node (lf 3342687) (lf 7674728328156437577760) (lf 3342687) (lf 3342687)))))))
set_option maxRecDepth 524288 in
private def p31332 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e28f7c42123dd48b602f922ca4df03dc936c437019949ae07b926988720332933c24300f5499602d9182a4c7198423252618f561bfa92fd213036d46ee8dd80b88f83214c3e051bd811603321fcc08d07f10a5e14b80cc8f5f02e48de81328e3302e438a871910a2213437f87af00da001c1d643fd811a0ff2560cac1158a18f4563525d80ca03328fac07323ea06da92bc19b0102495a92dc2e3231149661769196a4af040417691f2a4ab094c0078150a4a718d466c525181820a8a927c0350129492e210805b06ae492a926c05b24970f241d7406f80de02e2924c7cd08c901be38c870300dd482602d803903964824129471f8e3e02e2923c05b02654916133828ca4871c5405c524184260862421c85910861a0a91fc671054548f602d803900d548ee1848338a4731c0c3bc523781b2465a91ac57708cd48ce05f86cd0c86197c151519780b6473c3fe8761042e003c0029196a39f016c383872f239d46ee8dd821a8f3b20bc3ce52318ce20a7a8cdc0b9233606da917c265053548b6080819901060c241768151243a470439b522b8ffa1db2913c19b0102489a3d4c84d0f511ed63d087b4a45319b41515227867205443cf87fd0e751c5e38b80b8a44b03a414d5223a3ea06ca910c0bf0535487e381870ea43b0404098424b8612092a90dc4890a66145a90cc0830495485e433878f90b21e3a90ac05b01b2064c0d98131242747043a45211905e1daa907c76d0ffa1c4a906c0e905060a6a905c08701d20a0c8f146f98df21f4a904c76d002a1ff437b520790ce1fce42c87f2a40b1c7405c513f8fd2202c43647d790b21f5a3b2c765227e0a32369c69d0a761b4a901c1ab069d48061578335061947fe07391b2a3fb10ec06651fb81ca26c28c0c0bf018646028d2c24d017246943b351f990a21d928fbc84d0eb947d63a48703909a1c0a8f5c05f23d547ce02e80b9237a04e28f8c775052547be07180b88f1b21943c651ed81960d3a8e3c767238e0a428f5c03700d51c36429870ca30b461414851098d061b248848840a3d31b4c431c6c92212218a8f3d103101947962da918f8d06463c40651e380a2028a8ebc08300be07348eb824d0eb647864298766a37746ec3ae51df80be475a8dac19102e202e4049871510a21c2a505c0d504e20a424d8c087008e028a37dc9b1137a07a450546f981721bec38f46eb8eb21d8437586f90dfe1ecc8da51dd8e3202e28dad1b500dd476e42687aea3b31d843fe87b2a3af073410c51d586ae133c1d951d3806a03448c151d1820246e2379c05d01b602e438a87190dd61bcc37f872b239f01ac0018130a39b012c88d51cb81220a348e4c70d238f214c3bb51c5811a10d406651c3a37a02e28dcd1b901714706426872aa37f037c8c351bd8e5646ee4268718a3731c6c8dbd13b02611dee37c877aa36b001c1d751b3810e06148c0472790a21c9a377c05d0ddd46c602e8039235f03648c1c06b0172460c37f51ad905e1ce28c9d1930eb146ae0cc8130a35321443ac51a790a61cd23d5c8510f5546964298716a3471bac3a281b4a343020c06f919ca33f017c10b81b30eb221443a2519d836602e48cdd1830e89059e04481668ddf040405c87150e2e1c6437586ef0de61d1439a872b036a054c2998132a3331cb4417875ea32f04c403591958e4e464e42886fea32306cc08b87470e47214c391518f90ca210212fc08b04bd44ce0469132a31b1be43b0518b90ce209642c882484271d8405c86f90e39082e105801d042546260e68216a30f0a348c2c0b90eea460e4288714a303013c051517f80ca0744113483b80ca074411446fd8dfa20ea8bec04d222945ee225841482d702240b55179888615ba8bbc4430b1545d632586e089ff13fc35e517383b60774348477d90b21df28b8c601053545be35083a509a545b60d7834aa2d71ab435e516983aa00c28b3c69f0da545962bd91638fae21644015161824a12ea8afc6bf0da521164228682a2bb11cc33947d9909e1f623f8c7f110ca1cf28adc6a70dc145660858690a2af1f548aac8650fe1454e079829aa2a3134c8a7c7d50fc321943f0477f909e1dfa8a6c02b005a16ba3d3c1e104b90e061c080150f4e2144374514b87de105223ec6bf0d9e19944318865106911d623a80c108f9452634a84f5090212aa8a3c01b005a0e52772cee504e242728a2c1d304f6096a276c36309d9450e046843d06c60ff28a0c759227f21443ba479990a21e6289ec7b1227720bc39645df877217542ef8690a27303140648030a26f1a4c2dd81d78d922044427885a83ab07540eb8690a26b019c21e83b6a26710fc1fe5131888e0332897c109094544b6342868b09d144ae0d485668ff721443fd5129817a031c0e251278d4e1af2892c587224710e423d51218c06447e35486bca23b018c077823d00f5446e031824100f5446607982a089db023421e83f489cf13b434384e6a22302341ae9110a22f10dc2b4c06706b60ee22b2c5690196159288ac06301e201ea889c063086e0ee2888c40f086a0fd2887c437076d081e10381fb0061443636183df0c461454885c6c90fe244264328854a20f076412d480f90b2203a882c6c307be146a881c86510c5440628786bca1ff04340b250fd892a125c01850fb83b208ba87cc6c30a66122428a50f789ee115c87ac3a507a9) (ReplayFast.packedGroup 6 0x34c8da45df80ce177a430c08324111bae03086ea90bf064c8d8424b8106092a42ec4252469216e21591d490b303cc1514855832649da429c06724cd2146033926e909f064c923484d832648da422c423249920f603f924e90671b1490048318d7e459a035c05b00d501c602d807080db016c036407380b601ca305c6c10c15182636086088a3b1b0c28e45198d86146228ac6c30a2916de34985b68b731a4c2dc41518102054210bc05f042d025603f809484a3020c128424d810609320a9c08102a5055e0408156875f01841d7409180fe02421f1c08507c50eb603083ac876701841d943b180c20ec20aac08102a9087602f821c8433017c10c421b80be086a09cc05d027104ce02e8132826b017409a413780ba04da098c05d02610f8604283e0812701fc04942d18d2e0b42258c695096112be34a84ae895b1a5425642538106094a1f2c08507c91b3e35f86ce86171b14185451b8d86146a28bc6c30a2d0c3e362830e861b1b1418644ab8d2a12aa368c6bf0da11b5635f86d4849f020c12745bb8d2616ea2d9c6930b6516d634985b4905f213c422481d909e20723f2c84f0fc91ee642787b89023213c408482b90b22152378c84d0de11e1e42687868eab21343aa4725909a1c92405c85124851ba642886e88f7f214441547a390a21efa3cbc7a30f2d1e0e3d187828ee71e8c3b947438f461d0a404c80b10111fe640587f88fd3202c3f447dd90161f723e5c80b0f951ef640587bc8e83202c3a04359907a0d62414c83d1051207e41e881e8f9320f43e447bb907a1eea409c83d10251bde43286f690472194411481990ca20623d0c7a110651ffe3d087fe8fdf1e843f747d38f421f4a3fec7fd10611e2e3fe878a8eaf1ff43ab4789905e1e223a5c82f0e951bb642986ec8ea7214c3a946c990c21b2242bc85f0d91215642b86c890972154364484990ba1b22423c85b0d911a0e42586829083212434147a5908e1a0a37bc8410d050d663d28358802b1bdc00a46f58dea0052378c6f100291bb637680148dd31ba400a522381b2016c911528f8612066c19c528d80b6064406d803702de488a8c4c05f231146ae080805d2355496e0c8925aa4371b0c90d46d38d7e1b4a27fc6ab09fd1e9e04587a6a28b022c8a2528b80b2446a887c067221d449607a912487eb02341fa40ab810e02aa053c087014d089e032822687ef02341fb43fb811a0fea117c065045d08ae032822a84530194114422d80ca08b2131c08b04c5096e045825a84bb022c12e51078116441a130c08b04c10ee603383b8814b021c05240a3810e028a054c087015143fe04490fe82cb02240b241638112058a0b4c08902d10eee03383ba877b019c1de43b780ce0eda89ac36322694a2607891cca1f7019487d49b1874e3ebc0729039251209940c489b0a51303940318087207a020c0d3819900ba461c943c41f01994a1619582410416082453b85a30c35488e911806a8ecb1d9412652819bb605cc6e8525b810203fc0b78150a3eb15e41e991f4a4ab16ac01851ef882611e23b8c83d0ee11d663ac88510f0a0c0a3a3d1930e8d47ae06d91eaa36f039c0438287014546ce120900a8edb020c18482530eda1ff43898735000602423aec08300be0c241298769109a1d7492d47678ed21d86426875d0e8f017c92d473b81be0a3239ac08303360c2494281508e5b06cc395c0830e961d1c41788530ed61cd492a43a78ece0e9c82190771ed63f1438ec1010332017c1739189236e1d7a227c26523fd0e9e1d38fbd207a41cc8d98f64874f1cac39d91ef1f663d7c76180d5074e3fbc0b8819b0f36484c0d943a781da0bb439640b981aa017c03181c904e200fc10b87610eb21ff4428871d0dee1c4c39787750172005404a813905220d441d3844f0982420c8879086a3df020c0e6928123de3cfa940c1cd0106017c176928123670bb40e6808300be0c248d98252a5033a3c134824d23674a043b4473ba0723ebc7a98eb70106066c184810104d2093c3b687fd0e7605440b881731fd604ec792472b8e5646cc7d98f5f05da0394396c79b0e5a20bc3af805f042e07248e6900aa367487479f819f05da46cc94380df1f4d4a1e176819f039a017c8d98fa724764a06426875d231148ee04180e50e921da40d9824d02da09944d851b3839a020c02f80e523121d843ae87fd109a1cbc3b48131049a03f413291b31e1148760e6808323df0c241298769109a1d74848c05f24f246223cdc19b00be0bb490e472b9f5e3d4c02e819b20720c24072879b02da478c39587688f373d4c080805d03360c2404181510e6e1cae426872b24f248723b3c76721223f123b3c767207a40e470d8faf1ea649e43cd51e38106021c129824f039609948f190068f37066c9404767a4f21d9c6fc8fbd1e7e036c8f747678102066c9438309039a094c3b388530f3648ea943d28720e50efe03383bea50f066c7af927f1c454a1639c8252a42315ac2b684990a591ce69088738a50703d423c528181b648ec8e7879f8ffa1e7a93fc0db232d424682190911c623dac06d927d833249ee1739196a4f30b8c1728f52a3df067c8cb47c78f421f1a399c8510e65468e1738a408e2b037c04291ef0af2468c38a527781fa04c293ac089035a49aa939c02d00360e6203dc06300f549c60828030a23b012c88e471b8e36)) (q (ReplayFast.packedGroup 6 0x73c00a8fb30172388c8cfd27d1ebd048e22381229ca70d6c1db43a78b3e186a05cc0151f660e9c761919f1ca602e28cfc0330092012c793900b01fe05cc13882cf0ecb024408b87250e1d02e600a83a71d86073c7d9808102763d7c793810105ce46ac0b9803d0eca02e4394872f20161c34391918d0122045c10b8265058e071c104476581fe020417380b923650e9e1d381cf002a3ecc02087651ca706647af476582763c9c07f808701da020402f919f042e07248058e5323ba47043b24e539ca64a24843519f8ebe44ec3b2c1311ebd01061738f5e802b073c0e6801504d203549524015839e005474783a700821d940c98f3e8ecb037c4d88fab00a20734041876504ca467c6fc91a11e124a3405f80eb1fb24b048e5806b00e63f6c01d83c91f9a4a547e851a181be017c01b91eb24461bfc382870702da202c3a5877b014606dc14980eb08aa3f628cfc1cd01be020c3b2826523f605b48cf8f8985ce3cfa7bbc76905ce47d2020c0151d1e3e9c7bb8df924de01027bbc13b1e124934020d1b71f5500560e791c7002a073c1d380411c1e037c0e6808324de4684027871d0eca099494680bf01d63e2492492c100d601cc01d83c91e9a3ddc7bf92951f154a3602792bca3431c749468efc8c774ad48c441238dba196a020c015039e4b4402092d3008e064406f81cd00be4a9c13282671e9a47ec8d08123247606cc20f91f70e9a477c3bd85c30526197c31d8f8f205e195a969c71d039d4b4600a81cf02da47ec13292a6a59f0b9c8d5404181ca010288dc26b22354b362de8690a5970aa418552c38cbe180a1d5c1cd00be01ac37f87272352202c374884f23be107c1a884c107564b0a0e7cfaf039e40e2841d13b0de9394e729842300ce420a964c78d109549261e99248a5170d6c26e83b6a50f00bc1cb5249a58201ca909c06d000e0eb2844c575099206d49098132a05b133c09c4e53884a4a1c0d790888d07202c92442cd8f2e1a0a020c015039e0e9c166928900810b360e680470322017c72982650146029c0b68327082a468494581cd1ca6099c06f8191059a467c212842705ba40b2953c0df254d394e06f92a49ca3109472986dd1ca14b1e16e8346a05f186c2cf85ad042140b6817902d0dba0d22962c35b077d4b0637f8db7839a4b0200acdb7002a036c0e781cd238e499e134803524cd4b0e2e183bf1dd136de6db92a9039d4b068d491f9257f085c8f78252a57b062c051473982a21ce41294db7802a36dc0e752bb8e0601b26dbd1b724de36d638e8f4c859b36d46db8f37205603fc16651d78dba0d2a00ac1cf002a03548eb91c6a5730d4c1d751d7839e4aa40e791d71c1d4ade3208e52a3af04ec0e791b700811c4e38e8f88850f1ac436f40418e3a3d349268efc802b073c14392a9039a017c04187131ba209a48eb824d0b861da491591c11bce06640808133240a13041d5841f1c8e0efc1a8835b002a010471e471382761c4a95ac75f250b1e2417f4713a38e09a438951c78e3a39fa389c1cd049a48ac389871d1dfa39fc01e817301213f9e01e8090850f073c14392a90276383e38e8de6850f383c1438e029e2f471c1264287808e3c5c9268fe7050e4a148fd42879e2e49341438fe6a5531c747a342cd839a099c8eb82cd0499383e9548ddb249a46dc70752b38312028a958c6dd06990b360e6876923ee085c35191e10eee0a443aa87252456017c04182cca5534aa4957c265031247ea956c71d1df94aae8c4919923554aa60e792a7839a4a960418764859b010c00a81ed03de04642ce82cd0c4e0dd42d98485231d4a8e2df8398a5431fa4420529fa2aa145294ec72723554a4604880050499493e072807aa3df0b746cac307068d14d68aa85350a29073e0e78feb01be365470d929100b6037c0c880831362401c028929b1e4a493c132929d0076413c8f7816d014603ac830929700e61bfc382870710161d2c3bd81b708aa0a4a8f7c05b01be46840d9841f0e921d343bd82930cbe47bc3818072a3df014494b91eea53b016c06f808300d6488c37f87050e0e05b4405874b0ef6028c0db829301d61154830524f81060a343b28779000a493a94dc19102de00dc91152998b7e082a94bc3d30792418c82b9295896e16fc949c35b073147be83080eb23dd36560e78feb01be3654948ceb702e246ee1348083237600143b2511b807e072c048920f049936567f580df01ca011c4d8911b200d364e13280a725124a2c20a49b18106099c94841cf93623adc06a8269039e3c940b9803d2375073e75b80d504d236546c9813b1c3600d409e806b1ea6418c37f87010e0e066408092770e4e47e4386877b05c20bac099824d012a0a4426281cf0c524422948c1cb0ec90d861b0835f0d2149de0359195235526c64d88e1b24de46dc803526f81b600e413381cb24cf09343b4924f8e0601aa2abc6b10aae1b7a4d8c13b1e4a49348038f531362038c9449060a49b099c923c0432487072c167824d03da1d543b4524190c61b3a8f4c17323d148de42b9235901215ea919c0d5007e09c48dd520981ea11da900c24d0ed247dc10b51f5a3ee46228dbc051031246da8f4c0ff0e690bce179868905f547668ec83aea3ab10cc919519f81be467a377c19d0ddd472e02d91f4a37701fc8e551b580be49028d8c05f2375459e35f91e890cb) (ReplayFast.packedGroup 6 0x1c5c22680928207093c00a81031f8a37e479f87611d1e1cb47d381951b1636240e6808300be0bb43b58f09007a05d442a80fd0e521cbc89d86f50e1a1c8c8f0918d0e364a440498119043a09bc1b984850b3a0ea41ac88488ed70bb43b08e8f0e5a3e9c0ca808300be01243b38fab027e3f6c94488531fb23f442bc842323351d9e0e6826b24011d863968fa7032a07343b0923a8e6b017c42a872f231a4622396c7350e5a3cfc02382e3030a3c240b681cd033e03f409887290e46478405c824d1b263eaa39ac7670e5b3a3c79f82ed033e05560aa853582763c220aac1cd0106017c01e80fd02621ca4397913b0dda463438d8351043a107c1d485c307723f42081c24f039a020c02f80150e5a21843778eb71daa35dc6bc8e311c060c2439a876d0e56094c081826f036a1dac8f091ad0e2e212c29a81549dab446c76a911d202d3b569168fae9d6f07340b88ff50612094c3b491c10f363d1a430ceb71ea63fac0e691e9245a218275bc1cd02e63adc76a813b1e513b560e6830904a61da48e0879b10c304ec77e472d849e3c944308f5320723b543968ea6a07300540239007848601ea7f5c71d1ed53ebe3968f4690c33c9412788611ea738c49168de690c33c9412788611daa48b473f4861831221823b3d1fb04ca07343b3824c9e4b05b412781cd10c23ade718830904a61da48e0879b1bcd218612781cd10c207348fd8265049a1da48e091f721224b3c7b54283850a0a0a430ced50612094c3b491c10f3639fa377c19b03223fd2141c16d23f6028c701804f02de376a127c0151f5e40e43778e1b05063adc12790631fd606447a980d1006a016c040911b200e46cc05f80f720c2218403686ff0e021c14405870d0e96024c22681b490c3034401a805b10c20f3c1e48f25209e415c07f80590b7e0d6c83283970e160ffc04951b3802a3ebc3778e1b05063adc1278f5301a2418c7f58191006a016c04090670dfe1c04382880b0e1a1d2c20f8093036a0ffc2b8844d08ee4182833c0d1006a01aa831c01520721bbc1418eb7049e3ebc8318e1aa0cb1ccc040880b02a2109c212830720ce475c832506381e63d4c06880352236401c03587010e1a024413287369ea7034401a805b010205b40b881731fd63c9407981a7038a04f48318f530332040403586ff0e061c9c8d5813305ba13241a690650dba161c83390612113109c8ee424f8dde386c1418eb701a240e47d79043049e1522430c055079e4a5c827424f9f5e40e43778e1b05063adc0688035002a01ac0b88feb01e6410c18486ff23f2094c12781cb04ca401c39bc23f05350dd62c381c4850700543778e1b1f5e40e41418feb01b20dd42a490430e6e00e401b90071e4a062c905473781b2064403586ff0e0a1c9c399874b036a3d4c080884f235605440a9853305ba0c1c8328725835e0d1a2a4c44f0dfe01ac00180050e69113e184873323f246cc007825286eb03a40b6816f1e4a013c1b8c28501450a0e00a80e9010e1bbc70d90391f5e15241419043034e46dc803803910c20374830885120ae0dc40c290891e490dc601c81cb00b607142c49063079601c437f837523f23c94227824c8507386c1b881851e4a03fc01b87352366071c0e58737200e1c940288283022e0b1c11f8208a3670c240cd81508a93005407480870dde386c81c8faf02da482c803803906e2410c0d381c50ae2218405780b101ba418442885870b12415c83290630796131c03886ff23f21fec2a491e290c3069c01c81cb10c23d4a1bac7010ea61c8c37f808101fe0b3c37481ed03e2046c1328375244d218603592770dfe0b748fc8347060e094a1b8ce1b2416401c01c80e90612478c3b4870300e246cc8f187690eaa00e40e580ff059e490c43081f104ca0dc4913c0a300a6413a396c3090e591c46077804700f51bbe7d79039249a3fac3778eb7002a49bc0698171032200fc13580910e221d2c0d946ef802a3ebc81c924d1fd6489c821819100c6021c924900703961bbc0709061207a4194947813f1ea6418c08084c902661ca48f0824d04ca4a960c591faa51f492480380ef1e4a010c844d24304ca19c4150503d835e49aa377d249200e4a3c043819101de018c0e592a51e4a04fc7a9906302021bbc844841f20794a96077804324860994121829aa51f021c0c880ef00c602040b6816f23f6482c7928265200e04fc0e58f5320c604049475295835e44c22a4c14f0a914a3e02e824d0ed247848e087170266107c264903da07a0332946c65b0cb2169430d46ef8322020402e81010dde1c6c39c906522760c1c0d792c72355489e18492271d6e05c4069872ca44f0c24077928d1ea649e40809226a51b0c240b691e30ed61e7493c928e8e5b0644396524d802a40e49268eb702763c9493781cf807a073a324c649019949be88e9006a49b04ec79291cb200e492611e920ca397010c9579242a3673c94839c28523fd40f60d790649f7b00dc0354f65809601ea00ac01520e640f47de871d1ec9073e13592428173010c167811680830d841cc4015839e00547d980411fde02e471180df233d02e67d980b91fdd4686964830a817302e49678f5e8173064406f872f0e4e1dec3a2828d036609940b6817123f63b0a020c1cf002a3ecc05c80e301b6421c71180411ebe46ac397918d042e0724944900a8173))) (q (q (ReplayFast.packedGroup 6 0xbb4098418b81b6073493341858b7e0e5a0bdc4990a9e149a0aac105034a05ec0b1415382c6059c086852682a31fbc398411b84ce072c78b41198b5a4952081c6b30dbd02c61b383650d21010e8f08252802b005408180cf0162010c71180dd01a2421c7618671089d045e176879b2332085a021c0b1020602b4057824f002a045c7f7804301a6073c76140439fde3ecc6ce8d9f00be3c9c88e80ff02de402c0e4804302321c8439991a90dd2496c0a9848f0392085c10c859d055e0b8c17482cd0615045e09d824f020602c408d8ec31f6602bc00a8f2702e6045c0d3815501fe072408c87210e6646a40a891ef042d045e0588fb302363b0c7938173007a093c00a8f5f20ee03fc176879b0e521cbc391918d022e085c16381c70392402c11e804b0502082208dc13b002a093c0588fb31e4e49248058043059e06240e491fb1ebe099496781ed0eae1cba058c103015e093c00a80b101b20374068811b1f4e3f64747818520e63c220c2c087006e06140d388511b6e3f4437f8071078a0f2c7e68fdb0ce2104c2c48474830b3f1479f82ed01fa46248cc81308237040c05880d1049e471c08180b101b2093c00a811b20e64aa208dc1030162093c14180d9255203740e680cf034e36dc37f87210ea24ab401b8071023606140d38db701fe1c84034818b02da02e20c5c1a7019e07142c48148823703fc0c58119059e490c0b6811b03e209941bd80a300a6433a1acc36107290a0e08180b101ba02b4127828306b203fc01b8feb039a017c18482530ed21c0c8e091f70de201c43cd91df06a20e842e18f7f075310dc1dc43599e520ea477e4283839a1d7485c40b1820602bc1278015016237e41ac8e8f01a63e9c29a8f8905050d660e78f0906b23e9c7848f3f05ce1cd21acd24923963eaa141d1890ebe44ec79f80fd026102c6081824f002a0eac05883591c1e04ec14143598162383c0e7c285254902c60e680af0a92073c6ed92811ba203fc06b80d30e72393c7018307034e0d1c1a582dd0d9647d405841cf839e0a0e8e380d32551073e8e3828306b23bf40e7911d1e9915262a48e0e816302c40678769105a093413282a10cbe19bc95b4549808e033c80343ab849e48747f543a985da4aaa137c64d0dbd040e13781031f66467c127426f8206005471180ef1f6609bc761824305360ea4196899a875305cc0b88f2702763fba199c445077109be13787111c4509be1218e2282ab4474805411981fe02e2081c24f002a040c08c8155066609bc74743a381ee48fa137c0351b16362419881cd00d61bfc8d491f92312094c12682af061a09bc964433382aa0ccc37f923d1f5608fc9064333a3523e248c4415582aa0eac1d4418ba36e40aa0aac18b0756055405f83a282ab07340aa824d04ca0ccc39b8db48757062c0d383a39b6e1bfc0358035238d0cce041803904d639fc75381010755062e19983a30dfe07348fc824d04ca094c18391a90e4e462416e854903164a6c389418b83160d1a2a4d27d1e8d062e0c59180874748f41d1920d1b690e8e11f8db48667069c960923d030b46dc6da41198206046400a824f030a3f1474780350e8e01aa0c2cfc5074606547d383330dfe48f40358fab006e482c0c28f08866707348d491f923120ccc12943a39f8a0e8c7d380e9039a0b8c8c4875b0ebe46348f0874b0e0e09340d9806b04ca05b401980a287473f140e682e323121d6c8c691e10e0e09340358265006e47fc78441198206093c08c801482ab020c02f876923c21c0c8fb871700d601cc8ef841f007600d41d185c31dc215a47744119839a49f47b583090a92094c0b687690e0648f40358f4d006a482c73f4103849e005408181191bf2055479f46ef8ca21b7a226c2e70261055607781cd02aa063c05b81a11fba1c343ad876323c21e84129824d060e09941a582a10d961b7432f86411fbd05560778063039a020c02f86ef02aa3e9c17391890eb61d7c8c691e122761d2c902824d026e06d4132853905363f7411e81af1f56113413580871d1d05560778063034e0dcc20f80cd010e3a3c17381548ddf05b43958e8f01de073417391890ece1d6c7d591e1047a1bba395c1cd23f609947bb824c8e1b0b9c8c44119823202fc07780e901e603dc6e88e031c9e05c46f38191039a020c02f81010e720c1c1a3834b05ba46ac89d871b084e394208cce0f02321c34395911b0e591d8600c807a8e5b44746da472b82e24aa2389d2cf1df91c360d38db70e160a0c88d83591e9a08f409d829b1dfa09947f3428382e604ec956411982320a0a37ac6470c311bbe917824c8507471c04383a900c60734041805f05061c747a3844d035e3e3437791dd240a1c6c8fb922b0ffa1d2c8c48253049a06d416e830704ca15dc1a482a10e261b2c32f866f0c823e3a377c1af1f1a10cc2128f8f0e2619bc227c28505411136066841f06e50ea60c881991e8d0dce0e6808300be477490291f724564afa08cc1a7023205b41ac8e7f030a46dc77e8f4d01fe02e46db872086b3069c0e6819902021ce4183834705ba4aaa08cc1a70276046473f8efd241647ec7a68265248d04660e6805f0332471c0318083010e47ec0668265083e4692081c24f039a020c02f8015020603bc07480f301ee37e47188e031ba21bbc727830902e21cac39c8253089e06d400191e10e16) (ReplayFast.packedGroup 6 0x36b487190c70b8a41b4240895f12aa18d41bc895b2296251a836c6a1254245ba822c8e91116222444388911f2b12047b6d16f0af61f84400493b80ca41b449d88e900ca018c70e806720b2008c00b8f6c9eab019c03280630046005c7aa906d20b2387449d88e91edb0f14828839911120e94462493b80ca018c70e806720b2008c00b85f90c0217fc1cc9051078a24e4496893f124a18d48a5893a9eab019c0318023002e0b9c6f48f811f2a172446283991ef20f1444185f9127123162f985ff112122e645a88bd11720e9446485f910f522e645c88b500ce008c00b887b0bfe23141cc904485f71a9c03380650046005c36e82fb1eaa22d445e88b91eda17e42ff88c9118a0e641d2904586f6431a7b6c87b1eab01947aa82e505ce41127aac0651eaa0b8c7b652ef80ca1b7c90e92eda0d60b9c7c9521d819202f490e52eb803a089a909c7050f620f2490952e9800e01b2973c19506711bae3758218a5cb1a2c34781e2a5c7098c192825ca5c30d4c1e183aca5bf072410c47c3a5761f423d4c7a90f854b762f190b8a5b7030436e865ca5b30d741fa519d832a4672290c52102d54b5e8b982268f8b0f8c31f87fd0f894b5619380a2a5a706640808138a5a301740d09204a58f039c0be80a2a5830dac34852bf817a02ec1ae805700614af629184eca56f015c1cb444f87ce113a95ac0a108314abe42488290c114ab63ca87f90a2d1fde41487f6a5530194114802701994a9e32592a58d5e1b7a94dc6b90d214a3e316928ea52f0dec948c5990b654a3e1bc85b2a503069c8de4e038c4e13e41bd8e02894f19f425385b8a4f30fbc20d526f8f962052933c8490f921032930c5370a29496e31a859b0c1149562d88602a49b204441c52498a1a1af2802c82b0cf612b27b9c2e520093d6e7b982e31eb5491e351859b221145d63579174a4871a5415783351e2148ee22c8664a463165c3499108a45b0234044852aa0933dc41739048a44f031405d921d8cd611ea7f3cfe70af9140e2818e228da3440c3685203811a022c1d3808700520064901520d866a3dda905c841240f1f7425552038732106a900cf0d02e239828fac08d010e11bc20c51ef811a02242a9852aa3d3023404491e88fbf1e0c3ef51e9892614b2280c4910a0212ea8f2c5d30d21478e42486fd0cc9475e4248921902616ca459c8b3066a24823abc7570c15469643186d0a1ff12642ad852e9f43023404586f49e231b1487f4e899d123a868d28f1102e63a82744ce891f41472e3c58706a38f11ec20c4fc99f923fe40b88ed89d2305d40b78e90905f20bc43451c3811a021c20c51b39b1212aa781c80f105619e42da4e899e0605d474451a582de05c473451a18d56467e28386bca3030764114511ba32a04c2118c1d1046208a2546ca9b151a0de453f46778cee19f426950ff8c4a09248d050cf83be078434850b983a208d411450919c620cb405250878b0a15b283bc1010f5d41ce042842b101541960e481eca0c706ac18e8162a0c31a6c3685057834e0332827c0f3208706a40665039888a0ef2815c671086e11e280bc1d304b525263138f52924b405c492837b1291405e1be8377126d402e20184011cd514d629a83aca00f481c28b4ff580ce139a7f7c0f501ce39c22f2c4dd06ce1b7c2f283b88edf1e843b74feb8bda08ba7f3c80910ad3f7e07e81011cb937be085816a9bcf37bc3038de68f5f01743d74fdd84d2073490c4fdb80b200c22d3c5a70d6e1a427ecc0c10dba19627e8c1cb04ce09327e6c0c11f8b08a47d7c01d00f53e9e33082929f1f13747c6c44307793a9e21e8ea69f13064c8e181369eff06ac18e83469eef092431b907c9ed7440c3674f5f85ca3d5a7a9c5970b693d3624084f309593d1e2e68f439032203279fc5970ded3c5e2408f169e7b165c8f24f298a761b4c793c57d1e4b20244364f1789e61b4c25687d910d13c26287858c9dfb12642944ee9820a058a770c49309713b5634988489d9714247074eb7888e196a753c363077139fe25c8e518d0e1af21cdc811104d0e4e1c9801f0735393e20884748cd3212437e86689c6303ac0534e238d561af2707c4930975380e3eb880f0b6619f4255451d8a7e14726fcc4930979376e10082da89df1ae42774dd185660b6a6dac3ef0a59367e1c585c09b3b11bc2c94d938d720bda6c5c4ad1b131f7442b4d798b3e18526bbc3ef0a4d21863eb853b0feb200c2bd47a586de12e228cc5370a311db624187f50fb212b22d0c5a30b4200c23b5c6850b811d9e08a81768ebb0dbc20a4757905221223a3c2570c2d1ce642582a90f1a0c3a39bc2a9061d123e247927905ce410a39ac4830a351cce18e92028e5b017c3d991db231a477400582188e570214216880a8e43021c07380cc8e27207c3d2471180a60292386c3f907fa0d7420e419b83360664386419b83363cf40d08fca8337067c0cd81a31e850dd607a83748e1b06740cd8f708e17037406880db1d95070622181a509c20ba429081c10acd1bc60d480f524d11ba602e84cf10b644f409c466f8e4e1c2a048c175012116762d286148ab348143cf83388a9f00ec1e28549875e14d6930806c891f49e47b5444f8ab20eae24c852685d3148487f42cd847e48c2141c2e50261094e33682a0849f042c15a8162847b03bc026900683e3065491141cf833e)) (q (ReplayFast.packedGroup 6 0x12ac26983c10af54d1e24e8690a68b1a9c1375343893a13ba386c46f0e191fc63f88766a683176432e533f888219ca99ec6351a494cee1d285caa6730dec8a452fda5fa335a99bc4f10d793cfe3508f3ea66b13e42798cb2a6670e3c10285c0a66318e4830532f834a0332996c39908393e2602e8f889a13342427b8ca29a1713dc685532b89f213cc617532989f213cc5ad532783b2098a992c0bf04c600ac0b153238d4e1b8a990c1a503894c7e30f86211ab11ce63628738a63b1afc3608b9e8f8b10b43e245e589be17920c2c05903094c1e1e29306912f17fc44b498b8d36262a909c0dd24253e9e0718fa68dd3068437451bb81aa46ea04ac03f01294a5e31092969e1306fc784506580724192815c0f72055421e0d49086859b03dc1664091807a0242141c19f05051476244851c90bb038442e52f181be0a4a42dc06110b54ac602c92f0934f06b44d34f7d835a3df2049c03d0125496e30f925aa49f06bc958509181d642421bac1a906e9215602e885490a703bc429483d81a220f2871c5c9122114860d68520a10b175c8715081808e493a174c1ad05d11e9e30787a69c4b421484083c51c494c6e1fc83f709260d7425e53198b92152239bc08101061cda945c44325154c5e22d857aa62b07a413a53138a121af2988c02b0036083a987c7190002003429a52b381ce4aca986c2e725e54c2e31385b2a613036c2a4530780760b9c03886ff2352086a982c68f05f107c601b81f0a607099c39d46eb8882184432b45498a921baa2b5c447035e1b742b553018ab63bf297fc055025d340697f8d010c52189c67b4d01a5fe35b43168d00a5ff187c311862119f1494e97e925319a94bf631c863719a14bee1be837b14f94be667e837919a145e627091788a43043429052f7816e085c97ad199026d4bce0e48216a5e308fc13b85bf25df074c10652ed892614a2951c1ad1dd14a8634883610b5200c2923c5db066548d60ec825c8a4b0434292816aa29f036403541038696040c1a349a7887e148c2b549958b560fb430a49939326269c0f48994a27b00dc06d806aa1e307441174f478b2e252431c8f46a1c71a14345823920ef45cc114506b80a6028a82ac62d0b651d562e482188e1f1c3c3aa81eea08b0f0472b4fa5890612aa7ccc4831c013e4e0e491b49efb148c0b24f6b8326037c3d74f5585ba3dfa702d13d076538063eb84aa9bff128c3484df1899e04ca6ecc37b09ea43226ebc68b0c2d024e0ba80d301253716063802102fe0c4c0b14dbf9bfe38141e08e009b7b0f046f4498d85da213204ac2710129262e31c85ca9313036c40587af0dfe000c0354955839a46d23bbc7530eed251e00883b2924b24944a3837912a924b6359892c8cef19dc2e5497d9ffa0f247ff49658f62476c89d91dd001204ca4afc5990c4216d2432c431010200fc432494f8d161a1427549438b2e16ca49fc1931cb524e60118017254524c64988fa502e63a92498c17502de3a32466c727026123061f78614916b0bb47c448918b92190a446c19920ed17162e28dd91b8205c46eb45c58b8a37140b98df08b8b05d40b78dc289a307a431785ba85f723a417d84d10c021712445c023002e0e64033806512be262c4c6896d06f60e947ba82e72099221e45a88c091070b3c2db45c59206117448c44d18b8a143447485c509e20bec4458887112e141c441888d111222441bd848109a245ba2a4c013000a1522464c2a70c4a491a45cc48122dd220e2fc85f5110522d622e88cc8b8b22e417d806700ca018c2e28e591f2e41bc87282e7079245ac45a48978bf6220e441845d112d22f624084aa9173019c45c888b0b8a139c44484f7110522e617d85c50d7a019c27380c90d521ab435386010cb622f445c88c907a624fc49c8639128522f645e8931078e253a2a7c3530a9d22e603380631cb237b42658e4c85f70bec45c86bc92af41bc2658f589193019c87990e909963e6245cc2fb0b8a019c27380c9017a1aa435686a71172180423d895712ca232245cc889110621ec44883a5129d171606480c70d7a388c353856c827308748cc813885f7141c17d88b9018e03242b689570bf618042e184f10a1a17124abc5c3019202f4033806508f6196c83590e10b9243c245cc6bb05f6032406380bd00ca1434283856d12ae25f423d88b905e60be415d834a92fb18042fa889092af032405e80650046005c4b2847b0bea17ec49c895713120e641bd905505ce3df24b2c06525d9256e7b58800929f019c0328f8505ce417249dd15f126f48d4436492d80ca0d0417ec2bb05f913468a784aa899b0c8c1a342fb8d4e13c4033806500c6008c00b850d0a0e0bec36f92ef243a36f47c98e5721c241ac6df88b905f20a9449685f90c0217fc1cc90d3078a24c449c8937127e133426885c7129d24b60318e5700ce43840118017110641141e285f30732434a17dc0c9017a0bec23d86010bea17ec2e248d3841e0ca410645c5910622442e283a5111117164448887111a12041bd916f07aa1eec3f342fb8d4e0324063856700ce0194011801705f6456c7aa88b906820be4152868d0be224ec82286010bfe0e642e28931125a234c49c893f126e1a5424086c50d42165c4a7c627221117164a785c512fa255c4c6895b1311253e4b68965129e25ac4adce030fe9171603383a51b5e) (ReplayFast.packedGroup 6 0xd0c06684730ce603a420e458f864e04ba1bfcc6f18b6455c63242ab8f020aac156c2ad064a163a155c5fb0f020dfc15583dd064a264c19386bf0d2a282450089b3141a4984317910a93270c9c50a47f78a0e13923f8c37d06f632623d6c62f15d11db6316837d1df91c3627c837b09550dfe1558781064a17ec1bf82ad0b1d0dfe19383dd0f5a18843f8870d0b32188434a86011326281c2da880d06fe1db2386c6950e191fc64dd89bf13721fdc4de47ad8d821a545028a1113fe2e644d742ad886a0ab23b6c9ad277227fa386ca11277226d2104c32504111bb631288568bfb120c77e42cb85964422155c781064a0824155450585a219fc2da437fa2aa4982156c46f07f10aae0b6850507ba1e043f883250d2a17f408a870d0d7e45c41fe83f9005e00b400f835d042204bc155846f18f61db431781e910963c6c8aa837b26a6330a155d17107fa0d741a886bf022a450c1ee858f18f61db434a862f03d2211c78f8f1d1e363c843bf87d9084a01841bf82d10d020ab415584ad0dda131c3d692e08edb04545918b290eda2bea2c7d1710b1e0fe2386c6951aa635bc59d86c303d218bc423877f0fb24d849d145fd8d2a0f745c4931d173e2e545668b630c5e212c8aa926115962e3a282c3250f0208245c183250a0a1e0457f8acb163d163e2c7917107fa17f43864b1f822a1a541ee8b1f114e18f49dc83dd0bea2be4593876d16412c7e360869507ba2c7c312884b10464edc2fa8d4d1aaa1db46644b1f963e2c943b68af6973318949ac4aff97060c9428281150f022bfc5cc8acba2e22b2a57fc6950d821884423881112ee4a5c0f48afe97331b0434a914307ba35445998d5b22e2120c312915707fa211c6a183690fb21aac9af84ac970f18945724b838f020fe45c0c32522e12b2e1fe870d08de163c2fec01f2565141636086950a0a18849e145058d821a543c083dd17060c942fe884b22aa08245c38b990906498428a8b8b0a7e11bc5c085050b1517f65658209841217f41fe4b838d821a541ee83fb17060c9410493b097070c949da4b6f899e39d25b1d31d16dd2b4e9d08814904f14ec3674781864a2d8c9e786330f022e0c628939d254e0f745698adf189e30b462386250b361a8c4134ad387ba2b4c5e38bc3176e18942cd86a1104f0e943048827103a172a9e6c15f068614a4957c6870dc51e062fd878097071ac498088c986261b8a3c0cb63064e1e044ef93cf0c660c9c1ee8695114e276a3c0cb63064a4f341ee88c9022a1a549538c7b0d4e2ba4640862f03d2165c5c192af0f01232634a93cf0c664e749539323062614a423f86c1114e2b9463c88c917591bde15386a30ded4f3e37286df0d0e0c4c29453cd96a24f2e34a92a707ba1a9c36f863315962e4e4538b92959718843128aca96c717ec5b153c590464edc6274b6396c60c945a38c51189a2b7c9ddc69727714d26588939f162546ce40487e90fba1a74240853b26912d8e2fd8b62937b4edc2fa89bc9dfb1a548d94a078b3218842fa85b5140e203441193b696c72d8c3008a7697070b4434086bd09e212b49b585b496c70c945b186c10d2a2e0c360869507ba2b9431288491052189463f93b70bea31e25c1c621108e204494b93bb15b92d8e34a931d278a2b345ca862f108e20443ec8b6306f645245c184990d563bf418b86910b2a16ca9e2d31d278a2d329e4c46f0b154f1e3478320a74b4e945aa53c58c421a549e1c84710224a5c5a253c18c0229aa205c40b24de16e29dfc6a70dbd2e4e3608b930b36212435388290dbe18cc30453bd80a202aa58bcb172772347a960c369258145c60609170a7771a549dcc1e912ed4eae31093aa841300bc00f82088bfb030499f85fd05354ede2cd863d0c114ed6312862315914ece1be9054a7632dac565808f10ae1f2c205837716bd4ebe423881120a94eb622080cc96134eb4317862d16114eb6597863119ed4eae3128623160945c68b8933e96df1a545668b9516de18c41be93a9811e4e9e42b87cb081508261b5835d0b8217f410453a3a7460b429d2c63d169d4e8e34084aea7431f74258539f8c7a229a99fc435267d1e0e21a83f68f031e043c187dd0d9219ec257539d86821acc3714d899b1212c29cdc37d11794e6685e90b3078242b2957c37b187125de36085990c4225760eb85b4914f1b042cc8621255d21e600e83988fe3020403f8977114e21e44ae87f10e694e5e20784350972125424983fca72b1ac43485393886a11ea9c8c6a90be14d9e0609366a71f1ad42f8538d886a162a9c5c53f0a294e261fe843508394e1e065834ca4e3023425c84bb06ba49c29c2c02d07f94e0e29d8d2ca7030d749be537f904e2044948537d8a1a12e29bdc11522ad4de60d5834a8feb1fcc3fa420f803e083a9bbc02b02d54dd60119374837306e4066537581920ff29b9c36b07f94db61a0936ca6e31fe443686cea6df162c2258664a6db1acc373536b8fba20529b4c6af0be14d9e131802f07f94d96345868509c9455e87c91571e994d8e07a847aa6c30dec66c535f89e213929aec7dd095d4d6e2cb862723ad1db627c876d24c14d6688592608fef1fdc9305357906e19929aac69b0c721b3a9a9d26119754d4669386391a414d3e31b863d19a54d3631b863d1abd4d2e31b863d1a45341629b853b1a0949862419260a693)))) (q (q (q (ReplayFast.packedGroup 6 0x386406480bd0046005c300847b0bfe41641cc83cf20994ff686792e2a52317b41144f478d363d1a93fc2e724fd0286050841a8c13188430440d38c424a4204ac0d501290246069809098371afc60d4c278d7e309a9fdc6ad220122d602f88b4a37301748dc4559832a15624b2c05d12c94fe617192f2a3b317248ec8754a797064c9e55213879e00ec036484f8ebe1c140358005043114d690983c92276213c00880030a692236040888c9e071a4c781439580ae0e529fbc6a722014fd607a91fca7e7142c25d464d8c9a03329f8c53710614fbe029805703194fb630b91070be14fae043808d08354fa6044808d0a5913ae275909f09d14846044808d0186484491653e78d0e1a2408740a781ca029a9f2c68d0d0a0bda2f5c5eb0d214f8e298858ca7c308a417953df8a7648da9eec125037e142c2c6818d0a4212ea2d3c2b30b4d4f6e1c5841c984f1b143608c2698371b0c3628c1aa7b3191430b53d5a7aa42b29bbd37704b54f3e04693cea7af10e42b653d5a1aa1b3486b529b89324a6a9e9c0c105354f460e98260a79f0d7401853cb81fa04ca9e2c60704994f0e1b483f4a6af02fc9ab4b9f973e14b284fc4430771426e267888c9c5738ac84d83c5213d05660ac8528a7731adc9cf8690a76b4e943484d079a0e29029d8c0bf0695362634a8d88a68f1ae49a353ab84b6186a9d2c2b7057200c29cfc2bd273d4e8e33993a1818219729cfc2bf00614ca621c84769a0f0cd452a498980be2622682cd051a0d2ec65d8863d175d4416994910516e91ce634b87389a1f116487a4d079a0e14fc687530f80c24c3a9c5cbe1066a2e92084c4571a05041e08381090d2106f60d4856c837306f40dc5389834e0d2a6a9c6951aa54e0e2508528a70314c42c5537f8c6e11f27bcc4831ff5378e7bc8de307923dd29bdce5109754dd605f834ca6c306fc2c9535f86b60eea304c5990c114d6624184811a612a8e2408aa2a67718d499d4ee59dca408a7fdcffb10951f9e40f87e6a00f1a7429f8489200e1b3a9abc0c10add4d4e1be837b19214d3631a8772a69311c423480cc963f1b0458f49bd937a00c29a2c385097944fe017820c89ab44fc26a45178d02145a634c53118d125de0fa81ff00611dce31786931056212c4bb88371046199c1338772a63b4dfc3b952b781c619848c252b386fa0dec64d4c9386fa324a94fd29f10191b46368883499270dec64952a78d3a122429f900722bd4a5e99191c70acd35869a68d611ac949863de88149e4f3c9c8af51d1a4921a1c8e8521b86f6339a464c8c90c3e18943108b3092b7256c2be52078c6e1b528e8c1251597143425d48178a6e2b2a3b9c5990c15075e36081d684eb07a426882750ee6205a701ce0326ad471e8ad84472645462e2af83e70a5545ee21f8566a2e3110496083fca2cb00bc2514b5b96b607a45794b09a7562c228abc69312ed450e1be8fa522174dac2dd440988b21022882c4f716b143e635284d4a1a703042b646ed8d821bb285fc6330a624efa24dc49b272941861ee917aa00b0f743ae4ffba2aa145a7fcc4f910c245227fbc37708ae13e48b28fa49e4314ec9aa483f901220fa78fc45b08ae30ea78ec3771df93c6e40c88349ac318d46b04d538af6200c3eb90049aa310fc1fb4d4d86ee452269ac44b0a6215ea634c6330dbd317e34486e0978700740178394973f10fc2b64b99810e023405d80c5238d2e5623984189727018c0a44b8f88b611745ab47f5a43614cc3fa43f987f22e2621f8441277d2e1e2cd86350c152e0e060856697032e0485f85791ff52e062ba85731fed2d8e7fc90bd0aee430a161c2c1058600c2597c5a303c52c8e9c4841a9643106c075847a963f212c8aa9104962f0d0417b4aff86ba0fda57dc5330fea43e2566c05d23a12b2e29d8c56942b099c3334a1189124e2a2fec6c30bf9283601882c1254126fe0f4913687f70d741fd48c9919218ac3138b2e919335b43178b388f4b013c051477fa1a643841e28e56841326fc4648b51041223242fd84930a520c4c99183250efe1eb463d477f8d2e322435f88470efe20442498c7b14122ba40f487a4941304442868e0e8f4b0b4433f85b90a1a1e92503c4890a29232646489bf937e0822500c537270526fe5c083fd06d24e02464c209092614a44df86a7119126fe19285fb136a17d44df41d783ae4a424dfc9bf0bf60f745a68693274a229a4dfc5f504121a5c36088491052211c40884930bf626fa4ffc53b18b926fe1ee937d06de4a4463f93b718f126f635b85a90d2126ee02780e9014526e629f8d34936b18845c349b386ba4ada3c0c50b0b151b961b78111097908261048c510bf626cc1928b8304121e042fa83dd0dca18cc34b88a718991b968b886e50d2e1b041ee89b5269218949e2884a936b1a5c58b49b38bea08245c18781064a45c45bc86210d260f745bd89b30dca18cc5c949b38d260f749cf8b7e8fef18f49db918b20c10ab615d86ad0d210aae15d832084130824155878122860f743539345055a0ff43fb832716a231cc6348c5f26f6277a104c209055b1e0415649af86fe4a424d6c37b252e0dfe903881484130dfc3c0820886ff0aac3c0914307ba0c943539345064e1b7c1fe86330fee0dfc9e5499383d228621bfc695114e276c08a837e8fef0da43fb46e587fa0d749ba808d0dca) (ReplayFast.packedGroup 6 0x1a0a1a8c35110ba44ca8d6d2d910bb148c341ce5d0332396a320c3571cde0d4c7358011000e00341a8866101c6108c030871f0e36481434187d30f4246b491583ff08ce15c49d3863f0c8217243658e6310ba39d496c89a70a2239740c281571cc20c1c7e88e65220e099495b485d81c61984233857310ba39cc72f814100de37029d3c35706a635ec6be8623274d51e6733923981c60f2498c8e630cc208d47308039247201b2a3bc66101c608ec1208e631cc2172496f91f70ef20a4aa3ac5c906a610c41d9547386220cb412d51e58bb24792a38c0cd0c9a09bc21c86729c8351c472083c921a151c61e083c51ca930663608c1895b3028c20e44df975a0cd45f444db89be136c3484ad195a22b6419a8aeca52313842719172a50b2eac19a8be69e6f03640d94c198d861b1460c4405880e3cdc2028e70880f101c2008e6e8f8703743e18f06a43b111494885ed005e0efa908c1932403132c09b5049803e0ee27cdc0fd23713d662008f070c0e1f3c3e083e29e1b015c0974f078802487277fc04d00f5217e219885e9d0f3d648244b1f8216058a4c9ca2f132629ca48ac39906ba106247fc01d005e0e6244dc623163d21d643a889a91df030c05d81c491a3384c34593e890eb21d448a88ff11de2344470c249011a021c0458089011e3b0c74383df029e2382447c895074e223a1c5c38b27d53a6e0629210914f1a4c45340d181a200d403592850e093a669008efe9c133a647cd81731e19372e0b98e9a926324c47834dc9810e022c6e3cdc91c12371c1338dca9c1309a41358e08a8df030c1a34e2181761d8270fc08b01120d041554de79bce377a709c08d0116186a703ce130c0e387a25bc4b7073137266e48e0704e23882a36c02f005a0b12a35c02d093e51a6296920f0a4d519e4f089e3266227721d3c08b011a0e9aa32c5a303f2367aa31c4f1224d0a1e2ad82868be317c489a8614a8c342040a1545f85ce497a90fc577032e06da41ed21f107948e691c8292a8bb072410e518fa31e16caa2dc22f048951662cb91d683af18840eb54578b4a185aa2ac5a50c9e185aa29c5f125ae0bbc348545189ba44d21b4c3690a3e0ff2a27d173289d4a1e00e9286a89f0bbc113544d809e02aaa25c38b097150b6223904ea53f193c9df45638d62158c371515f87aa506c7d2477781b6072c01c8267051a1ddc0f6503da85a48f23d4d3bf207a456a26ac69d09aa457a1c1c4810d3a1b4c29d84f309a9029e1aa83e30f520e0a023c047014d4156241859906fa41541ef929ea893015c25c5151917a12048a85447866a0abc18553d9853208a42d293d888fb18e434d847c8c8b19142ce544581164fd2a21c17502de3a125f5cc8517d60cd45d7531988624c62a20c24917e20f7c5fa543f8caa195c22386e2a87b10dc1de4fa38b1603d42c64ea38d2a20aa745ce8b02e605bc7514e8b9d1605d47d14f079e0e39b2780cf011cc53c3e78281711e253c1e78a81711e0d3c0678081711e1d50ee7358e631cda10c40e4835307864762387c607127900fe01f82710e1e0252a1cc03900d950de0148396a86b0404099543383560c740a952d9887e4b62a18c5dd045105962888164a85f433c12d542da4720a32a15d1c1050550a63a581b6a84f18ac3138af6a84b058ca10c01b2841508e157830ca41f06b40b149b18106020474342519cce39844d88e648123072c1358251241e0242a10c02d072d507e017802d058a0d8292fc19324be04c28c3c08304ce461a7a4c2e31e9141061739040970303c423d908108ea10d420d4b6397022d8aa08c1d9044d503e07782a2a7ff10f41b183bea71b003400991b4a6530d746a852698aa614a2931c551271a149a90ec42108c9479e02c8210905f20bc8af502d887e0fd27ddc45906f2199492690549e773d1c17189248e271c4c2e54e03883a11ec1f4841a92eb0cc410a82f492db207c435496b87e6149a496c1a31205249699891e71291240e0718425230d238e02c93ce918b156c1d548a1834a058a44bc0e324c501be02d806e911745cc11548898bc615a2443c42309964b8243dc0f100c606bc934485588520d5c1d641e184be096c0f086148cdf06848164093812619bc42a465981e2160c99445398c2219621b9cfbb1e76133c7df42fb8b3e185a011c6470c2d005ea07890305f6449c298850d277e18cc47888e9002e22242ff86010a71005ea0782fb0a62449c28693bf11e20dcc47482fb120614cc90e80c90046005c43d839910fa17e43008657124a507c22e888b110d21ee03380650bfe225c462887b074a3e04173905886e723a4a07892d2822228417d91270a1a14c49df88f10dc60dcc47c453992da25ac22e86271c050dce43e82fb120614e4299853d243a0cc406480c700ce018c01180170c0217e42ff8657073218144928de32292507c26787d508ba117c9ff878d11c60dcc965492586f624948a58974a83f019c0318de3099e431aa0ec50d224d506e3eb87b6a8333c6c2e5541781b601b23a3c5a50e8d505615d82f8a81f503c48e541381a200d493b540f85f6503c481541192060bec35386ab123a503e29d88f8a81b10c40e491d8a8170f7430a540985520c32a03c6050cad501624084d2a0830b948204f5985ca0b8c7ac5403822a12c2a00c68d0d0a0be2894c32b22514ffe033806300ca)) (q (ReplayFast.packedGroup 6 0x101c73b4a7d94fa4a025b7c5db1ced1c569238e76851f03b48e68e6127f247dc3bc875f22761d6c8f082431cce0b8c2038e77051e3994045929b019606945b78714a537022c0768063288a39c48cd80cc851f101c07691cd1cc235ec6be82671fa20a3c146861f01c6478a940c0ed239a39840e4821500c6069c94d82170ebe44ec9408e6d019a48e404487158e2a3972940c06301da4a0473291cd1cc24c941218e67039208540d3929b042e1d6c8f08fd125b639dc3038e6f0bf23a9a992c06301da069c7e6c07b0032033253eca7d1cc608ec2f18fcc94fb10f473784371ce2110c20f93251cce08f41218a7ca64b03b48e68e6f010a39d473880e31cc2072410a929b1cb6085c8c692d0a5b7491c222802901994a6e731813985ce396a007c19f00ba0bb400591dd23e647dc007821c801700240058138a52b45047314a1b8512099c50d5193a32601b290cc421084610947378e6d1cea4a449ff5159832649ea6cac2671b2a486235ac02b0216456434893470d6a08ba8acc0fb005a00ac04484c100ca179c11782dd22b204d4397877b06664d0c94a812325b6033c32f93d90526399a8acc1ab05de076418e82630c1e4a6c9a3816a8e2b4b4c72d4295863a148403381af088646f406787151cce03bc6e082950f8f49ec7314295a20e0a54a0891810d6e0bbc2f486908e2b0c742908443035e46f438a8e6f226a148c9b384e302d6184c8ac4715a9520c742908443035e46f4067805d010a108438f87c70e2a39cc94584dd1cd6402c1db835507c600bc30282628e2b017418e808b0e2a05b483193251efe006c01685a5277152a602e8ea7213e3e3c737802d1ce6418c0b6871494fb05047358417201639cc1e68a7ca61b1304a549289261a3982a54c75f22760b9c09b54a78bc63f341dc54a580c603bc066433b8d960b741838341067639a2a51c3c9079639c42c18e72a943202c0058216a93f0c1ca4ec16d02c5526e43f85f7122152663da870900e5525e0ca880aa92b020c8ee54938c0a0942a48c217232601caa47ce6f011a0332a46cf7d1cb93f6e1b08fda8c830184210808501c219041e08e6b047a399c49f880b0e8a1dd40db845d05251906070806108420214a468e670c8224fc8ee548d88960f7411e84172016090c53e4641a3b621543208f93a90a39d2320c93f08420d5c8ed885509820384030808510161c5c3a287750f82190473091cd036e02fc06085710ace14441f0845b05251906030808508420384405877523ee299c11d86411cc639dc9fc8f93052639a42e1865f0245520604294771cbe03842118061032e202ca3b8e5f0aee065c070948aa337108c03080e3088e110473a8e6f010a520472f81970aee466aa45c745036d5206042842300c251dca4091db29124772970d47700c2399c071803900da1bfc9708e63256e39dc22384411cea39bc83994898342396a970d4771cce038c01c806d0e121f4c383877b0dfe1eac97085c3281e39dc22384411cea521e7378855290b133c72d540f9cce038ca3c866123020a441338e64a5c3107c071924b1cde110473b866106a30d442334f079f5e030401785e3077120b60e8823304511ec6217882d1ce902be7838e6325c21ec43da913b0e12484409a81371cbe000c057806b0fa23702970cf071cc64b846e080db079648f437f8727026a04dc00880b707594b869708423078e038c1d6800d1f121f4472f52e19ce24b8405b81370f171cbc3c58302a5c34b8497bce6b047645f2783c2e703924bcc97b875f0ec646a489d87b50dfe4b4c9088135026e397472f8011000602bc0cf81a101120eb40358e691cea51dc6e0887b1ce1251e3e88e6301da050477f8e731cd60b9c4a38e61251239c444387b10f6644ec8c68135001e085a4a3c2e703924bcc97b87630f6a4b823e8c28b080e39dc0768063073a177411d9181045208b485c81411cca009c15e8e61051239cc1338e5b0996288427392951b25101e91c8e5b128e398c11d92391cb63c1c73389471cc60504739843101da3bfc73583c325c21ec48ed913b0fa2101c16e92ea880f018c09a81371fbe063c0cf81a1011239a473a887b019a39c421f8407112d251e21885c905ce086c3af876322761ed44a381349e0f48e4218823d1cd6050473983c325c21ec43d991db227646343e88f071cc61724173821d001e04d2783c23d1cd6090c0768f0705ba08da783c0ed25a604dc72e818f015e0684044925d1cea10fc21c940f1cde39c432f8f06a907090c733548190aa48e672d84cb24712dbe0768063019a396c0d48b6ea8ff0374036547787920f1c6e09239828239ca320d477247237021a8c3c90862211492583b10c8239bc29e83511ce908de11b92eba5d601ea3b7c24d0ede18faa3ec43f06d125560418954a8f749ec72d53a7901646d437f8005229d4b6604180851cca39bc21a91bca283172472d82e71f4e450410d52b781c646b61e4931890bb06bc21c806301e246f436e9295011a19ac946482d8852108c7378e71011a21ea3e7c2dd06991efe93f8e5a80870ffc0218e69033e396a341c32702d5010e21f80af031e1b74091865d0696197c3028611060e119473280430f9d0d462118351105a1efc8ed87cd075e225c1a983ff235a39aa1a8c66101c6108c31f86430c0a1b2c1a883af23b61f442338571134e) (ReplayFast.packedGroup 6 0x21401d806e822f396c19c8e71084605e4731818f09fa397c0708117099e39d40d781ad1cd239747ef82ed25ed045e19c8e7109fa397c0708423022e088673481ab2335045e19c8e7109fa397c21180e10a6a37041108e73017e473408b8e6089fb0ce4738842302f2398c14781a50352069c6e08e5d1cea39a406e84cf24ad088619c8e71084605e473184cb0442397c14781a5034e370472e8e6901ba495a110c4cb067239c41e3857904421cc43f784fc844305e473192111be20882226d4290ebd0ce619c8dc1051e397c7028e6701be05e4731879b1cea1ff453e8081001239740d58e5b1cd211341768fae8f37396c0d68e5d035e39a40bc8e6305da1e6c7d7d1991f5d1ff621787fd1cd93ebe0bc8e6306723704944932494fb05e4731805f031e1c6c89d8e5b067237049448e6102f2398c02f818f089a3f7c0d58a7d1cd111360bc8e63031e113219cc1791cc60ce473481ab1cb639747d7913b259d3ebe19c8e69035e39d40d581a71cbe03647d78e6d0ffa397404081791cc6017c0c7871a8ffb10cc2158e770ffa39ba7d7c3391cd206ac72e8081034e397c06c81af1cea396c783c42f21350ce619c8e5a8ffb0d8c923433982f2398c176818f0ffa0ce472f894781b249ea3fec72f231a05e473182ed031e4964979918901b639847328e67059b09dc166422185da39a20bcc1790442461a3ccc0cb017e11ea110c2210f17037c06d87439cbe0a3c6e0422182f208843bc87030ffa08ec6e042218f1605e41108e6d046a39842f190fb248a3992110c743128e1c9c0bc8df11cd208d46e089470f32063c73087d1044137c60c781ab035e396c7ef8df11ce9251e37f87fd0e8637023fec179047208d47338e6101b648f23c5c179046a05e4730878b230d0ce60d283388f171d0c6e0803905ba063c06d806b0dfe1e64393878b044239a23c5c1ab067348e472d422181b640f419c826504ce08823a1c23b02f108867328307220d06e61de8e6c82f3396c0dc8e770e8608840bc4743928e06e473b8e5b06121e2c73643099e0e092e2f1822882f3396c0c78dc102f2036488d8e7324ee04dc89d870500e601ac1e580391cda4b7473041b9a86202fc00e807b1cb637040bc8e5b0362446c0a241799cbe069c73481a91cea069472e81790452089ca1885c305ba39dc8d584330e5e3ebc3fe80db23a905e672f81a71cd206947ef8e5d0196031c0618d7b1afa071c0ed81d103b239847328321061206e44cc81790e861b24136824b28561da288dcdc101b2446c73b943103a207647308e65007201ac383877b26cd446e6e093d9223600e49408e60a237088406c818f235e01ac004911aa35f016c0c791aea4ef37042608e730992132c73a8e6d035a06a490e8e5d1cbe39dc06c92dd044249dc975c0391cc1251e05f92ea8f1710c416e828f1cbe4d0c73892891cc21e2c4a38e68a68703849a15367a6064d9c73353d9886210cc2168e6d1cea514473751d5a3aa399a42fc6ff0e4e0a0a110c2dd017e089ca08822d03a23994730808327b2217c1108dc0a7b30b947345367817e48a29a1c18f08624a6c2678e75035a39747ef92f7810246e294dc9651f12020c0068e650766170c8c052819b8203640e892dd217239b42e185dd1cee10c42a78e6b00b216fc4695239a356397290fc277053d3f160d881429f5f0404040818f05ca46e242fc1a7035e397c42f8e74844308847d743e5888a0efa057c44b047608e411a85dd1b82399c3858e6100723f1473683c9084651fc37f870523f21eac39387a30e9602bc97084471cbe487c73a40af9cce195c3028fd11cca43ec37582dd1cde0d5c42a83e50a22396c2608e6700ca02bc26791ab1ce639d472e81ad237a159c2c280f89f8b00e42ee844b088a15a47e28e6b0c0a0f3ca3f86ff23f21e8c7e88e650dd639bc202842106aa0f8a8c3c2391ccd3f1622286569123108c4488e630b86461c11d8fc4a30f170c4488e63051e397c070819300c203bc73391871cca46fe11d918091232244979519b911a3972448d19b0ebd21ee08b8e69051e397c0c980f110f6398c979875f0ec644ec3d08137026213042678fdf1cea06b442e85830872448c2b68e770cbe1b2c4484e0584860e8a43dc23b0f1703c41478e5f032638848be807b10f639ac00e8e7506a608a426785c31c0a04da08bc1171ce20a3c72f842301c20b948cd878b051e397c0c980610262002438d519b851e397c070819322761d2c09b81310366133c07d8fdf02da39d47be91138c8239ba53ec2e50f3b072410b875f23ee44ec8ee833d801204c208bc2e5051e397c0c989471cc6072410b81170ebe397489d879d026e0cf426084cf0d9639d40d6858327ad251e97b82e5051e397c19881e503260dbc4a38dd127ca08ec53e85c11cce28bc43f81e500c2264c53981e9051246fc8c084310bba39da53ec23b0745251e11d8a408fa30b9472d40af899602ba203c94722250a3e07687d11cda101c8cd8e771cd20a3c733824324511f4607687d11cc608eca538947803e01ea3e8c0ed239a398453e8e6927f21d7c3c482e306050a3e3e88e63051e48e44a3519b880e39dc94d8e632686090c73392810876466c7385343880e39dc91c80ed2452399c4a3c9471cb54c969798e60a53703b494d92db847601ea94dc23b003a08a42f185dd1cda))) (q (q (ReplayFast.packedGroup 6 0x39cc2ef872f227646341e987050a6a1c54731475581c200b41dc85c3076e12742608e5b01f6068421291f30102002c72e8e630216179a29ac78b24260f964448e6a85330094015800f07ca49744288535053239c238ad417000a085a2efce5b01f6130409a43e59cb603ec0168021004a003c06680cf01e6397c0c991b901023974085810d0bbd0a662108e771cde17b41f282988df308bc1df82dd09824b4a36cd4772632370232cc43f1cdd17be36b86908bd70084012800f019e0384066843b1ce117a611c94788bcf17a42f786908bc308d473045798bae1a422b9c23904510f96016802b1fd617b430682bf268e0f922abc021004a03c493642998cae0a6411445438bce17aa26dc325246a0c82233c6d90c1e1a420edc6df0d0a18520bdc579252239d40ed81dd09b639cc0ec802f003a0ee473b8e6501060384060843d1cde1874303817b25b637020bdc573084e016c1e98cc30aae05ec9298cd91976119c2a186f88af300bc1dd4535884e10c42168e711cda39bc04688508677397c067819305ba003c8e7879f067614d4098913b0e0a48f473085dd217114d60c980fb00063f7ca4e922289fb067c02e80e109fa14d437f87030f561c9c09b81310982002400890891cee48747368423108a52542e191811cc914d607092131cd60d8403683c907a639b473990850bc6136c1dd44fd833e01740708001000e000c01c81311cc21cc48e082310f6a170c4228e6d0bda422473b433d888a003ca52801910a5017e73181c91cda1d543b191f7231a1ed427e8f931cc639b40e487550ebe44ec8fb843100be0a3c72f818f1ce2038449f8e5b23ba0b9c19e44fd8862172402f828f1cbe51d41d98e6b001a013427e8e75031e39c4070893f240913f61478e5f032e477406780df290601ea226c0f70486003c0318e2123fa39dc11e8e6b251239842268e63039213f44288e6c89fb063c73a87550ec61ed472d84cf28e91136007806301ee090c71091fd1cee063c73a843300f6007c9448e610bc208dca5382dd1cda1af443d8e5a86d3525473243399cc20b34732429f8ec646a43da86ff075e001c0384295a9120f24070843100c2020c40586ff053e0a542e48e63046250e47304295810610c403080e10e3e1ed440586ff07920a5214fc06101c21c7c3da880b0dfe0f242e18295a5d22112126c0e1001e170c14a8dc107920ce47318239046246049548229053e39847328447087e071c13280391cee39bc303824d25761da219cc2951b82170c07085c91cee048c7348e5b033e49ea14ac00f051e090c72f8e210c8239bc21f94a4832b0a3c72f86411cde10fc046800f032a399c077925d0cda398c2e48e76832b197c1478e5f127e170c21180e100c2065473090b91cb6398c14982e70ef21dd48fb94a0832b197c2e1828f1cbe1904737842301c201840318295032a399419c8e770b9246fc7314339887e18449d083690dae4ff214ac43f011a003c066418f822e39b41478e5f087203c40c78e73127e160c23d828f1cbe19c473380df0cd639dc21892891cc2197c078806100c6003c8de8e65032b020c1339184831f03c421c8063001e063c73382431f99063e9448e6101e210e408b8e6d051e397c06f818f22fa08ec73182951cee21743358e6908f606549fc857108990a561478e5f0392018c007875523ee1de49818213a37a39920c7c0f10872018c007948f022e39b473583c3051e397c06f828b25123984078843900c6003c0c791bd0476286c732418f9cda10a40428061051e397c731943b1cee2174734819504264fe208bc28f022e0d6c1b18221031e051a110c01f10a6399c1478e5f01be0d8c737808506b639ac7388417080a10841108e730af20f3423189230f9a24fc4054221851e397c06f8f8f127e176c2f18e771cc6198402f880b23e1063e20d8658822f427c08b81798bc6398a08bc28f1cbe045c738818f213e170c22183b70982396c0c981791cd203844aa888d1cca0a5472e418f822e39c4213871482f30bb497a821a822f110c1db806f851e397c72d81932619003e0c781791cc60ce473880e100de003c6e0828f1cbe045c73a81af035a396c7348e5d1fbe0bb404091b908a2497a08bce5b067239c4212800f1b820a3c72f80e1022e39b40bc8e63019608840d58e6905da14d42e183bd1d4e130473780851f11088672e80811fbe0ce4738842501c205e4731818f05ce46e2007c06f067239c407081171cda05e473180cb07a60f3c7398e6b0ad2394c94585c3098239d472d87fd001e0882037c3391ce201bc2108e6f084a39d408b8e6d09fa514473944fd82f2398c19c8e7100de109473a81af1cd2396c17681a91cbe06b47ef80e10af2497a037c3391ce2038427e8e5f00de39a472d81af1cea15dc0d58fdf02f2517c731406f867239c4070806f0a6a396a3a1ce750aee06da29ac1791cc60ce473880e10a6a063c17691b08a6b0ce473880e1022e39b40bc8e63019602140408e6f1cba0d8c0d58e5b1cd2003c26083b689fb0ce473880e102f2398c0c7828f034e370472d92591cd1038606e80e10e8501be2e1806f1b820a3c72f81171cda0ce473881791cc6032c1dc83bd1d4e0d6c1b284c11cde105c042900b1cb622d473481ab035e39742978e750a263242037c5c3022e39b40c780cb07723a9c1ad8e6f1cd6) (ReplayFast.packedGroup 6 0x108c73b8e751cde39c429183fd07ea183434886d72692269a005c10f1cba396c07d8021004a003c0058e7507620f8473b834f088e03340098e711fde49d472f8f6b1ccd004e0058e7507c239dc1a781390762396c07d801308c6397a009c00b1cea04e40bc8e6d051e51dc6e0949902f239b40c28e6328ee009401083e11cee002c73a942d1cce0a3c6e093090b86396c02e83b102720d3c38c8447021e39740168855075a39bc009852300860fd2231c1930f5d0f860058e750042043c72e83e11cce49d473881791cda061473185c902720ec472d81570326397c14786d887c305e473681851cc617240058e7502720ec472d8021004a055c0c98e5f051e1bc46e092b71ce10ec60058e75027205e47368e5b099639cc26081851cc6002c73a8021004a0ec40c9819f1cbe39a414785731b8239dc3788e7128ee4c621d8ce5b030a398c1738e5b098203ec1d88e77069e46e21d8ce5b01f646e40bc8e6d030a398c2e48633001639d40878e5d005a0084012800f010602144888e651cde10fc29183fd019a4d5c3099368830b002c73a810f1cba04340858e5b01f60084012802b001e04e41f081851cee150c1a78447045e033416e91f3033e39a436e86b50bd64d5a0c2c3e1030a002c73a813902f239b42318dc10792175c2e183b10f6a1c240bc8e6d079201ca2ebc4631b8205e4736802b0bbd0f861f08dc108c7043c72e810d005a006c0108025005608ec11382290bae4ee21f0c1791cda396c2658e73098206140058e750272043c72e80fb0056003c23183e10326067c72f8e690b0a15cc2f485650bd705841a545e99cee002c73a8185021e3974086810b02f239b401586db0d22175c2efc5e9045115ce22386dd210d118e0bc8e6d0792002c73a810f1cba00b40078085000239bc036843f0a460fd4384856707fe1f4c2b8846287c301748dc871f24ca0b743da8007045e170c4224185801639d409c810f1cba05e47368e5b00ba00b40108025001e39c437884391cbe03340c980f11b8215cc26084cb1ce6160c2b385110a4639bc04283570e2e49943e0803b00720f847358e6107fe06122b9c00b1cea043c72e81791cda396c07d87af261e02141e28e6f1cd6148c88841398042009400780cf01c2033421c8e70801700ac0058e630ae60b7411381390f16461a09cc10f1cba14c409c857305ba00ac0058e63045e043408585430bbe39940418e5b034205e473684cf01f61eba2efd2a50e6515ce0058e630272396c0d081791cda133c0878e5d021a042c07d802b0cde1cc43da857323e6020c042800d1cca39bc1d9831d0b864c9c117861305e21a422b9c02b0ae504e60058e63005639a43e881390ae71e2c73386e90b8615ca09cce6902f239b407d8e5b0fa219bc39887b50016398c0d084cf021e3974085802b23e600341d985c3069e08bc73b82f71b261acc3668972801704e40bc8e6d0bbe39dc2e48e5b0342133c07d86e9001647ca2efce5b034205e473684cf01f617ac3d7834f821e3974016802b010602147328e6f08821844131816107f90bb60d0927a82af1cb49c683b2821f05e47368e5b01021f34733878b021e3c1c73a410f85da39a401287cd1cce0084007878b0f36033438a8e770e36398c0bc8e6d1cb61b7408784230f623fbc6e08e5f0f9e2132087c7151cee0bb473486dd004a1f347338021001e1e2c3cd80cd1cb60664040814d00ba03ec016801b0e2e469c2ef82dd069e0c1c1618157021e144424e93568bbf1f34733878b0bbd0bb63e68e670e36398c72d82ed0ea91f3638a8e770e36398c72d8199004a003c2f5879b294a49ec6e0479b8e2a39dc72d8199010205e4736805d083e1104223843b0e3e39bc73a8e710f6a0d5c267948107591d563c5871b1cc6177c0bc8e6d1cb60084012800f083e108c0668e7101e23fbc6e0898d1cbd1c560bc8e6d0e36398c2e48e5b0e2a0b9c37447159cb61c6c73182e70e291ba60bc8e6d1cb603ec0108025001e033c07080cd1ce210e421a8e750dd239ba38dc02b0eaa1c6c3c585731ccd1da621c85830acd1c6e0408e5b033201740a687550ed21c6c89d80fb005608bc16e81308ed305e47368e5b00420094015800f083e10c421784231cee39d473893f5045e033415f80f1021e3704250849d06764d5a3aac14d02f239b401080250056003c3aa87690f36089c16e82bf021e128424e85df083e10c421780cd1cee39d436e93568f371da472d8199010205e4736805d0bba39dc11d8431046a37044058e610dfe48f23b4c5c302f239b472d80fb00420094015800f019e03843c580cd1ce2399c21c84350472089c73a8e6f05ba1ba23aac14d27ce00ac3aa878b1cce08e411382bf05ed1d5673485dd1cee1f4438ac1791cda10c42efce5b0102066407d91b8853310dc738417982f2396c10e85e30531048e32f8661024639da232c03b01c21f0c2328e6f07fe4af22abc31d1cc90a660bc82dd1cb600ac117821d85ce398a0bcc179088639d472d841f034210dc73880e101f610f47378085237105e6007821d1ce205e42ab8dc082f30a64733878b005a0ee42e183b70bbe44ec4278178853308747388025001e214210ec02d0772170c1db80e10eaa39d426e8e73022e370438a85df07a6399c397913b053246343828e6300da001410e4715805a0edc3aa8e7509ba)) (q (ReplayFast.packedGroup 6 0x46348ef41b39cda39c4211800d1b820f24070818f0086003c046925d0a92398a08bc043001a370415082771cb639841738116832b19b473b800d1b8203848d6418f808639b40c793d304ca010c0c7841f001a370491483a3054639dc738865f04f20a047328e6103960a543b78e750c0e19620c7c0c9018a00346e0800f047e08e47308e6300724b7c3b191a90f6a1bfc0538e7124d610d473a8e6f0267216c72d40a7879251fa021c00d1b82010c73180a7047e398401c81331cda172473b810d0cda094c73883c9049a51fc73a86ff0f5646a49fc8e69031e1104a43418f8b9239dc2e1800f0cae18146db82791cc904ce2e181331ce240ac88b8ea7083504ce0068dc10086398c0708133088639d41768e5a8267170c0078132814f010c73185c3245239dc2e48e6d1d4e029c738902b222e106a053c0a704f20a6a053c0e1245239dc0218e630b9239b42e18ea71cde10b4042800d1b8239940e680a71cd60d6c2b4909f27a639d413293c524564b4472d40a78c0e112c216803b079e10141aa80a71eb216c4961413380ce033401483b8808708e402185c304724604732800f031e39dc95481331cda00346e0908507920a5473a843f0c3639bc30382391511063e11c9228826700346e081790531045ea2e8039232501be133829080bf03c42034011853e058a006c28f1cbe396c02e819300de39c4070800d048608ec1208e671cc6398417392f30ebe47dc8c6913b0e961de4098834f0526002422a9204801b01bc73880e1051e397c72d819300ba045c73b800d1cda176c9238ea7044239bc73a90730aee522a006c06f1ce20a3c72f86411cde396c005800f001a133c73a8011010239747be85230d05004672d805d051e397c0c9806f1ce2038421191dd2382202c3a2800d099e39d426081171cee19047378441001e06dc2b885670ada148c36e8fdf050639a2006c28f1cbe396c0378e7101c2017c7338423032625940068f6b1f12004416e83b30b8608b410e400d9cb601bc7388423051e397c0c980e112ca045c73b86411cde11040418009001a399409983b30c2247042e186570e9206543a1411780be399c08b806f04a239c208bc06f1ce2017c733828f1cbe396c0c981171cea15dc1a7874d0ef63e9a02fc28f1cbe38840378e7101c2396c0c9805d01de063c73b8427223a01ec730801f00be39b4a538e6305ce1e7202fc06f1ce20e740d9805e831f01bc738828f1cbe003c19e8237222639b2037c28f028e396c0c78e7500de399c1b18e6d099e090c7108063021a113433887a91cee141c5568aa90c722aaa037c10d1cee396c1478e5f01e2063c73a8433251239840c9805d00c6003c3c5833b00de08ec73182e725e647dc96c91dc80df03c403d801f221e529c037433b8f16043473b8e5b051e397c0c78e750866064c736833b099e007402689651cd651d41a98e63076608ec2e1929b05ba08aa1b1c437089a4124429434f8f1606da19dc10d1cee4a2473080f100f608ec02f4237888252920d9c39d1cb606cc8ed823704a2399a183c42307824ae211bc423047a03bc88e82371cd6398416e83c106a622441d741b3851e397c3208e6f0e920a3c72f8e5b0326108c03080e1001606dc8ee81b30aee02040b6948d1ce909467369295051e397c211806101c208ec7d3877b1cb6064c43f920482f739b4731806101c2107c8a08e770882111c7378e75010a0d5ca40817a849739dc2208e6f088e39d4a408357010a0184070841f02f752248ee91db290a0eb20bcc179088a08e40bd824a82f308c4007817880db003c221806d046205e2036cf8f1ce60f4c2218e6700da0efc26092911cb614d437f87090e4e1f4c11786f905ba397409b80b7033e39a4091846507c901b61ad8e6b00760d8c7378f8f1ce60f4c22180e104a201b214fc30725cd0a360d88069028508c61188e61007203cc72f80f71ce2016c067893f00d608e43818229230248641b442518e121f4c37f87a3084215a4735900b00761f0c1aa889707c6197ca038e7684273a9c1d483670c2901be0378e62830b167c2e0413980721e2c98c806d1cc61bfc03291f9001e3f44109410f8bba4aa2086c10f0cd610ec225810d1fde03c472f8dc10272398c72d82e7109904e6733878b0bba42e432d86570c0a094487d833b1cb50436733866b0876003c09c8b93019a022c73281851cc6177408641859ce619ac21d818523be170c08641858f1647dc8d487790dfe0a341338e612512370403983d1079639ac736835b248d04e6335843b08f611e4733800f0b06162473a8e5f0ffa065c14f8e630272170c1a78657030a03321a7c063059b1efc6e0429f9cce1e2c00780650bba4aa48de82352926195a09cc78b001e2554a3d8e651b82022c03180cc821f19ac21d80f7021e170c22685dd0bb637047318e6d00b611e423d81391ce6160c2c48e751cbe1ff40cb80d90a9e39ac2078e6f010a4e9a09cc3cb027239ac2078e6f08520d5c1d7829f0f6a477c3848e6500e20b349754139a60e396a087c00f087603dc0bc8e630cd6043c23d85830b1239d472f8197027237044a38e5a830b1424901417984724aa209cd4a504861d82087c43b0cd60436893865a80870e8c7384021a8e6418a009cfc51cbd002e0078025004200b40bc8e6d021e3974085810d0016107c218842f0852) (q (ReplayFast.packedGroup 6 0x14731806b1cb6001c067800d1b82016c8c18003007246e473082dd015d01ae00580830102399472e802183b20082002ce5b000a39840e4806b0dfe46a4173821680d70014730800d1b8200e400380cf00d500160538e670022396c003800d1b82003c0708005033206840c98e5d1cea397c7f780730dfe1c248d487d3021a39b495b8e77249e1b7416e834b2312155a086c0071cb6064c72f8fef034239d40cc8e5d0022030405e80bb001a370400581c1021a046c73584650cc22dbc091411b80b20d6c01881c703aa086427185c3258904360038e5b0326397c7f781a11cea00346e083cf07a604347354073800e396c0c98e5f1fde068473a80cf001a370490980731cd651dc1e98e6d021b4a2c7394005814e399c72d8007019e03040068dc100b6202c8ee918313121bfc8fb8005098201cc10c83a50b8606e2070ce5b000e033c0068dc1010602040598e651cba3d548cb40a79cb6001c067800d1b8203cc8ac8e5e8077396c00380f31cbe064c07b8e71019e03040068dc100b6202c8c186ff000600ec03987af1cd60f242608e531cd9004600380cf001a370472d8e69033e004492c8e62802300440068dc1014e00e406c40a79cb639a40cf800d1b82016c00380cf230639a472d80010012217c00380cf001a01ac6e040119cd20384731810d002239ac00580831cca07640428e6f000e02f44718e6100120b7472d819f019e00346e08131232a48f2008c10d0102397400482dd1cb6067c003800d1b82002c00780a71fde397c09892150e5e05b43cf8010814f0b7472d88cd001a370437f80a6821b0b7472d819f000e033c0068dc100b6202c8ee87452382043472d819f000e033c0068dc100b6002c0078fef1cbe46ac2ac8e5d293e3cda086ce5b033e00346e082dd021a1bcc733410f83a23f6a086c007019e00346e0805b1cb6067c8ee91c105ba002c00780f30462397c35b8223235613f472e82bb293a4672070c21505e5036673080af83a208d41134007800e39b405780d90886522473a40d9801e001c7368067015e396c0cc8e5d01120332053c03b079e51fa021c1931cbd00ce2ed9038800f001c05b80ae800f396c00380330439001e0198e63014e39c406c800d1b82010c10d91a90dfe1d8c3d087b5015e1e2c0868e770a920f2c739806b000e24fc1d98e5f0982396c0d08e7508724494843865f0d96190a06cc5c9021a39da057c0430066398c00682cc814f0e740218033001a37043c5800f02f60f2421180af1cca022c0668e5b01b221c405340d9833e038473440af8066010c1ce817b015e39a406c8e5b01c3003c0cc81931cba397c0448dc5019903660418423001a37041e480430f16029e02d80a6815f00cc73181cd015d029e40580a6815f00346e083c9008600cc731878b292200cc1718e628067019400780331ce2471473780d9015e39b206cc0331ce201940078437019a00a42f183a8815f00cc73880650086003c1ee80af1cea10e48de80cd1cca043473b860701b2043473b8439008600346e0847b294604e42f0888481b30434732878b0cbe046c30c8e61046a2252057c0331ce2010c0868e77291210a4042878b001a370402d91dd23b604cc3c5800d1b82016c39586ff0b8642e491e8e60814f1bfc039403380860a2c0068dc101b239b405785c30bba39dca3c866101c21e2c0068dc1014e00cc003803b007221147358e610f6616fc0e8877b041a099414840e18cc2108c0068dc107921e2c37f87090f561f4c1a840af81b239b4021828b001a370400790b91cc200e405387070ef6503c057824b255102be06c8e6d00860a2c85c8e61001a370401c80a70e0e1deca078e770f1602bc32f806f1cca0194021828b001a370400791bd051a4b8472f40d980861e2c0068dc100b6178c96e806d1cc239d401c842529123a9c73780852305010e0068dc11cce03640878e710086398c2f181788087399c06c80670086003c0708e61031e39948ef875b23c20654a4780e11cc2063c7328e670086477c3ad91e1032a055c06c8067001e0f7406688930baa176c30e8e770c0e22520cac1cd02ae399c06c843d088a39bc73b922f2789063e0ab810f1ce2399c06c8067001a370400791bd243e4ac421e865f1cd639bc01d83cf0f8503860878e711cce010c0704157821e39c47338043047e08e47308e6301c3038437f91a925bd03860068dc101c248f2087ce6701b2019c021800d1b82003c6bd8d7d089604343388437205639dc8de847b1cca043c73181cd247e08fc10c8e610eb61d8c8d4803923c21e8437f914f1cbe44942c48e751ce61ff403883d11cd6103c7378607278a18fc1368668821f08e42f192a881b3043c33880d91cc608e415140d9821e19c40c78e6d001a370406c8e6f022e39ac1e28e6d031e043c33880d91cde045c7358353021a065473b4117881e11e206cce6d021e043473b8671031e00346e08357022e036472f8157032b10c48ec940d039a0ce20abc00d1b820f2c23d85891ce5045e087810d1cee39b42188671031e010c0068dc10a920f2c23d8e732946162473a8e5f032e52140ab410f831e39b40068dc1001e39c407083c9021e3994045925d1cc6065408b410f848e06cc7378e6d001a370473883c9031e003c0db8e6304724214087925d0c3a1c3c73b41b7808600346e0924b0f66) (ReplayFast.packedGroup 6 0x19848504773a1fa12f23b7c33517dd1d9626584c921451d8e3b184cf099242ca3b1d0b50996430a3b0c6910ebf128424f80308203040492f474d8b2606a42c543af8dc616341d7858a87b34bfc78685c081fb1ab499b93fb13b246844ea875513a612044e780fd13ba17d44f0845d07b222f47fc87d713c6200c2bd85f30a62276c94f854313bd0f661bd874c81fb03f44f08601133503f69fd89d9234227543aa89d3139e0e9424082dd08ba1c441b7837b06ee276c4e8875b13c603f44108f6d0d4214c429993bf13ae18cc02185cb0b36277a07ec6a109021ef43ee87e910123d3426b80fd07b11d6e2c1886d1e411d5635692488e9b17cc4ed43d98d42273c22e83a50b020f6490a84d68e9718a41bc84088e9316b412a86168e8b35846b1430984760c223a1c08b22610c6e0d5831b163d1cce64b8ce106f633d2398d00d1d6609a4808472f9372356a396d14b1a6a35da395c2e71ee519a6334912c807b00f406a826901fe05cc3b245df963e177c063856927491c7e07b847a8e37020c03f8ec08e330df456993b28e2f131c2648f688e2b106483584148e2313d48a4941b07a91c3e400857a8e1318a442546f98b2e4a3a379d44b0d16367a378c4f7091214cc83646e98c8e1b7a373c62724610936349862704991b6e34981d68a0304442804095812a472450546d9a19e0a22368d17d17011ad600c94368d63069c11b4683886e45da33bc02d003e04ba337cc050c5a3092334d09f129d19660a78483255a508a320c641138d07ce0f981fd0061190632089e28c87451c7864641866a27022f4d2c910650a1e2ad93010d621b8c14385e88c7f18e40cf45ed9d46200c34a837708ae13e46c4858102ea499a2f2c6950d2e2d1a2f0c6950d2e28ca277c62716e113a69d893e0850f12642ad82870bc213a429384410bca13ba2f5c9cb022a2d0a274c4990ab61ac427445e9835608da2f3d42128d10b463ef82d08bc312642ad93010d621b8c9ca81ab163d137e26f8c7e8bbf042c0b445d7891214fc26945d5866a1b4a2e8c3351061169e29f8c768253047c0948030875f03d41d7458389ea46ca2b9c69d104d15a61f5946a8ab3189c23e4539888214e22abc07f1361153e34a920a8a931b043b945438c4226ba205c62d081514d6360934c8a2f18b48a142758c5e09d228ac62f26291416310931c89fb15849e644e381ce1c4208dc5230235015602a9168896f0664a1a4117886a045a232c5232265118e343930481b3036472083cb078e0f0c71f40d981b2118c1e883cd1c91118e86383d31c75036606c90c888ab1a14346821a889b15ec83085148853498487b44258b2e0a549b593b2884714ec49d44219056117440191e318d215ea203c84b0f1a508a137c55f04dd067e314819e880b08940f143e58d2a362a1d6c37b075a4ce21f0c21f05f10ece28591608763053c7fd43af8876415a1d6d36b0b650ea62cb85ca81b3036486f43a39f4611e42c5439d87d60e1c20d405b80fe016c8e943698c421eb21b1c9db0c4e27821adc5610a56149c0d586870dcd0d5e066855f0ca214ac29381530d0e1a2c9b686e71efe18721aac64f0b390d4e349869519450d462cb935512da262a1a7c65b0c290cf63688664867718e4067433980ae12da18ec25903c50c1e83b82f885df156c24c8d7685db143472842cd9442180458e42a389e63ca214fc62f03d2203c3be8504853301ac3458db4852b13cc9cd42938232186a147d2b319520de4672428d89ee14cc91b40438b3e01ac0c2927903a6014413e80428517177411642838d421f8440c86768503219c3c787f30a2e0c3213cc16302d206b4293425384a609dc54940b181620eda13bca8d04a60ddc542426d80ae0102129d2fb151909460298040849b1b14415424b8d5e1b8a11bc3470dc508c619a8c3c844f069c1a340af849202ba110c8470cf216ca10ec2b30b4e26f2052c04f0149086e05883ba8433128424f8206841b14dc4ad41cd805e096a0e0c3ef0de906e62d6806a836f0c7429041b38056006c106419f88b619920cbc6470dc106561c684bc831f0acc0bdc12705b505e602a804b0291055e191834a8273023403293ac8267023421f9042824707a47a3411b835a45ea087c1ad02d50436343868f05ed03861d285d081b339041e78e4a819f189c2cb8665249a16ca05bc631275102be30f8b86814f18d433240738492511a037c1af0ad901b612b861a80d70fbc30d4043814603ac8a5825c8077106c010c0eb0145004e36186951ef1004621281a31015003e2088e31003e1e0a006c6550cb6110430d400b882202a2003c3e90b39001672d8007019e00346e08005016e003c0058fee801f0034009400b8f8e002c736800d1b8210942138e751cee17b4036400b800e00342118fef0025001672d80a70086029c03987070ef61bfc3d591f91cb6068473a81991cba00440028e6300d600ec733800700163fbc00782ef05e202bc73680d91cc201bc0108e6480df001c0678fd100de181432f86611fb239da06cc0071fde396c05e80bb001a370400581d1021e39ac1e7830706a6221c2e183ad1ce608a426094790ae639da057c0071fde396c0d08e75033239740068dc100da07042f3400f814e01cc37f91f91cb6066472e8011000a398c035803b1cce003c7bf8e6501b2072c6ca40a78022)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30aa0ebcc2d1876119c27683df17be075c1a982fb224e13c461a8c330c4e093442488571006204c3ee828715ba0d5453385f9186e1f0c29a836f18720bbc8a5872d24f230bc23f80eb0146049c31388491026165c4a486a103ca442415282da850f273c1948b45050e04547a68c2e89db30ec196835305f6509c61a884910260cac1aa446783ae0c46353850f0621054e0a9852a87bf30ec233862703ae0d4c17d83df0a62154c415880309da32346509463262d13b617d835303ae0f7c2a984670c4e156c42387d9185630cc995939b185d0f7e1a981d708ce0f7c17d8627277e18cc41588371856067c619446783ae0d4c17d8ca3199a325438c882b1006119c29885530ab632fc65784f3262d119e17d8c950e3233344158837277e18cc1ef819f197d0f7e287855306220e8c343926283af075c1d8c60114cd0dae287936083af30b40eb835317be0dac1d88c3b186a509c17d884910260d563538add168a07a49dd85b51ea630e42ca8c37224e0d5432793ed0a0e44d21d8cc3118760d4c1b58c3506a60f7c0a7862709060bec42583b10f1a14c4991833128122d121efc32d139d0dae6188c351876189c24182fb1092212c40991550f1a0dac0a783b10e6a14c41ee93bf264618cc19891e3061a112c33f875d0b650dae19589ce8497401430441d7985630b40eb8353186a092c618837d0c5a17f423385f519a1092e1be862d0d4e191c1258197277e180419881af06d6091c1a383df09da203440a878d0fba0c2c8b5868109e212aa276c37d0c5a250c54343df97ea2fe44a188150fba518c7d2436b8dea1ff4011424ba2ea192c35785a50c8a13b437785f728a5075e615836b06a6092c1ef8c9f26a6075c65d43df84960f7c2fe8c2c87bf092c1b58d01194e1fc424182fb28c63bf2125c36b1a021e8c1a98ca3199632dc1ef8483199a0bec384889b221a1e34411814f0a62496c4f5824b19911e8e5fd8bf717e62fd42fec37d07be415485f87ac8497092c124832d15ed0dae1b586ef06aa17f23d0c02b22c91bbe34393c30f161bba233c2fb28b10dae23384ed17120fd41b587a10bfb17f461547a18d4e1a44327939122b617e4a27446788ce30ac3d085fd85f620b461a8c2d0e320df4a3185fc8f431694327861c88cf091c23383550d4e456c99190cf0c1e14c412d86910652468419682a50f4232445f88c9b192a2d5c3d189e48f430bec416871906a6200442287a105f6120c1be884d07622ff2426c84d05f60ec45fc484d85f61f0a422c2fb13d2279c4f889ed0e12120479f4801900227aa416ccb7193e32f465c93530f85119e123833108ce1a9ca17832906aa20b46488bf1193632543d18b56905b0d4c38c8845196e327c65e837d1059211638c8353100221143d0cbf30f422d62422c37d105a2ff43d08b64905b0bec42587c30f1a2fe49658b6090031c645fb87a116bd119e400825b03c2077c23348018662091c1a982fb04aa0ca4a3989c913ca27c44db92cb0f1a1c2238cc6290c5a3332305c09708310ebe07482a085f70bec35f8c3c85f70ebc35393370d4e182c17d81968c171a9c400860b109a14c42a9882d0e320c9c5a283a7283a1b1c6198c2b139e3c7c61681151aa50e9e00b8327074e167c42280428e33507461682fb22b6193c3058719064a20b45a28c3b0cf62b7461a8c37139e07a408a894926d612b2427c3ef00d650cc295484d85f64c8a422c06b071e096418a87608e8f005c3af896b00611c66193860a8233005c08c43af8d8230e2188c0170aa647bc1d783108627193c3a343118aa61b7a17dc60b06820bec92788010d8219e461c912709e20c9c19183110626273c5a292ed053230b46158a67022a1c642ff8c3485f7182c3608c391002449c41382fb1855102e9d9936b27350bee3608c390c1619e4193832506460c444e78add168a0bec30c808f186a0f740f4840b0a1a0df4616482d8646182a413c3ef06221862410c01703ea25dc2d5876090170fc41ab48018d8630c23fec5ab2059182e3628bde84971abc12586df066218cc185867f0c1506461c284b881ff03fc06f819102de46423f7c3c520a11f7e2cd933a8e571cac7a48f4a8fa712041f247d1878a4002282c2490a091f361bd859726721d8e9b5930a819342440c640c78ec63dc2033c7db0c4e019a05ec62d0b2e4eba033c597124101967b082e72075018e8208f68802f21f403185f9017a005c457890f11d21f3448c80c9018e019c03293f70a0624741a6865b11f218e41d290411eb502f603193fb002f468400b406390fa018c05e81431726143c89440bd80c61f3405e89190402242431388e903ca019c088812b11e224e41bd85bb102a1f748a484b111f213c47fa814b224a036205ec7cd017a0194031824506520a823e7d0411ed20b8c7a847cd8c0221f2053c61f014d1f1e3b18f6e8f871a4c9ad431f8d220c7ca1747bf829e1fd23dad42f0c351ece3d98bf108b62ff23d9c45708ba30123d8c0ed02823bfc25f47af8c5248ea3d6c0d307370e6c30447ab835e4a941a4417582ea3a623d4c7a902e605c478c47a9800a05bc75447a38c4e1e860a787388f3f022499741759c1205d40b78e8284671b3485e41d18466012c41681d10be6234a3cec07f010a3a3a3cdc08115991e2e28f843f27851e0e0a792a682af030c0ab477da1be) (ReplayFast.packedGroup 6 0x358a0cac087011a02ec0628194950b2e6408c4877878a409217fc7ef127a0b9c17f887693cf10e423c47778eee279c1e283cf21611dde8558e2d079242a20b8c9310b8a0f1474580050eee05c47824a7d879e0f2484c47779e260f1478a47319b8e1cc41e783c9213241fc3bb901e8e63371c7158e250eee1cc24e7c3cf139d2986310861f157928ce519845708ba2a52519cab508b22a42506c09908f5279e71783c11c65187689a861c93bf44d481c8d78931b0b9c49ecde313ce24f20cec19d0342377249ecdbd1bc924ce4ef898c8c3b40e430e489785ce225a494c00d0c2d238672190451c99235e30b8619011a046244ec057073121de1738a0c8c7724f449488d7113a21dc470893285ff18ec17f87890e0a419c75f83cf1d89286e2df8a1a93bb277417382e31edd27767af90468fdf1fbc4ee4a1ba27e0e62506c2ff0c761e146ef929d1be5282e7068e110782382a4eeca0b1c39257e66289dd13e10e6e1cd895e9417385c1e08e188e170c148e5870a8fdf1fbc1e783c920991fbe3f79058806b00dc01a8004940337346e983c11b9d27ae71383c11c51277e92989de93d3381c70d49e7879e0f147c0470b8e16419c7de800493cb10e42c6433d8c6e0cf24f1c68d06d927867c69039277d092660682491621277e9a78cda93bb2ff466d8bbb050232f24ecccdb19522eec5fe924315f9275e4eb8cb3194e13cc66149d793ae4cd427a8d3893af342c68c49d59966329c66c8f17198527461bd910b2671273e1e28fd293971a54424881306f616cc33e8efc931b4bf466c482599ee34fc665898d08b20ddc388424b874a1c42069c80f104a092c06949c9984a1f7c61049c783ae2d9a4dfd1ff014611c42c949bd85720adc2e08387071e00c21c6c38b28ca0e34a25494f84ce253a4dcc6c10b32463a478cc4d18b630d46a68c408aa72aec3138ac4861f115c5b842af99be116c68a414fa26608220a6c9db17d223a447882af06160c3c63f8331029a053c63292690aa64aba4dbcbb1176926d66908ce30df2329a312c6250c3e2baa4d8cadf18a6313c0578be0935f117405349a788ba33b24c6cd67074a332a4c4c1d7195525de971832092db2f5c5e98bd50fbe2f2a1b2c3bb06ca12e22ebc69d0bad25ae313894292cb075c667479d81021e723abc6c10ead08863498220851b1b0c146482f8d7e20ba4adc0db24c909de1ff827681bf037ca4b49558c5a3eea4a7c0db20791bde34b86f68fbf1a843ef4887a1a2427433090d6896b032c44343958d220d8425a8394928f1a3c24b84950bfa0b6a49fc4df0c5e2b4249cc37b06f23002491d38b18a901ce5958d6317a235940398c1e832b11ec20b41218d1e4d1415b8121032a19fa358c6b10dc523e647c8c54924318dc6b5472f94021cba48ec15f0a59246678094431b963e72487c6c50d82298247cc8f915bd24264848ad50c422b5a484c6250c5e2f5247ccbe100e631421b4c369136a31ea478cae518f601cc5f448e995ca31ec1248be891c719ec25548d386ee33e2466c323069122d61a282f6915f266c52a814f14dd226e36286c117d913ae3468306893b127427541f7892e07da101c8630ae507de10181f7006104a61ab812927e5225e77a8e591f2e504c7f146b9a7120bca275c6b909d522566a88208902f205c6384893883a11ae239846b0199224606080cb0389223608a83e485473c5c15181111f892176362885c821b043483b472f8e5e352a0f0c1e10c3122260a3814b00924452443cdf9284a4bb2276c0bf21a50cfe19f80cc825b21ec2764121825a0482442c38d097612e41c28128871b12541ab8129071a12fa43ec4190a4e025c3964251882a094420c487ba89212ea438c1af0199217e08281688243048401842bf857e0be2329c65301990876396821c90bb1b0461142d18902045416884ac90b751a42b3485583fe063a429c6090d210a0619a93f10a6e053c14048519bae14a2426c62f137d21161f98614905b0f74a3445e9829e17a2405c2ef284e3332118cba304622f7a400d0cf04c11b6634991d680ab015436c47fd8ac24c8c0d592ec8f5b159c11b47098e120b6a370d43f0dc1075e0eb91268f470d5c25d41d78a1a075a3cfc72522b61a9c36e943e8207069c08143b38d4e4efc1d982368ee72be40f48b608767032c32b40c9a7ba0ecc092850b037e12fc2c9858d00a6104c29080c883af0ec40eb4017802e1dca3a1c0170e851d8600b879e8ebf005c3b0472d802e1d7a02ac01700a907ce00b81f28253005c0944293802e0a4a10cc017043104ce00b81328e43005c9da421d802e0872324c0170c911c6600b91c48e13005c7ed46f5802e238a377c01720ad1abe00b94708b43005c2d0464d802e1932340c017279d19fe00b93a48c8b005c9a44609802e4e7a2fec01712ed0b0e00b82c28bef005c50644ed802e49c224dc0172541119e00b904e87bf005c8de435b802e1c82103c017040d033600b80cc8063005c0184357802e43f20ebc1d718590a5e15a86a7162d075e0eb835305f630d461d862727ee30cc14b89cf06462d1408a88570fba3d348d08c2e86ab16ac24d42ef8c5e189c57e4297864e075e1d881d6850f0aa424086a10b2e153a0e0c0170c8e3e841f7828703820d6c14b915d06ad070632383ef03c20702143c0170182032c405424d86fa)) (q (ReplayFast.packedGroup 6 0xcac464830d04921af4278803900d247ec25a836f009a05042ef86811d121064423882b08961ee441b83db13de27c405389ec896b107420d879901e21c6201cc14d05b61a240398b99024207742fc865506460d241958329184e0c3434788010492232415c82b7058e12d44ec89331056407471c907d106e285401c44b5896a0dbc5f78163184e1af427888c91096211c3c687d923422b5c3a589cb1f4a22f469644b58692309c18691a10ea6050c200c89126c50c3699b830c83bb053416d82b70d1a0ca419185f9161505362ff85f9029a0c8c613812b23420444039834906520cac464840103ba0dbc44e8569039a1b5412488470fb212bc241848126b234bc9ad8d2c83bb01cc194832b03ba47ec03c841d2726106a0eec3230bf24684095814d184e0ca44648401022201cc1a481dd082a1d4c1ee893313aa229c61a41dd86460cac2fc91a10256053461383291192100409382d500e60d24225802108360f7421a871f048a097c11781dd049212d49b1814a896b044427886bb0d2211fc41583e5106e2ef433287f6880308c45df84df124613d44e5414d825601cc5cc832306520cac08e8127023205348fd80791c06186c200414d80e617e4191832b065204ac093811d029a2e6408c8245161602ac01784018bfe2272186c23109be248c49f89ca829b43ec5428928815726ec15080f7083901ce194832b064617fc2fc8ad5096a309c32a80ab05b61a3c152868905721af4400850d07262b6c8d0807317ee20b4200407395aa309c1a4847515b60abc42588190f1a440c1c9875323f60504a338ea1061a01cc5438c13189a2724412407388ea01cc4f187b3215502ae2fc84b5065217fc1918111234204ac0a680ab13b2275456e8c3512661522055c32b064617e42ff8111025605341c991a1096a19541948ad508ea0d2409380ab0ea604ec09f8c231f1a0eec5b1802f04c614140398aba8ea71ddc1de83bb018200bc5b744b5865217e419184b5183d0abe34982af15f912d619183290bfe17e48d084b515aa0d24088812b0726308417d8353186a30b442387d90ea630ac9958c3298570bec85687d306fa323a610c5ff02560e4c19183290bf2468425a847506920474610802f07761ddc09f8c23a732308c85583c72151308e1e183cd2161308619183290bf2049c585860f8232183c04588d6896b12d460fc2db0d1a0adc58544b5822204ac0a643fb87f64ca425a931a980b01dc12243679d4e0ccc1b383b5069d07660608929054207641224c039e8a0b9c7f44c01a0ea404c1358ed097fb2c145b748e991d241f22dac5970b963d0c2da4bfb981a347c68d8f7716211b561a4824911922ef436a4acd959a32a25decbbd26964d42566cacd15e11fde6938d230fee34aa4f1c37b12720de45468f1119c51fc634789e288030d2423a893317ee4304857907d185a30d43f8840128822bba5fbc231069224cc6168c35114e42bc1be8c98894f21246c48efd1026129a36acc271056219c62a8d050da92fd62d5861b839a186a3b6cc1b0ed92c16060865a8c1f19543078b0497c709043bb42498d2609225dfcbbf18c52f1e12080d88edb33ac6998d0d1a86120c3b64bbf974e0cd45f14bbd9a564cf46944b2580f2070c0a54af78d7e49024c6c6bf0d86344a4b6cbbd178a1be45e347018e0216ea3a9c2fb09e2141c25883e50902323c1be8cae8e032c944a4837d0e651b264c687ee83db0fcc1b641cb8d261b6c690935b1a4d053626f8bbf124608c45f5869306f6250c40a88110fba12bc33d8846807300e403887010ea607b483281cb209643ec83e40af9192309c42386c9109220743cb8829029a33246658bf715ee02bc666414d829a25b21f1d157226e25741f1837b0b2e34825d8cda506a635cc1e88da094271a4c4239157226e20443f889b491f3165c62747cb927e2f545f542498d2a36641248d1a8e9723e45d245998b32455c1f145998d26211c408895d1ea616645098d5d136a17b467e42af8d2a0abc6d144038caa24cc56e901d20fa09ac76e4073984e1a4c364879710ae1f2c423881100e62a243a58ed1128642ac36d840319f92b6e11884df17d62ec45dd474b8e962a244a18cee91e3211c3ec88f0939b1afc3628d7f139a301c0478ada97e7061434087b497df02fc5b74bed8d16384c1ab4bdf8c5e2f562cb895c97a7406476c90931f9248ca303d0bb20f6181c8624bbf8c4e18b45e08d03066a30125ddc5970b661be45dbc37b187d2ec64098ed4963f44dc26f42b5856a19fc0e68b1e92bb1a4c4ae433386663a9c0f04b9f98fa11646204b93817e0a825c3c34902e219043bb4b819c6a0f148594b6f8542516a5afc25b0c392c962dd8f5306fa33fa58fc68d0c3619fa58bc5691d3600c2585c25b12512c162d588d72272196a30dc3ed0c352bf634986951a39248631a892095af2e7c2944ad595aa18ac314862716092b5656a8b310c6233e256ac62d0c5e2c2a569c92911910f8e6658cd119ae249466c401587c60052568cc03177e33dc582924319f52b365db8989194e48345f94abd99263282543ca8716612aee5e78c1d1aae2c949068d5a950f2a1c5eb48d391a6347254acd1506ee33b2546c37906f62c02544c37906f63372282c505051e35624ecc9d919ad2a1e6b88d1d1ada490c61245059ab21d1460f8b2b0a0a) (ReplayFast.packedGroup 6 0x11d42ff941d0726075c1308143058e23bc0a082270b3224f4878877703fe0b4c3f786c910420c0407d87850e4e073a130d12709e217fc0eb941d072618049fb847513c21a9c3028329058e12442a480a904c207940fa823f0482096c25e81710a2e14e47158e250e1646ec500453988ba11644f944bd912212f2130c3290d4e4fdc89384f10bfe075ca0e860115aa0b6c2c4868f0d1a0adc15c80770f6a096c1ee88d70c6609842e689cb18a614e44e588f88b9b31946378c5b173e2bea2ccc32905b61a3c344868d056e08bc3da8bef048a0fc411b84670285162619482db0d120adc1178549054209122a4c0bf01821eb229cc9cb12aa30fa28bca0313f627dc28b8a0e8a0b3a2c7878004897b44ac35844a9868e1b8224bc6170c3216ac1fa449182ce06ac0d686e282b315840ac44558e4a1b7a227cd590c5a33c2027cb23009e0084051841501824dca201cef71d9a37547788eed256e3ae21d6c3611bfd055e0ab872d075907b639681ec87f70ddc1bd89f487e70acc17c43e380520e649f543bf8232186c01843ada6f245b4294429380620fcc149436791ae022c08c884500610d8e49289751e8d0d7e08c835f0d2200bc897435f823200c496093aa802f251c00b8691229a1c221abc5970b990c36223834e860b16942f842af8c4e18bc59b427995aa20aa130c6c30d8a2f92124d28518ed07663499458839b36fc4be83cf0fa105a622783ef069d053622a861c82431afc4e5410187f6179a057c8ef02850036300800c8157013448a40718c5e189c59540398b5a183a006c323069200e42fc80af046200342ff80710156143c35e868905b609040a440ab86520cac19182d900ae143c0958393113a26fc0e6840280e317fc1948323055e143c35e86870d1212ec16d81ff0501003619180af046217e401c8349065217fc00682d903ea040428786bd0d0a2c2c32a93d112662b348578f2d09524312006c0af06520c8c11885f906920cac163800d0caa24cc80e90af008a2b740388e3923f6090c76e8271212d01c60a68070801b02bc19485ff10160c8c11885f900720cac0b486bd0d0e1a2434c84b905b60d4c006813b0b1a14c48b38c3c801b1af43428b0b03b20d3c00686170156441c2c980f7a2320912057c5f900720c8c1a48329065603dc0f281f5040209e40908c2711920984281830d04920f8c05741dd8d060ef2090c27901ee0b4c0ff820103ea17e401c832306920ca40ee82810a060c340b48241077e04845c0428180820a041c9427981ee0b6401c850926f5040628484be81ef00e408080390a0617e407b836f0bfe0c8c1a483290656015c1578c27119204ac1c9889d061a00bc016835f06ba07342b4850f04f209244df841908e202bc5b7813b04862f4c1828357184e1b6c9ad8d44860b309c182835789ea072a182cd49179a27f460a85e91a610abe2ff8329064604ac157839281ef00e408085f901ee195401c85030bfe0c8c1a4832906560c14186836723f604ec1ab813f287a03c42c6823b04864a8c21c8bd308f20ffc1b183c3216e018c4db436786460cac19485f90bfe00e42818305061a03dc1a48753287a0d9c2c48bb1077e0eb405743bfa15238b41e590ac875b1954090837b177a43121b3c14b02d3143c01c40f7807203dc080c2db0d12440207bc0390a0617fc2fc832306920ca41958305061a03dc8fd813b0202106c0b48356820304ec8fd85711d4e00341ab813f01e210d423c858d07fe08ec12192a317a60d8c1e1908f1da63f0c7b480631fe603540804363a15242bc8098ed11f823fc4030886486af04ec287859281ef140c18683490ea603dc0f08bfd087616b41a740f78692140c1868753001a10d40558685220102ae30b80ab220e11e407b82448157185c88380ab04890c3626f8beb124624fc5df859707590036306800c860b142473f400d8a720032157cbf5113905a609f80f113ce16320a6c7050f120c12090c3d1078638ba039c379176d00e619183290072079416c81f5040207fc0398b99024209842fc8169029a0abc1a48655150e23a44908c7a855f232461383e282d30d5c565412180e600e416981ff040207d416c832906560c8c2fc812102d20104140c3990d0a186a0b4c1e502d20bec1a9880b186a21244098281052b49e4010914a8503257c4a489ed17f22ee465c8cd5050233020b4c1e5029a07741a48be30f320084701927901ea03c460d8167161605c42ca836312ba276a0a6c23109be2fac491893f1ea60dec58f88150d7e19ec3ee870d18ed048601c81f503fe0b645f68aca80e700e410081f503ca0c8c1a48329065611d456a8073184e09842fc8655029a04841c98599150e30d455d8bfb08ba2b441bb90aa82430c8c19583290072080403982d903ea07fc16985f902421ad41cb835706c21aec25d414d8f96137a090d3bd08ea12f46fc8017092a125c2488169018a23bc31d83bf04822e1a039c3290072080456a832b277a11d40ff81f505b2079419183490bf201cc090814d139a0abc423881103ba2f8c61a87011859077619983670b562d7a0a6cad50462137c5f58adb12462eec35f86c52342205463b8c07182e1f7414a412197da12f2039c3970b562c2a01cc0731732053416d868d137a07740a682db00e62e6409085f90d121a3c19183291002309c15c82b70692))) (q (q (ReplayFast.packedGroup 6 0xfa40f085cd87d210ec20a45b5a70a05aa2d4c43526c516264ca861704b200c2107c02f041d154e2a992308ad7142c2c940d38c66034a18ec6270c5e2b3a160c2c10639154e164895c8a9324e45f845358d7e2f52227c627089d127622a8b970c522daa24ac2a905a110262d88408863b16b418e402d805a12721d9c5a90765064624a81908a2f1a4c8c744ef817621f2275c6c30de112f69168746833306643cd44a382761ec2211c69d084512465b98b9d0df2271a246c6270cdd115631684ee884b18b43138d0288130df41bc898885a72a2454a42b585a60ad2202d46d25810fee5ff8c17180e343c61443f993ca164a1f0c7af081218cca05436786ce322a16bc7d705ad0f6636286c1181d0efe34584ea820f041c1ec43b3857a10121c0cb7f16fa2dd47908b7686e7296c52e8a5914ae43dc52f4367990a311461e8d0f18c50d7e1af8acf0c622dc21afc6290c562b221a9c6c514c90bfe19892ca84ab1174663845919e501b61f788c100da0d3c22380cb02a5042e1f788c100d60954018872d0a5a35dc08585ee85eb20f48334231977e08c41d28bea85d7420411e828885c306ec0e1864882bb0fbc460834f160a10ec38a41338266057216bc8e310550b569e9867285a718b43178a1c856b28943188a9284a311cc12842a194c2154a14ac7a122e50a0601380290b5d098601280290945089e10f856705360314357421f817e2e0a100c3e9019907fe30c81f58ca203320bdc44f0c5233b209bd0cf04c5034667f862d1ad102f631486271881024631586271449013e34582190b8101062418aa2807712341c0401786fa02f2006c62d0c4e2f02001c5f923420c8c1958091001a05ec00b803b02560474356885506520acc12f86010bfe000c020821f046a2c5c5cc804e80831ab41f9403b802e05ec00686ad0c020acc19480910bfe000c6e881ff046a2e6417a80d12762010414080a3026d005e0bd8091001a0ca435682b304be18042ff8003002e507442a811d05f2087c11a8b99009e15a401840178d5a180415983290bfe000c6e881f503fe2e6400b8041007608020bdd3fb001b003404886010f3e0eca048c261044e000c0bd832917ea1ab4300828110aa0474542809107e50a063568601000637445cc820084c34fec0bd4227800605ec1948bf50d5a0acc2ff941d10aa0a049f582011ba204741f083be840308d415f85fc83971a8407c41939c5629f44f5417b86520034353860100064fdc5cc817b0d1e1a3416a82d3056a1ed403b83ef0b1105ee00693f7283a1a9c30085ff0006064c0ff817a83270a040c982950a91064e0518e0282bb191420c41578d6622d2027c041009e00c401dd2c100760942027c02f043e013c0f14137a582106a080c56102ba4e0a001c32b000502be22c89a680070c8c0578003001a1ab415983f3043e21540ab82f681f30e942da40afa34202ba068c2b31ba207d410081ff002d02be001800d0c02040407c813727f617fc1c9832916121ab4a26811118360acc16e82c707e645ac11d84f105ee0cc40688193015e20ac4788867051e4cc440b920725f102be057835283272c2460d876d0fa63152068c65501a236245de4137825603e2068ce4501a23b9a080c0f905b2000c006818f0006003407c83290c021ab41f98091023a00e207cc003001a374415986ad044d024610f8b0a800746841948091224e04fc4f085ff03ae04ac1c993f70c0211d408084f1000634040578d0107f6212c42489cb1046204c4d889b4815f1a4c1fd40038652000a054c64708aa065a001c091023a049ca26860127ee449c3538475027e04f400180a905660bdc17c8345043e08e477480f906ce1b7409c852a8153024409585ff27ee2784893860108ea075c1c9813f0202000c27886a7289a04740938111058e02a411780af0d920b5c41088bb118e22dc45f88cb084a230a080c6c517d224e407dcd751b560f246d440af97de096c1178ee905fd02a615b85ad0d2211fc1c9893d15aa0f941fd86931092204c4b682eb05c248c462740038bfe075c893860127ee11d44f0809102560e4c09f813d039a24f40c986a7023a049c163885f01520b7415982f705f20c04883823504721e143c387890e4e1de43828137026246ac1af88d7000615ac8a783731b921cea054c09110be17fc0eb91270c024fdc23a89e102560e4c09f86a7289a0b1c2a482a10152405c87882fe81532dbc122802f225e45ca048c26101f60ca405483f9161204049fb81d701220794248889b1425024607d832904be449c27880a907f204049fb839303ae180458480af008e05042488091051e0dec546837919c614d467040918db6072c3628d8f1b1a360c6c080911b35072e4e581ca89232c2442e83fb93b6313463785ed188102be057832905b61a2415b822f17de091411b81430abe119a080c493020237e21fcc2011bb61a3c344868d05721704a34835d07ee4ca422086de8153180407d8329058e50742ff93f7224e1a9c4f083f90726075c23a84bd0a9213c424880a9054221d42e681e5048205c4385851713a614e41fd8e3e8b9b0ca416d82b70fe22dbc03b867e8b334efc392915a81f703ec130cdd105661acc113c23505f103eea0e85ff13c20e4c13080fb00ee090416d868f0d1a0adc15c93e9039f07b401840fba7ee180489386a713c2) (ReplayFast.packedGroup 6 0xbec31386931092204c61b894916b607f617d85b103ae189c34984810d4201cc0228b6680a31d5401680710bf2312c0a6836f00062d1c6238c4f0b2e189c34985b100e626241d2845d008e0a3456f8c4918aa31440f489e124f20fbc4ae8d9100a217a2023c047135d079e93c85df141a452a0a6cc53026b0dec61d40458b2e154a01dc5970d42189c4ae804503ce0b24373848b007504c624082cb0fa5033e35f863923c501c68d08755019e17e403880030262189c09181350f861b1417d87cd064a304209accc1171a34dc24084f52292272c3ed87dd0cf219d409a41238c4e1a4c08c87c310ae211c3ee881102461c3425584f3196104c606785f9000604c46628d3b1abe2e4424086a12292165c101413180061d5406785f900e216c416e8c830b2e07f489381d709e20cb40a686c7042a0c045c28785064a120435083a5229205ac3938b4322a21f54158853d0fc204c426b42158b2e08542db88150fba4524a0189fc842b0b24630816b89021a842a7414d800605340b586c5064a17aa0fec59703fa1a6c10d8b65196a120427982148437088c10d8b84844713e434d83a50a76454210dc4f909621f8c0848c6083fb165c66d8ba11a9212043508203229101c68d0800300e207f43138693043625aca2c88150d7e19ec17d87dd09561f3427891271a79086e6608b8d1a6e2c9c0f489d083fb000c31386930232211c3ec884910261f0c89b930b0ee619f43864071800607f43178071063a0bbc15782cd09f2165c24086a1042b22f4101c7db0fba04d6409813483fb053433c867b05f616cc40a87dd22921c3469d40cf805a1d542fc8c531896189c3568693042a1174067912709e2108433c930b102a203c40488370af631a433240cf842a117436d86270d26080c2838c4f0676033ca2c8d290c6626340fe88c0842b0bec3e18ca484071174101833b189d080e22e8d251a1a25ac27b926121e907f62d5866883d7129c33c867b06fe16e20b5c5970d2616cca2c88150cf64d7209ac6930b6616dc36382c91081048e33e930a823319e433d82fb0ec61c32068c4f901a2250c07dc67b0bfa2052068c6931b120b3c25340738d7e18e4101402d8eaa00b414785f906fa189c34985b100e60bec55e88490dfa0934646863f1311011e78d87de805b011c07d84750eaa000c2d886c70c4e18b4227845519ca326c27c802d224e0c9428385f9091a33a414380d0805b189c3168c9b0eaa339427c894d129616c4680800308aa1b1c1c982dd084a17e406885970d3612c43f1810919d2141c0168f7b0246408c0fe81f3178e04641da8ea7069d048e0f581e70592153c2428487210604d2084c4f9090214ec8b740fb8d5a11d42d887550726042489381d709e2141c2fc89e102d603ec11d82fc82131d542fc91a108ea16c41c98109042a048c89b42158d7e0bec12a8daa8247000c34988470fb2212437e87c910261f0c36d85b30b2a19f410a89d7043612bc1678122843733841f08ca4842b16cc33e8595095617bc65283e11a41042623a85b10726053435f82fb1b5604246b2414d8d26212442388130fb2250c6698d472292348a023c04722d5048e8828b8c808f1d5402385070b62048c0eb86b3044613c431d89e1047601cc13c41238a0e1ab4111821509e216c431d80030d2608ec0a6828f06fa165c09182fb12ba211c42587d92206086c0f48381002e2d5a10dcaf315e24e6c5774123951a0dec1bc8ce702462da20a6c31b029a0aec10d82448697407c81083c91415053618d9107048a0534341431b8d260beca2c8af9109a2d82122c4750b620e4c34980fb28b221244e5881316f6134458940478a0e011c2d881d709e21d541c985f913c20bf403989e10b62075c3598475072618ec12242fd868a1acc03b807908c6500417c8609019a2e241b642798b62075c23a8393048b03ec0b5c69328b2272c69184211a2d011e2838755008e000c27885b1072618ec34986bb0bf2091409f91fb02820bcc231940105f20cc4156831b02d614142dd86fb1286516440a86bf0d8a1ef41fd42458eaa17e435d80030b6218ec13c824503ca0d2c1be816b0b2e0cc44ae82fd0a910d2e78187b709e244dc35f836684f31aeca0a834a82d705ac35f82fb0812486a0b5c37d0b2e0a3c34985b104f221244ae886710264cc4248840903d22c32023c7550d6201dc09f8047028216c431d850705e606340d5940108c6000c34986bb0bf20ab415f82f902d645b415e8527097a0f746138849142619bc4258829051e0df4881925b0c391ac62d8863b0eaa1ac412281e50a0e17e435a837d1ea6204c19386931092152635f86c50812152235ac4f1064e16ee2dd88150f7a44dc35f86c507f632121a5cb9306951ac65c9832706970d2c1794683984e19be3498a130db619ba1bec5b106fa1cca100c64904021852035cd77118201ac6da84ed035a1d0a337c8630c3b2d440f48b390c3a2cea322c6db226e51645a881e9166918ee3008ad48c631a4c79e461d966a2ca47908b1a83c30fa40f0429f901e0a7c37284d08c3718bc50c44b1901e1f5c25584b10cfa220a1d4c6330751183e2d889928c1b42047b280f1083917f63ee870c8be320ec17c45ef8b66250c33e84ab19c10d161a282f286fb0df462745ed809a0e622f4c21103a640ba186c30d0c29179e0e982448bbf)) (q (ReplayFast.packedGroup 6 0x79c3aa821d0bf617cc6458c8318a62d4c48d891702124684630410989f2042210ec6ad000e31f42fa86bd234213c462d8215969a31fc483890b18f23134084c53b0b0604247ca886d0fc61f9422f84510da61f5c4028f4d0afa04548ce41e7819e29c48d0875503ce117406785f304420854315821c844313e427b8c46842b179422e821514f5087656f8ae115da2b9c29d8f94840714ec10d41e7800e29cc067c0070c02033c893941d234217e42ff84f10052075c1018b97166235646a08d1d1ad212041d286a1043a353c1108531277e4e749918633184a0cc436282a91e2235b411287130c7616541f78bf5109e4eac43c81e6844b30943628f1d111a3bf467c8a0f06de079a110c6a1074a347445c91511f2a1fa41b788d308961bb48a58d6c843b1a841d284810a663fdc45c915119f21f8c3f2836f0fe6201422642038bfe001c2fc912709e231bc63c802918b631340eb845d0d5a0e943508f950a624efc3198ae50c56108433286792831033e2ff8202802318e434d86bf18961a540678af7234a11844808905060600443c2421b8af63c949aa42158d7e033c4ff923684074684003875518de001c61a8601000e17e463e8007040618ac5998b11165a1d6c58c4203800e07fc01482030d7e31fa101c45d246e31fc29d8c5a83ff13e468441fd8c4a2ba43158c8683d71a5c51c41c18d2a1a5c5ba8b5116ee2df45bd804716b1063e356839109660e2442941538c7235ba014c6950d2e2de2003c00700522202003d3fb000d01ae55581531589001e003832900d504860eb8c3c81a30acc2f8406b80521d5403585f5234203446258ab1154a28dc54185970d42120499c837b040503460148a670eaa01ac2fa91a10d5a1af427880d100520b740908a75008a29b2090c37b024228d451f8223147504861bd84b10f6e1f8c40d8121155a2b0c24083a50d4250142cb90f507ae135c2e7853d08be465a090c37b09621f8c53a810914d901ae8d08755000e00a4035812115322a945418ab506f64ce431387db0fb2048e4098220824300a42d880d1024604840eb818f147a2aac99c81530faa2b143c6864f28aa0c948ad824705fe298a0c7c5b103fe075a090c12302422a2c0ff8ac682d3189c08c802c8243048c0908a78824713cc27c8a80824307f453340d1805229aa038c1191df900b677e867d0db1008e34d869d1551001e06885b10242449c19184f103ae1d540148007004617d46258a5d005a2ad2011c5b10c060c8c8d0875505661ab417c83bf220e008c10a400781a216c40909127064613c4159815703ae46843aa832b0d5a1a4c09181690bea001c10d869318a601c45f0400791922b542d2929f0c9e001c460856682d316c4014860300521ab42d881d7224e13c40b4862f00520a320b4c69322ae063c1bd81eb0c5a07040b48b1b008a2cd20b4c64702d1070658380451605063e5878b13162a01cc3238b0102d34efc0e08226824703442d88121224e0c8c27882b302ae075c8d0875506560b1c35680290d2607946e8818f023a09b409f82f9220e048c2fa9455044a17742f1829d119208749df8c190ed2087c21087a50e622baa091c6ad05f2441c89384f10b62075c0148603077e008c130862f121e272c53541218eaa1ab401486bd09e20482068c0290d5a09143aa81690bea468409180d084c32b7c573804515c1048e2d881d70d7a13c413c862f051903460688ae30c5e0a1a068c26101a218bc56f8ae715da048c57040d1851e0dec4e88b4901a23172147cc550a6a313a090ca670c360482146ca6b13a229b20b4c0290d5a05a435e42879866312c4e88c5882d313c40b4869314d607ac140ca6b06f6299a13cca21144e011450f426185f62b745ef8c3684ab502438e92ca849b1afc1a9412194f6048453542458052183a10dc37b03d5085654c8ab3154a054c54141698c4e18bc514410d8d5a0434179415b8a6e2ab2035c02924a900e60ad803900d5056e0b480399b6a056c01c40f983d203e20ffc13506f60462098c6a1026107f635f813482470dec11140178d26005a022c37b008901ce1bc84290df100b6362813480534fec8d08601005a17e4062808d011616c40148e1f251a1d5474d861904c20a041564029805a02ec062860108f617e404680870052006400185b103fa1d541cc841703fe01cc4a989350f9a25a2039c8f500e60dec09141ff92b225fc1be812283fb1a4c4548985131e25c44a088e50b2e1b1415484eb12f247a44b0837b03f900b69fd802c83fb13d40b54153890213d44d641358c4e272a07dc62708ba15ec41f866480e31b1421040518d7e4f7a016c601005901161d286a1117a45443ed8531103e0ea436f403b81f616ca016d1a10bf201c401687550006014409a862700760dec17d8073198232b45ae84810d420112039cc3703fa30ba01dcc4b06de0ffc627807305f632744978b59125600ea039c6930d5a189c627845d00e6033c686912709e210843628325181101ce22e86930d5a189c62783a509ee011c039828d18aa278419684210d8a36bc0a983251815054e3cc8325181e49e41f7809b2246054a09ac071026a1d54629414da4f20fbc8a5809b04fe1e640ff40518eaa01c42fc814d0c4e1ab400185b100a20dec0eb82fb042a33046568b5d15ea331c24086a103d20d8c1528630842b) (ReplayFast.packedGroup 6 0x21c2014c69300510866288856483ff14cc32c4121987607fc5a28697000e0bec5d18a670bfe17e461a8121186e189c42582178c721a7c881881926620b8c1ab4205835e0f7a095c12b26f507fe0018a6683fb1aa430141fba8ae504418241f9830e0cba0f9c0ed1dfd07be161832083cb086439041cf9c9613246f241358b9210c48da406b864607042fa85f30656449c16d868f0d1a0ae49fb806b22b64da49df87ab0886514426e885a80d7449c27881d70d4e193c487941d0a0e29cc09a806b153d07061458598826b1a4c3138421026a312a0c9c32704bd063e2fd832b0c02082a0bdc1d30422000c97740d388de034c3394171817e0d1a0aec0d52929055e3b28f67098e3d8a0a6c1a703524c8a063c717018d04c66838a7a82170a0453941038d261a5454d40fd817e0d1c94b40e18f321da411b40d19f1a40e436f40cf8876196a01ac6110cb900463498644800f004444085ff0022001c4864011a342033c2f98011065600d2027d43d077a40e416a40358022033c19482b300061ab42fd875501a2449c27880e102224fec14b803505f20c1c8c0822908fe1e840278395037207f444d83e518a230b46278c471896011c62940e180061ab415982db03f608a417c40d1819e00440688755024e04742d082d900061ab415985fb27f604742e08395075a057407040d18d5a004415982db00060342070ca6714f229d45388a6d008e29da067c011000e000c53940358d0a0efa008d3fb019e0cb407085fb234203842f986ad0d7a033c07080fd0216168c008818f1785004606780e101fa004427886ad005e042c1b782bd03f2168c015801d04ca001c16e9465025e040c19281570d220eb40b1847f231601b40e0814d0a62147c0b8841922fa449438f8289230200d44d48131134905c604d80cc826305c417d813082e311742bd88030fae12ac62883d90c3e10820a6c657277d040e356832505f20bdc8c0938905d6050a07ec0e10be64684067801101c21d54356810308ea05ec192912713c213c41148345057e058c0ff814d2102050409f83bf05f2170415281e5032630cc6168c2f187603f41688b8f02e1064e07e81738a0a24c41e081718f5209147d4414d819e00440708755020605ec0ff86ad04520afc192834502c6449c27889e105ba089c97f814d03ca11d40f7817114ae2a0453f8495146105c60b88a3304fa1d640f9414d81c216f406782050d5a0afc1a28163224e13c400882dd10b2224417c835b054a4bfc0f2847503de085c49e81930fde28cc0b9814d039e098c71292ab048d0536895814d04f60684712927f255637ea0b9cf311dc605cc7e74247939e37ea113c0cf002203843aa810302f607fc35683bf0b8107fe3568229057e0c941a28163224e0dbc32185bf044e4204026814105d60be423182f30d02091c15283310a5a07fa10ac45d1f2907fe89384f108ea1ab40f781ff042a0914125ca3314cd09163d48e911e15089e321836f0d5a0afc192834502c6449c27882f908c60bcc0a182a5066206c442c84e30512091c0ff82150a5214c45338a330afe312c558824b154908565338a330b02312c5588aaf154a0e948af41ff900620143c787b906160dca0baca7514d6092c53640358b8a00d40ba41ef8bc226644ce899f135226943628629084105ee067832500221ab410a81ef019e03843aa83bf0b8208140bd8677028607fc8e6421794d62a041688a30842b0854114941483df033c19280110eaa040c3218215028613a477f4175923205d40e481ef0ea246a410b421584521ae2081c6ad019e00440708755042a45ac08183bf064a4ccc2e0817b0cee15a4113860d0285089e3568891225608a49df82f9044e195a098cc39185a30dc6178b450c3e166c0984103802203843568215019e1d541df93330b8205ec33b8103028607447b282f905e60aec9d8422793be0fb43f8414d829a1dfa081c891210e08a432d82f905e60aec0814215870e0e3c0bd41ff83a24ec417941f39c4a46243f7417b806208a415f414d91c20f241e790ca8217168c0fc85c081c3001c5398011a3420042057c1f305110046300801080db167c999810a802317fc9fd800718fa1d5403684750d5a001c008896518fe449c27885f913c2316c05780e11aaa3454169824a81c300a463c83a51b5e02f42104011800e0b742fc81ff197e35540bd801080db4fec067832d000e1d542fc8c7d000e033c16e806d12ca31fc62d912709e2001c067814d1716281468a8d55022a120435083a5095a1f6c3ea881f0f1a1f8445c84d70a620c949df9323183a18cc198825501c1053622e8c79008e31ec19283a5042a05341b787111899085610a8f950a66319210ac9f9181a1efc688406d80da08540ffc1ff18b5085665f8d551aae4c7c008406d98b61b2c0ff8b8b197e281468a8d55022a13d42408639074a12b43ed87d5103e0a0c4c5872f0b2a01b20ffcc350d9607fc10a40cfa7f6033a110d3ff287a08820aec59f02b908962cf892884434d7c20a421d88d610620fbc3bd21c904260c886f303ee512a067c0cf0212299a0f3c26b20e104260678109000e29cc2fd8a788213033c084941d234229c42f081e70be6449c27886ad08ba29ac50c8a7514da18ac7ca84210a621b149ce8a5483cf001c5394109819e299c00381e7021231bc2fd8c748213)))) (q (q (q (ReplayFast.packedGroup 6 0x449c53385070be60af4095817508ba29c2061c4750f32448c07581950ace0e741034033a24e07ec0eb82ad00060af427886a70256040c1508a770d8210845384031864605cc08e8127224e141c9df80332646070419582bd09e21a9c09582ad000608dc0b880c30f3206ac0e6832905b2299c045836104da0d6401885f30e2a1bac59741cd80061a3c15b8a6714821b24340852f14e2117453688af0fea29ba0b9cfc501c30cac1568121057a449c28384f10d4e0ab4001800703820a2c0b981ed06460b0c093813d023a0afc29882b30c6600cc22381cd08f611d491380e104120ca42b4825f059200c433f8b2e8567001c191859883db0b6489385070d4e0acc2f980d102e60a2c00381c1055a000c0f68142856705cc14582d905650b2653980fb14e10afe8938507055a1a9c9df823700661e640e642b3855a000c30183230286001c0e082ad00060afc0f6c401011505ce1459127000e0af4283812b055a000c0a0813f06460b0c8e69289009602ec05f80c10b320acc01981e5065242040d98163096a05cc29c82531ffd079689385070b3200cc15686a70be616f40f281ed09510b0e156800305b601ac34685c10c050a2e1b79127057a141c278812b00060a2c22e8c4b06462f9c55282c30d8a12043158efc8587000c1948a228517000c09591270a0e0af41b784f106520a2c50f8a23144216048b19148851718ac5388a6b0b020a2c40142bf8bb6166215ec2ad000629e20fdc2ad0006449c30185070c9e07ea15dca4506f6292a0e0c00306460702159c6a70f590ab6893850d05590ac63368598855b000c2fa85fb224e13c4353850727ee0116536804514e1022e04587ee83fb07f4880402580560094442927281f318bc07c42ab97120fda14cd0d9099e3e2a111c227266101165338a6b021629cc53a8045044629ea146c2510c0509f6349827c829f053c44a400b81d6002a084c38b02110a2e34a82d683db00bc0f6427d8c4226e2132c61f0679016602c8a1a84bb143c444859284ab17ec09042518c9e0c4c2cc42278b2e189c31c886710d221ac407881d0dfa25ac4c583c10cc908268a580eb24f107bea368354837325ac4078837101a440c313863926620cec9aa892d0ccd04ae286812a82c318dc122414f8046053a0afc0d909723b848bc40e988ae103493786f88147028c215843321b9028e86d842d21d1025e285858c811724f400391a28047008c19283230c0217ec10540238bf60c8c04581b90c02057c1f5820908ca51f4011809705760aac17885790561025e104947d051617d44454057945a285c0f48a4a80470c9430080230646264a011c007004609f4235808b0372057c191820907ba180402b924f0c661cac527839b1495015e04b841d011606e40af832304120fac232802307ce09f4339823d00ae033407980a3051a0ce40a140a398be0c8202bc6730c020c9402b93750535015e04b841d0ce608f4011808b0372057c191820907d61194193827d064207bc02b80a301e6050a051c689083a19cc11e86bd028616140e2409782c2057c208808b03720c8c10483eb08ca0f9c13e82bb05560d0419f80a3012e03a41d986b70ebe174c3394161864a022c0dc832723f6057c01183230412058407489bb028647ec0e285850291058604581b902be1044011832304120fac23283e704fa19cc92781ef012e0332011c08b037218040af832304120fac23281af055651f4190868925ae0c942ae84fd14f617d44c98a190e56242453a80231486293c5238a4b055a28b20afc08b04fa0584128847302be0974113852a84a311ac0b0c325011606e4193832308321c5407481610ce6192c4628633082a0dbc300825114e628bc1b48a1914da1a8407c81d684a32afc5138a3b15721b04426416188320c9404581b9064e1c54074867304a217740b0852725ca13ba0b0c419082a014c045832503720c9c38a80e90ce609442ee826502c217641748317093506e61f788d1053206e430c825502be1924235860a84fb00648f483e284bb057c9e3891c84a3106438a80a381d24e8a045c601062a09441f782b328fa0c941f3808b014609f412e867108ce488486786a70d5615ac2b6427d87de0f9ca3e827d0ce6103c9be427d8f4e479434886a70cb9028e193825107de0acca3e832507d60af405f85550aba097400e90cf014600741cc841d0d7609f215ec25107de0acca3e832507d60f9c045825d003a433c15e86d726810af6066846b0ce603a499642b386460822128c3190a5a124c24f82510832106c159839884a30c94193831904a2028c38a82b3803a19ac296868b11824b8a128c3190a5a124c343831504a10ac61789076855f167c347868905722fca156c63d01f10aa6528800316810a5e0038bb48527156c991428f851e0a1c4ee8a4085070a0c560428fa24e4dd4146828f00f601240a3428fa24e069e0d3834c851b449c1a681a702950a2e354822c850f447c11642838c7218dc55f40dfa5e2037c3ba42818c22097a13ed1270872448c0de8601111106d63a781b480db1a4c313884a8087010c1d3838700da0cba13cc61f0ead09ae27a88b884cb14b4130d2e50e59095e12b822484ab058414941fb8d4e07ec30142478c3e4dfa08bc40f2222045c23a92870726508495f8eca818f031c3e342458a7624dc2b942278872) (ReplayFast.packedGroup 6 0x2372007c00f064a233a007c00f0002020403f8873123e00c445187370f2a1d043b38177141223ca007c00f06520c948d08001010201fc43988a3119e23ec39b87950f2e1d0443787670baa23cc3aa88b0801f0004040807f10e624141928329119e228c39b87950e821d9c00788f2807304440bb400f82ee04447654009800221ca002c8cf0e6e0ca4451400181920c9c00380010012020404288cf123e2414458833510661e543cb87f910de146441885d511fa14c41d588fa8003020400085310072001c46788b11066485c2e840018106003c002800100fe060c763400f920a0024002800f122201f4000807f0106001c2fa83491d7a05f47278fed0aee41e203ec07d0071003e8d0800e80fb01f400388b080fb0cd446740398012247a007c5c3000a000400493ff120a02cc4b981830e360e944a24005865a064c0008183065a00241408005001e01f4482800100fe3be4779891b08ba116c3308ecf04b60a745c9801d0bf214949bb8039124d01f6883807f0bea02b4488825b030a00bc199400f800a184c1968281220e000403f8099001e17d44888ea70309003e19680b8800b0cb4000800900fa02d400780050f32149407586a9285d03ae292861326f20a0423a88c11bde1a44355819527fe0702002c4350c2600249bc832d0502441c03f818f0bf617d44888213000a1494075847724120c7c07886bb03020512075c601065a17d448885fb001201fc460832b1bde03ac34885c90d56065476940058c02063c883816d034a096c195801d0302445400280eb0b923b4c75281f11b9d03ae4c98eac801f00041968281001e19cc12d86012442454c2928181219e1aec0a3400f816a01f4309832d000200240408083120a03ac12d829d1726077c00185250d221aac354800f122218e444f88e7024e22aa075c009120a4de403f80eb0aee246c330817f1d3d03ae03f81cd1dad02d60c1800080fb00040c18001016a01fc1968905050201f4140807f0aea141c77b40b988ea1e644609376816b0024482891f016714ec47d407d82fe3aaa007c9910a7625ba000c32d001e0a04196800f03260cb4040807f00023a547f280991fc202b41d78fbf0cc2246a000c00f065a441c03e816d010201fc05a80991d0206340008e930aea2412000c0010166020403f813f2446370a04cc435013102d6040807f0b5217d40c489111d4e3a1474b85c91d1901f6004807d0102001c1a488b1119e247c19a8fc6815b19cc300922480fb003c309832d00122414040807f0aee01f448d86730c0248948a98e8080fb116c48f88ed0a6e230447e400f8102020c2ab8fb7015a003c05a8fb500fa241205ac411086a214424b407d8aae0204041807c801f020c0408fb90012003c4c389810c6e18f4a4d8982801f02040418557065a003c03e8fb4815b02040418fb70882155c040808303123e7c48285771f6a026620880eb08ed01f62bb81891f3d0026196816d015a02d4059807d0102020c36580310d4e074c5c4800901324c8c9df82810aae3edc0038171080a1bbc7cf80b9001e0ff47da85110aee152c3ff81b48173155c04080830c8e393c7da85771209026600481d3065a1a9c05c810f22b6046c09c8007013104e604180810062065c44c891b119e228c093c62b0e71026601884050c6602040418d870aae01f409385611aa20264329864d027224449ff8fad1f62171c48d82791225046e087915b00120cb40e980b90aae2e24353803100fa0a4c2b180070236049e8b8946d2265046e0fa812701320fd2087c0070e4902e65c486a7010201fc883825f0c2618448ad81af285e0f7c3c5851f0132159c7428e9709c24e3c8718e8c8013074c353832d0012097c30893bf22b606dca17400983a6060c5c48031065a05b4004807f01060774291811b035a14840878def0b6a13049ca8e790056006c082859f042200140bf8eaf1d3a4f2c39487230171077699181ab000e0d1a0e9c32d00620204042808303ba3ecc12d81d31f562264451887f03d207962ff890a83bb0cb40c186a7010a01fc0418ec30f3a097c0ee932322b614843d387b483bb01fc04280831d861e740038f7e839b1b3448f41c180fe3b6c7698e7b099e259c4b9853712c5065636688fb130e14cc4bd40c9865a03220c2cebb1df2172477740c98656228c287807f01060c9c06485031132065446c88d511b613d40c285f311be0dec13a41959e1214c403f80830e6e1e443c987e50ee2145447d890b11d623cc13585f31221061619388d511b6020403f891103ba0e9477681831fa905d61cf87c482e72d2c0188ab6824f00c40f7411d8696282c1e78876809b12fc02687a281c31a843528a4c81a34394a1e90ec804b0094a1040c385ce08bc82d40bb8d7e085c03640519b720142035cb3f022a270a02ccdeb1cb2133c725404b8d2607aa019c1c308e215aa018d3f706521a9c8938031027e00cc19182ad0006012c03582db0586180c15b8eff009a02fc15784a88097449c00186a7006204fc0198323057a141c278812b239a012c02c80bb017e03042cc82370ace18cc29881e50592075a019c3f303a23742018c00701c206c4018811d028500c601880cb099a471a018d1270a0e1a9c01985f301a200c40e082ad0006299c520812701860c8c0c2808b0f3212a2061c0c30d91049e019836f0006)) (q (ReplayFast.packedGroup 6 0x4684037804d00e501d60908bbf0462248c6ec84de80e700140038349210204848be85fb089629ec098805708de0974129818d0b0e22848579013207e42a476880d503360724074405780ae29c2037c1210896143c53d8a710262015e0398044800b001c002832700ad001603f800700ae01d4011806f27ee17ec3008a731432266c538800514d101fe2fa860114e901d62fa860114ea17ec03a8647006218cc090806f0c0246841b4899300fa072c5394075800e1a9c02b81d306864fdc36f8075018a467c2b340758d4e1b7c0378601000e015c0e9834327ee468410f829b0d5d01be003832500af1a9c8d093f700ae166401885f50bf6507403a80b901f203f4300812113c201ec335808b006201ba03ac6a7015101bea0f839880af1a9c35e805722b651bc03f86a704de065a02bc50d00de17ec01885f50d4e0654043809f118a1804105822d00fe09bc04d80cd0726278409081370cd601d408e86c900ad01d6116807504c20274293407f832a021c04f807f0ac214aa04fc6a700621014155409ba8de074a043c0870135027636e800e813701bc2fd80310c02082c2fa822d238604dc197809b029a01fc0ac826127de027420e409b8c020d1c007406f80de00c43538137032a09bc2fd85f5010e470c3008599045a19b404f80cd046e026c10e8893051251f498881d50de9027e19680bf029a1ff403f8561020214a404f8f650149027e144809f04c1029601892ff0285021e335859880df17ec2cc8601032a00c4043820f26220aac037807f065a058a037d0ff0c024fdc007806f0a55021e30081370d4e09bc0eb80872102003c0b880cd029a050c19680a483af0ac41444137826e074e300800e826f065435381370926097c131801d093e17ec2cc81d304fe0e64335841c83a70654353813709324fdc2cc806f1efe127c155852a832f05c406641958d4e1ba42b08347032d04e68048eb104d2403a047c19521310016047812106f2001209ac1350271073624980428383149c02141b9a5da010a0bac4890bae45bc0ba8a06836f0ddc09041b589ea04820d6c457024106ae87a812082bf04849fb850f0f0215ac3a684a302bd065680f82711dbd064e6fa85131c79036606c81208173007400d801f03260b146ff407d91ee001c5d38a6d00062d240ca8c61008a4fdc2ff8c63024217e462d8c5d0c4e085c79d8639044601f441a81e9066e199405c8666808b31640228c5b0bfe29b2022c19518c229b40038ba7008a011ca0e81aa808b06546308a6d000e2e9c02281ab98c602ec2fc8c5c833f272c0904045832a31840228120832b18045364193803a007c2d7407d844e4d52036c4590241010e021860114dd010e53780430bfe319403e8c6b0d7e01b42fc821718cd010e02185ff18c9063e2d6802b003a1d242c4832e831b0e4c129908c83130f340904185879604820c1c3d1024106061e9812082ff0f24090417d835e0d320bbc37b024105be17290f882db19dc44e415381e607120a2cbd90c722f5a09ac1350c7a18d46b841399ace24846b4413582a635b2093c6950a6e049a090c3b10241049e241882e816b02d45a5411b9382045459e403b86f613e401d802c821f197c29982150241004e361853300261f4c0b78fe680cf019c45e40fb9036173a07cc295045d037e464882a810322cc456407389ee108a01ad33f0069011e0038a6b185a011c2ff8c4c808f29ac02385f9189d011e9e08c53008e31545358003168e2e9479d822303d2248c1928ade808f4f0462993f7224e1a9c6258031168e17942788007174a29ac2fc82a70bfe46846278c2d189a311c03980470b2e189c61f8c5109d6108462486c517c20c9456f80810c66209c8ad40018002037a075c0011f3503a60008134819300044ad40b98002240a037c4470dba01ba05ac121171e0c3a059c76f191502b69c3806e813300c446640918d261a545e240858ce20a72041d033059e3ce2040c6a101f101fe0d581ad264500ee1bd86790d8e00ea022c37b0c4e1a4c35384f902321082021cc6b008a29bc0218c4918da449c2fc8c670f9a141c62b407d800e2ea2022d41d18d9010e636825503ad01061348271201100e632a865b04ae47b2007c00f22ea17ec89384f10d4e4fdca0e85070089003e8ad8633264614c489384f1000e4fdc538812114f211742bd88070dfa199400782a1051a0242007d12709e24c8c298915b0c66507428393f714e2048453c845d0af6201c37e87af10061f5c00791c7043e44ac35385f30dc2141c2788a6b008212ac256836f022229a4a308e02801f0c44a0e91270d4e0a4c991915b09e214c4319800f0bf645d4022400f824200c489384f10d4e0c445388a7908ba03ec2bd88070dfa067c332862b0c3e223c5398a69143229dc1968042801300040dc40058c5a03a2000c00f000a000443f8009283a247a004c00f000a0004004808100fe18042fc891b122218e401c88fd200e05dc28088fa8073003c00280010a1a0024040807f0072383a002c00f1146001444c807f01061cfc3b8851503ca21fa007c00310fd0016002941d0102021404c873d22aa1e3400787350a3612248d08950801f0014018800f114a1cdc03e4099800a00c4000c001010201fc43988a30ece23ca002c91f001e23f40408085064a468400288fb0f2a1fe428e407d864a) (ReplayFast.packedGroup 6 0x20ac192835e80a317e42f985f5093a1aa427f850d22022d2c23a80b5146a0314028409982ee019a03fc7e1220614ec0b740738a76076a01bc07f006d019635186350b360354389405d8d361a7462e40579c9a391c2898df68093008c101403d8046086a01dc719011d00de5908474806337941728e2e8027001c8d080990006004c02680f9027a45fc01b401381fe01240098f45000604ac02b803106560c8c194889122a606f47b08f7100e600f477d803b154a2adc62589a50a8e151408980c9001a378201ec13d02aa1af434380428077003402480131df63d14001832922a63d841918d851e9e00c416381491bc213c48f580a5006e1bfc8a291b723f23d7473d8fdd007a062c134803b0c460bd2024c0570006004c018805d01fe0cac05b8323065204e405289dd05ce300c0a0813d1122454c70a80b1006e421c0329145236e3a1c06d913d206e3ad40d087070e0609a43bd815d0092040414841398006015c53840ff836203e602b80030256004c0068143022229c407c80471e2e01f207cc031000629ea05bc32b000604ac0098057016e300c0018057025602dc0188891037a3a1c2648a9701722a9205bca47149213cc52240b183e23c8a052ca471e52294a04ec09d014a38bc0c190b2814b03a407c8e34813b42b471681852151026e0e78de51c320b9c5234057800e140c095850f00ae000c03e81b514d502465df8923046206d48a840738062000c039815b154901ce00182c70a6614fc0b94037865604ac0068323000e00c400182db06521a3c34482b923424404048809b00e604c401b4073a442054c0a140378652000c50c803104320b6c34486bd09e21a34152868f0652003400383230692000c163824d00e600dc55089ab14a62ab40ff8a64806f14dc7e58f2b1c6e406c84a803704e603fc6d38fe681370274021843f037a050a048c8a1028501ce0188003064609341638c4b17ce269455281730d2a1e0c7888ab302721ed454883dd036e02da024c03100062884515842314450036001800d002e03c47b2807b00920b6c34491010da10036195812b00064204003803106460d240068f6500f63bfc00e804906520b6c346841d0b82096c098825318022862006d1a101da00c4001800d04ba13b2006c00d01da04ac00180070b2201cc6258057036a2a92039c00700620c8c1a4800303d9018e0638aa4801b03b400180bf02560c8c01886bb027e143c276800d01220b6c19481d100c602940b18073259a06ca031c0310a1e13b409f8007000603b4095908106460d2403140918a1e04fc003800302564204018832306921a3c12792d700c7004c74480911d0e018c4d189a1134a26ac26783828123001c001899680270c8c0038031000604c2006c03109da001c00186bb09e203b484080c1017e0c8c1a48309226a02c41de8e530d1e093c2f985f5082e026c100809103f6092449184df177e190400680128403105c003803106460d240018e87091e144c09882531f8107ee74489c083e30b9c0f841f58bea388c1de41f1800e000c520419b8692066a0f7d12703db04c45b1408da1c243b40c28e56811302240464133a3ea0a1409941eb8126023a0f3c2e11b3905be0b786d283cb22f4a0d81aa83bf024c1a741dd8d42197c3658639069e0f740498a110a7e4dc20edc0d509a5075e23f81c083ab02e47d241d389fe011a0e5c093082906960d28164833704c40cd41c98392373c0c08eea839303f40c28dd2832f065c7e981811bed065e07e81968023004436d86bf1911066e5b18a70832f06146fd41278d36165c093419594f614dc538408d811a02720c6c18d0b19022e045858a831b0fe40544105820a059200fc715003e0d7456c417580be07020b3c0c5048905669ba938708f505360e684ba8273024c9d5809d038200ac907408f839a070203fc651011e01fc0ed412187aa048209bc3db024104761d0812082070f04090410188a6048207ec3c7024103e61e2812081d30f0c09040d5874a0482062c4f7024102e627c8120815314442b740a58a22059a021c5290085027e2958042813b14b4021409b8a5e010a04ac3e70085024e1f78042811f0fc4021408b8aa2010a043c555008501fe2af804280e71284021405f8932010a02bc003051d01360038286808b1b2c14140419c26080201dc6c5080d008e22e8120803704e400d8ec104ce3b2200dc04103cd005e225917d000e00642fa805f0cd6445400e8049003612fc225917d000e00642fa805f0cd619c49449115003a012400d90810bf6005c090865f00460e9401d84f709ea287c625846f04a6023a01dd0272192428477682770129008e55c8a27153a0dec27a8ee4802f112c8be8007003217d402f866b222a0074024801b0bf6008c23780172342317200bc5fb0076005c8d08aa6802f00147118aad151e1afc00b403ba3422a5a011c1212342288454b8aa7154a18bc01d401ba10213c40a0850d0a0e143c2fd822b02420014011804d00360e94022401b8242417c8668f8704ee0b9c00d4023824217ec08180050cbe29ec53886bf00ae1b340988045246e15ec15a8369100620141ff80230c0a1fcc3f28175008501be4ab84cf098e3d5a026cc5d15860914558401b85763ff479780931dbd006600380050bea19ac33891152512017c00e8019003601241148325065a))) (q (q (ReplayFast.packedGroup 6 0x19cc01a81e304160c940cd402b8022018c2fa80c101e2000c8b58e23028e00149ba802f077217ec2f6802b01fd018e003800300c6039c0a3802b8056004400e800d0b1d018e89380bf068e039c00880f1018200bc03185ff0bf217b471183b901ff01d4079c0f3216642f408190ac81e703cc85880e9215503ce0c480fd2151018e008801d01ce03c40068003018202fc017802b23421af41db86a9028e04bc1b5856d00c5039e00880e501e2039c9ed80030b2601e4125802c80c7449c9d8810d03de018a073c01100f24482008c14b000700bc06080031c460eda001c1c301ea03b406c801111fe17ec00180f5015f00b4013ca79004629c2008c01101ea03b406c80270b7e1bcc0e185fb09fe03d407680d9224e000c06081bd011a06540a681b9011e055457f82590449023604680af1c9a03f472c40af830205fc8724027802203d407680d9224e000c07380f3018200bc015801d0c060e5c5ca86730cba1844049802726f5015629985a6804f02fc06084ff0152061c35e81650d121ab41a68321026203fa008c0f501da036407380f3005e00ac013801d0d5217cc47f82ed002612ec2fb805503f1000e084941d01ea03b401780c1021213fc1db80d9003a17e42ff839701e6039c015802722d6042c05781c3000603b407a85ff0c022c1406c836f01ce1af401686850c2e2b4c20c83dd0256008c0088c7c82572d2c63b86970d7e31c44258823276e31ca085c5f901da03cc87d85e6821303d407680c1005e17fc47f80d90bf20ee207fc0c700f9018e1a4824900c501c6491817709bd012e0238177036e310201ec1770c4e01c2016c10909e21434283850f008e01f4016803d01fe29c463885ff03ca05dc637403d8212141c016803d13c21434023807d090213c40258007002629e45a98bb3190617fc15386a501aa31f46d7859702ee153a07fc03d0212141c01689e10a1a011c03e80130bca13c400380ff0232079408581771759046663c817702d1042e24080d503ca043c6d7836f02ee06dc5a68c41054e01940e58c7a81ff00f40848507005a2784286804700fa120400985e509e2001c2ff8a75145e290406a81e5021e0a9c6d7836f036e019453481cb14ed00f601681090a1a011c283807d090213c402580ff021604ac08c803c8257001c5d9807f19150466003807f04062eba085c02d0212141c03e80ff0a1e04ca016c1090a1a011c283807d0902143c278802d021604642fc8a708217011c00385f30bf2042c53994110a86515453b411980fa001c08c848100fe17e453d402d800e00b408cc5f9148100b62f981191b2e04242f9850d008e13c402585f914f2042c0168a7282330424283807d0d4a143402384810a1e012c003801305c60b9c16f812b0bf228bc53c8a71021629cc08c884d04fa28641288a7682570424283807d0a1e143402385f914f60e0c5384109a23e0424003813909fe014403e90df01aa2ebc095813520d104e60238e23027104d609a8109000e43ec11d82350472422c72a9031129e429209cc1390212449c025800700fa04f486f80d5175e050409f865b21dd04fe0038baf190601f42408637190204fc0a9906905ce0e0c26a938118e1054e87d822f0b5a24a20a0c007270e42f409fc2e51f2104f681c8f8d077a43bc8769387046504e609a81091b76449c0258c85191617fc63f813900fa035486f935f00a243440bb8046827313fc0238177005b189c01641358212001c520804d20d204ae1738f908213042435485f9220229c406280b903a601f2084d1270096001c08484ff0a06011c05c8c7714e231d45d58c710bfe044e05d8c6e821301f406281b5008e01440958113021204ce2ff8a708213449c00385ff0f0229040848f80825701f40da8047018a061406a84cb18e244042b58687097604ec6f4411380fa06d40238051224e012c00380131b5a36bc08087810a623e040848bb3175e2ed42ac8bac8213001c172817d216104060628b4b18ea31bc63b8bab18e20d4434f8639054e165c261871281f707f4538404b800e004c00285fb0bea468403e80ff0c0229d45178a73148229ec02580e10b2e035415386bf020206d402380511f021314173884301f5040603e8a7501aa437c9af80510216434207fc00709e214342878047090203fc5d68c7f18de01fe03f853b0e1d03fe2408177117a1f6c3ea87bb035603e60038c8518e201fc5d740ab81561072069c13502ee2ef201dc0cb018210e401d40b78b3e17cc2fd8d79061a033c2c5405189fe4d7c1b2403d8bfe29ea019c051007a02dc27f850908de1d349e485310c0236740c885f500ba47d42fd8033110a03e4339863303ce1b3c5a8886701a628e207cc46f23ea19b4099818f0e2a053c19740b7816e28ba064c5090a6214fc2c5808f03d64e5a05bc4ff00fa13fc01e85f900ba0144284810916a62d3c5a6863901aa189c2cb85cb06a22074298883926dd02d6284858b022e023a01ec051169628bc05b8601018a14ec5a98023007a059c2bd8161169e18cc4018b510b3a1fcc05a40b789fe01f205ac3dd140e024a052c4a304b9014651780a50a1218042ff91010d0e12e41b7805081632db40368b9a80a301445a7849d169a1afc0ec40a580a213fc2868601000e02d423a86cb16961afc03e853b018a108c2bd90ed1b72200c7c690df0462) (ReplayFast.packedGroup 6 0x760048015234201f2006c6bd0d321a24281912700064e1c00485ff0bf201f40238015003a06fc015802506de23fc1c98149045e11a403b85ed13ba162c00686810a62111c4ca92e312ee454404880d50c0e2f6a015c1bf224e17fc004850300fa00540238003270e00bc0bb81b7005608ec4ee8bac8057000c00485ff0bf200ac06c8469188100be0df801d224e0024281807d002a011c0019387215a3ccc0098f7b05ca046a00ec0130bfe002400e850302761af43448687224e000c9c380cb0bf218040df802b01b20274892843500ea0704082802e803b49cc0df8f0c8013000c2fc8601224e13fc0288009000e4e1c00e93130d0e12ec25c813b008601f41188035224a031a00ec007224e000c9c3801d001213fc022814d0292086411d807d13ba131c7434045824a2242021c0030292032c2ff93130d120094092802f001a059401d402fa24e000c9c385ff0bf21804190832521f600bc07b401d800e00242fc84ff017e2eba004c5f900a213fc001841f018217fc30091270012007422581810086001c03e807b262606fc34384bb097221ec012813b001a37940cb819901ae038c0e483711c51010e004801d030217e40288003224e0b749c380318f9e08ec018401d801217e402884ff000617fc3009127005a449400e82dd270e1f3c11d822f0062060c03e80c700f60b9423492871ee9007600386011766001c001802d007610ec30091250bf2014427f85ff224e0a5c00e8bcb18f214fc0a290e8803b001c001802d007613fc2fc8baf00fa14fc2ac40098bf2014400180cb0c02449c0039387216601ac004802d224a10ec87290e70d9a2ed2004d1270bf201440038003270e42cc27f841f001206fc0928149029a090c11d821900c500262259127000e032c0358f83083e2244880868727e604ec08f8e4b001a03740cc8fd4800717fc2fc8601224e004c0038009003a000c0df81bb22022c9434386890d0a4fcc25c811f010213fc03e813b00a202a40b287810746112c08b8413069e0114030804300de015444b8f9680ab133c2898f40808703442898fd4800717e400e805109fe0024300912700264d8c0de802d00864394001805500f9000e0e681b9011e458409680032641010e02884ff02fe02fc03e808b00b204ec120814d00aa020a00ed1a10012001c2ff85f90c02449c1de8043003a112c9b19125250606ec88086870d0a01f402380d500d602240bb90c90242045c3db8f99038102260a28bd717b2439c0ee865480d73e0c172834d2165007602191270bf2001c00483bd003a02fc7c180c30026449c30085f90bfe001c021802d017e00241de80a3037e0224023813b048601ac05a40bf81aa01f2035cf351b6242840358663033d02d65e682a9138a035408a8f34814706f40518bcd17ba2f44058c0d50a764392051c02318962f2404c8bce808700242ff85f9224e317463c804702ee120402188bd01f21f52045cb4b00462e6a021c5f918ba004c30085ff008e31e40bb8009077a06fc0dd8b25008600b4044813b0482022c8e180cc81170e4c0588f33059e408a044c013029205b406c4043837e004c30085f90bfe011c2408c7902ee002422591251c021edc09b8069029219dc44e8f7b21aa133c0904009800e17fc2fc8601224e002402184c1036a011c03d81bb22022c943c086870152020604480cc80f7031402b8c76808701f427f85030086015c05c804680af31d45d5811318e1010e63b80b918a9002630093630a0601f4004860126c6440434286890d0e17e428183bd037606fc07a9283224a001c2ff9127002606d402393f3023e12e41c2887b016a04ec08b841302ca033c051834f00ae018402181a7047e0f7c19080c70f9e078c040812880c308d487d8239069a0a2426d81f88087055c06d80430a82132402d8e7c80873f5c7c2927d20b90026300936322021a1c281800902764fcc03e8015836a011a004c18501d218049b191010d0e06ec07a912500121d8472180430e32064a004c149030a18049b1928307fe06ec0df85030ae2449407a80070bfe17e48938013004a045c2098f0d019e023c2528165001237f46f684cb096e054427d4009830a03a403085ff0bf21804263842f033a317427d811d0fda1fac3e087270ff6153400483df002900be13d807a802b00544f48de705ce4802004cc5d046a43ec11c8dc705122c640048b1c803b00bc1dc801c80f705e40bd406393ba43947c190a11e6a068c07180ea808b0a64875403f81da1af42ff81f3239a1daa015ce2300260eec33b8148803b00ac47f85bf003a00ac47f8bc300c6000c19292d50bfe17ec14e808b07fe16c41168003003a01ec0e382c10caa29ec0228403214e00fc81a408b808e06d4711807c80c7018c0154035811600d40c080fd1c5d018e47f8003003a17fc03d8062811738cc85881852179018e1a4802d00c6060407e81311c5d018e1a48131006b38d40bf90b28057000c00e80d900f647342ff823b00560b041a480f31c4601d2015c0d9005a08ec30082430caa0044015888721ae432482985c9190500ae32a80fd213243343308bbd036a02e43a2850300f9004632a81030312034c873400d834a022a001c0630bea030400880ef01e218048b5822d000a17ec072800d000602fc71186bd0d0e1a24342802b0ad612e42b69287172a)) (q (ReplayFast.packedGroup 6 0xe28780018022447c711943d000e00240018001224e004c03e8a7501aa00548808687003202147848a1900fa002c0da8047097612e404b8fa323fe055c00d8eef04e24a64814401b8a7e03240e0803b08f217ec4d9400b809a428487285450a7e151c0e0800b1dda016c138809b2512409a00cc0110002161c12e401580fa29d406a943d14e2031429d804d003a42cc82d82e31481004688f802d0012388c000801300fa286453a80d50022009c53885fb018a082c539804f204e07a451740118026388c000807d14ea03540048a1900060174016910106d61a1c3428011030206d4023805102be15ac01981f3002a17eca258a7900da29a200ac20b14e607a47064011a7020dac53a80d514320044301820b14e6165c00a8a690816011c028803303d2409a00ac36b1b3a4f240d481c3065e010438a801f029d004606a85fb14f201b49aa8a6910d2512c3f29405008d00260038e230002449c88f807d001229d400881f501aa005402381b50031005600886bd224e00040018e23223e00240fa8015065a1a1c03e84b9064a09740f983490262031c1ba803480330c941a481312165005653a807d01aa29c4062853b003a0052008c001223e29d40048e2300fa000c8938a79002218e41de80d521ce180c01c8015a1660c9409840118012388c000807d223e449c192834902620ef406281b514e203ec023838d014a0974941803480130c9489393870182388c000807d223e04c400492510bf629cc338801100a24d7c02381b502ee42b2008c0351dfe03ca004d127000204c49c38e2300fa00242228447018d002689380010262000c711911f00ba0044339801908da00240a54011a24e000409893870182000c711911f00ba29e400881fd002a00b40368a691c46164c110803f0069005606580c108961c6413280b714ed0046711800100fa000c5388027018a14ec0169123218500260018e23000201f4538853b019603040d881c523a2011c2798f26800700048938a7a8003001c7118001005a000c2fc8601224e01f400a81590f324f5c0048c71190a2ebc062853b21860b8c837823b02950026000802d0c02005403e85f9287a00442ff91270026035401086bf0c72006c078847b0876439c6d980088043449c00a8001005a18043cc807d0bf250f463b8bb5018a01aa00ac07d0022000401680030bfe17e489380130d7a1a1c3428699004a16340d780870d86122400a802118fe2ed45aa86270b2e0a9c28b836f02ee12e402340158a620044000802d0bfe17e43009127190a2ebc1238c8112520c3487d811713ba12e400a402580fa00ac06a80248057006c11d8001005a03c435e86990d0a004400185f90c02449c6428baf27c6091c640802b270e10e47434025803608ec000802d01e21af434c868500fa17e4a1e8011000617fc30091270026008463f8bb516aa1a4c153802500564e1c3e7402b88f206340ef40258caa3224360863500ca439c2628f8680434f8c2ac847d048e02f463d846903b9006e001814a8023449c3008c8b17661a7c0098b53054e17fc63e85f91906000401680110036056463a802109fe1aac02380b902ee049c49d90ad00be14c488b84e4804331d43cc81591916320ca1e807d27ae035429d90b4803718042fc8bb3190600040168003224e140ca1e807d01aa16340a5801b00d20d24018401b8bf2180464180130a0601f406a8001005a50f40088b530bfe31f40018439029601e403b928904860c94193802115d6006c0f48205202900460098601224e322c35f85f9190617fc63e85970d262ecc34f8b53054e02cc17180110a06440403e868701aa173c40d88430902011c14f832515d500463009127191617e46418001005a1e6463a8e23287a01f49eb80c50161000671180070896000c2ff85f90c02449c0008593005600340088c7518de02ec5d54011801a00ac02e844b004601f406a80c50a7600740088bb318fa0b8c17285970b9e1f9c26c401da70e02b40fb401181e63e345b140018896000c2fc86010b26000405f800d9906008c6384001a24e18042fc85ff000e0dbc22580030b264d7c015800d2006000411e814a800300048738eb721ca15dc6388c6f18ea2eac4b5821710190006850844b084e1df463a89170aee000487280ad2165003603d807c8013040403e4003800e000c2fc8601224e00741b780090caa17340124009803a0dbc001800d1122449c9c380090bfe17e43008011086e010c0698327005e01c407490b6808711d421a80a1064e177a017c0d3064e01c48624011803a000c89380090bfe17e4300802d004a1d7475383e900210096004801d0bfe012a00ec003001a22440048601224e4e1c2ff85f900260074012844b0056015c0d68023188600bc21e844508864ad49ea911911fe479c949822f180900be001800d1122004c30080250bf217fc00491270056015c0d680231886112c00e9387036200bc319865508823adc2e692b50832014c963809f09ce0174106402f8d7e00a40178531087e15f440192b501be0c9c0f0402f88924f541c9835d0bda025429b808c805731dc0118c8a804b0074001800d0012180489381b10bfe17e40169125087610d421b802518aa31dc2c088030fae3e940eb84aa804b015c2c088030fae009403e88bd008d00960ba93650a6e075430a8bbd21e5) (q (ReplayFast.packedGroup 4 0x4e29d804901aa004c63e401598e231bc00a8baa802f1804004401382ee4542008c0470a1a0002002c001000a141c03e4005801e00042788013002200146428b5518fe0a9c2cb850d008e12040bb84ab02d61f6c3ec86c7024500160078003000213c4002801718e2320c2868119008d005e00180010a1a001400084f1002600a40238481002a31bc63e8b4d021e008c153802d03ca0dbc00b8c7b0d82019200bc00508ea024c01b40158902000427880130b2e05dc03388bd16a61f6c3ea88130dee1b1c4a1401189e22ebc5da8bad0a1a001402380991765003e2fc80088017218445e4009800629c4000850d0a0e002c2fa8a7909e217cc03e8a730012011a005c0110016000c00084f114e229d4283807d002a009c53c802d00921e6453d86a7001e0c9c11b817122450056000850700fa14340238a71000a29ec19381310545004600180010a1a420400885fb002e02ac0168a71035a29a2008c01101e202ba008ceff210212d423a80ae80170004286800b0bf629e40018047000213c40098a71004e141c016807d080212040088a7b0d4e17cc53a86d1028604440838f4d0b3e1f6c37e80a714ed004603f8a408017000c00084f114e2011c539850702ee01f445e84810faa1f8401e8a79000a17d453d8a7501c201ca004c4810079) (ReplayFast.packedGroup 1 0x7001217fc000850700fa000c00280170022003c000850700ba000427880150026003463c81770015)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31332 : (runProg 6 (evenMask 217) (s31332,get4 s31332 0) p31332).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 33] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6569 := (m.poolC false [30, 33] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h20 h23 h28 h32 h46 h64 h75 h76 h87 h94 h96 h100 h116 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s31332 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3758,Z7469,(R u1 Z4 1)⟩,⟨Z905,Z5032,Z905,Z905⟩,⟨Z1925,Z5532,Z1925,Z1925⟩,⟨(R u124 (R u116 Z2710 116) 124),Z6786,(R u124 (R u116 Z2710 116) 124),(R u124 (R u116 Z2710 116) 124)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4140 u20 20) u32 32) u96 96),Z7662,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u94 Z1113 94),(R (R Z5129 u20 20) u100 100),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u57 Z2086 57),(R (R Z5643 u32 32) u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2947 57),Z6917,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4441 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u28 (R (R Z1418 u12 12) u20 20) 28) u60 60),Z5258,(R (R u28 (R (R Z1418 u12 12) u20 20) 28) u60 60),(R (R u28 (R (R Z1418 u12 12) u20 20) 28) u60 60)⟩,⟨(R u76 Z2272 76),Z5747,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3352,Z7055,Z3352,Z3352⟩⟩,⟨⟨(R u94 Z684 94),Z4659,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1734,Z5384,Z1734,Z1734⟩,⟨(R (R Z2480 u46 46) u64 64),Z6071,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3569,(R Z7273 u75 75),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3791,Z7541,(R u65 Z25 65)⟩,⟨Z947,(R Z5064 u20 20),Z947,Z947⟩,⟨(R u7 Z1981 7),Z5572,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2777 62),Z6818,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z293,(R (R Z4262 u32 32) u96 96),Z7714,Z293⟩,⟨(R (R Z1232 u87 87) u96 96),(R Z5156 u20 20),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨(R u121 Z2128 121),(R Z5665 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3032 57),Z6937,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z476,(R (R Z4468 u32 32) u96 96),Z476,Z476⟩,⟨(R Z1499 u125 125),Z5287,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2334,Z5779,Z2334,Z2334⟩,⟨Z3412,Z7092,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z723 7),(R Z4911 u20 20),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1768,Z5416,Z1768,Z1768⟩,⟨(R u121 Z2541 121),Z6569,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3613,Z7298,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3833,Z7598,(R u1 Z42 1)⟩,⟨(R u116 Z1012 116),(R (R (R Z5089 u20 20) u32 32) u96 96),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨(R u71 Z2019 71),(R (R Z5602 u32 32) u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2849 u23 23),Z6859,(R Z2849 u23 23),(R Z2849 u23 23)⟩⟩,⟨⟨(R u71 Z322 71),Z4342,Z7790,(R u71 Z322 71)⟩,⟨(R u121 Z1279 121),(R Z5184 u20 20),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2189,(R Z5688 u100 100),Z2189,Z2189⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6975,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4504 u100 100),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1592,Z5324,Z1592,Z1592⟩,⟨Z2414,Z5804,Z2414,Z2414⟩,⟨Z3456,(R Z7184 u75 75),Z3456,Z3456⟩⟩,⟨⟨Z799,(R (R Z4953 u32 32) u96 96),Z799,Z799⟩,⟨Z1819,Z5461,Z1819,Z1819⟩,⟨(R (R Z2611 u118 118) u122 122),Z6713,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3663,Z7362,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3879,Z7618,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1074,(R Z5111 u20 20),Z1074,Z1074⟩,⟨Z2049,(R (R Z5622 u32 32) u96 96),Z2049,Z2049⟩,⟨Z2888,Z6887,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z343 7),Z4408,Z7824,(R u7 Z343 7)⟩,⟨(R u28 Z1344 28),(R (R Z5238 u32 32) u96 96),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2226,Z5712,Z2226,Z2226⟩,⟨(R (R Z3259 u125 125) u128 128),Z7010,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z644,Z4580,Z644,Z644⟩,⟨(R u65 Z1695 65),(R Z5358 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2443,Z5846,Z2443,Z2443⟩,⟨Z3505,(R Z7239 u75 75),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4988 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1893,(R (R Z5511 u32 32) u96 96),Z1893,Z1893⟩,⟨(R u116 Z2648 116),(R Z6755 u75 75),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3716,Z7389,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3762,Z7505,(R u1 Z12 1)⟩,⟨Z911,Z5038,Z911,Z911⟩,⟨(R Z1945 u46 46),Z5542,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2740,Z6795,Z2740,Z2740⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4154 u20 20),Z7675,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1125 u118 118),(R (R Z5134 u20 20) u100 100),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u57 Z2095 57),(R (R Z5649 u32 32) u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2957 121),Z6923,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4446 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1461,Z5264,Z1461,Z1461⟩,⟨(R u124 Z2280 124),Z5755,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3359,Z7062,Z3359,Z3359⟩⟩,⟨⟨(R u94 Z692 94),Z4674,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1746,Z5393,Z1746,Z1746⟩,⟨Z2498,Z6269,Z2498,Z2498⟩,⟨Z3585,(R Z7278 u75 75),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3806,Z7549,(R u65 Z30 65)⟩,⟨(R Z966 u87 87),(R Z5070 u20 20),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u7 Z1990 7),Z5585,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2786 62),Z6832,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z297,Z4304,Z7769,Z297⟩,⟨(R u57 Z1242 57),(R Z5160 u20 20),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2151,(R Z5669 u100 100),Z2151,Z2151⟩,⟨(R u124 (R u121 Z3046 121) 124),Z6941,(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4472 u100 100),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5294,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5785,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3424,Z7139,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z740 71),(R Z4918 u20 20),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1777,(R (R Z5435 u32 32) u96 96),Z1777,Z1777⟩,⟨(R u121 Z2548 121),Z6603,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3635,Z7302,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3840,Z7602,(R u65 Z63 65)⟩,⟨Z1032,(R Z5095 u20 20),Z1032,Z1032⟩,⟨Z2024,(R (R Z5609 u32 32) u96 96),Z2024,Z2024⟩,⟨Z2854,Z6864,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z329 71),Z4350,Z7799,(R u71 Z329 71)⟩,⟨(R u28 Z1290 28),Z5197,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2196,(R Z5693 u100 100),Z2196,Z2196⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6985,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R (R u76 (R Z596 u75 75) 76) u92 92),Z4530,(R (R u76 (R Z596 u75 75) 76) u92 92),(R (R u76 (R Z596 u75 75) 76) u92 92)⟩,⟨(R (R Z1601 u87 87) u96 96),(R (R Z5343 u32 32) u96 96),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2423,Z5815,Z2423,Z2423⟩,⟨Z3471,(R Z7202 u75 75),Z3471,Z3471⟩⟩,⟨⟨(R u1 Z814 1),(R Z4967 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1825,Z5474,Z1825,Z1825⟩,⟨Z2632,Z6719,Z2632,Z2632⟩,⟨Z3675,Z7366,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z141,Z3883,Z7623,Z141⟩,⟨Z1079,(R (R (R Z5116 u20 20) u32 32) u96 96),Z1079,Z1079⟩,⟨Z2058,(R (R Z5628 u32 32) u96 96),Z2058,Z2058⟩,⟨(R (R Z2904 u52 52) u64 64),Z6892,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4422 u32 32) u96 96) u100 100),Z7831,(R u71 Z363 71)⟩,⟨(R u28 Z1350 28),(R (R Z5243 u32 32) u96 96),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R Z2238 u75 75),Z5722,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3317,Z7016,Z3317,Z3317⟩⟩,⟨⟨Z650,Z4596,Z650,Z650⟩,⟨(R u65 Z1703 65),Z5363,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2450,Z5854,Z2450,Z2450⟩,⟨Z3521,(R Z7258 u75 75),Z3521,Z3521⟩⟩,⟨⟨Z882,(R Z4993 u100 100),Z882,Z882⟩,⟨Z1900,(R (R Z5515 u32 32) u96 96),Z1900,Z1900⟩,⟨Z2655,(R Z6759 u75 75),Z2655,Z2655⟩,⟨Z3722,Z7414,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3778,Z7517,(R u1 Z16 1)⟩,⟨Z915,Z5046,Z915,Z915⟩,⟨Z1954,Z5552,Z1954,Z1954⟩,⟨Z2761,Z6801,Z2761,Z2761⟩⟩,⟨⟨Z268,(R Z4170 u20 20),Z7699,Z268⟩,⟨(R (R Z1205 u20 20) u23 23),(R Z5141 u20 20),(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨(R u121 Z2112 121),(R Z5655 u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6927,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z440,(R (R Z4451 u32 32) u96 96),Z440,Z440⟩,⟨(R u94 Z1475 94),Z5271,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2295,Z5762,Z2295,Z2295⟩,⟨Z3376,Z7073,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z707 7),Z4727,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1758,Z5400,Z1758,Z1758⟩,⟨(R Z2505 u128 128),Z6375,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3593,(R Z7283 u75 75),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3824,Z7557,(R u65 Z34 65)⟩,⟨Z997,(R (R Z5076 u20 20) u100 100),Z997,Z997⟩,⟨(R u7 Z1996 7),(R (R (R Z5590 u32 32) u96 96) u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2792 62),Z6850,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4319 u32 32) u96 96),Z7777,(R u7 Z306 7)⟩,⟨(R u57 Z1254 57),(R Z5173 u20 20),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2162 u46 46),(R Z5675 u100 100),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z3056 121),Z6952,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4478 u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1553,Z5300,Z1553,Z1553⟩,⟨Z2401,Z5793,Z2401,Z2401⟩,⟨Z3430,Z7147,Z3430,Z3430⟩⟩,⟨⟨Z758,Z4932,Z758,Z758⟩,⟨Z1790,(R (R Z5439 u32 32) u96 96),Z1790,Z1790⟩,⟨Z2560,Z6639,Z2560,Z2560⟩,⟨Z3647,Z7336,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,Z7607,(R u65 Z67 65)⟩,⟨Z1048,(R Z5099 u20 20),Z1048,Z1048⟩,⟨Z2035,(R (R Z5613 u32 32) u96 96),Z2035,Z2035⟩,⟨Z2865,Z6871,Z2865,Z2865⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4372 u32 32) u96 96),Z7808,(R u7 Z335 7)⟩,⟨(R Z1313 u30 30),(R (R Z5209 u32 32) u96 96),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2209,(R Z5698 u100 100),Z2209,Z2209⟩,⟨(R Z3233 u64 64),Z7001,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z620,Z4555,Z620,Z620⟩,⟨Z1659,(R (R Z5348 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2429,Z5827,Z2429,Z2429⟩,⟨Z3488,(R Z7220 u75 75),Z3488,Z3488⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4980 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1833,Z5491,Z1833,Z1833⟩,⟨(R Z2638 u52 52),Z6725,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3691,Z7377,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z3927 u100 100),Z7636,(R (R Z165 u12 12) u20 20)⟩,⟨Z1088,(R (R (R Z5120 u20 20) u32 32) u96 96),Z1088,Z1088⟩,⟨Z2071,(R (R Z5633 u32 32) u96 96),Z2071,Z2071⟩,⟨(R u116 Z2923 116),Z6896,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4430 u32 32) u96 96),Z7847,(R u71 Z367 71)⟩,⟨Z1385,(R Z5248 u100 100),Z1385,Z1385⟩,⟨Z2242,Z5735,Z2242,Z2242⟩,⟨Z3321,Z7027,Z3321,Z3321⟩⟩,⟨⟨Z654,Z4612,Z654,Z654⟩,⟨Z1715,Z5370,Z1715,Z1715⟩,⟨Z2454,Z5861,Z2454,Z2454⟩,⟨Z3531,(R Z7262 u75 75),Z3531,Z3531⟩⟩,⟨⟨(R Z888 u20 20),(R Z4999 u100 100),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1911,(R Z5521 u100 100),Z1911,Z1911⟩,⟨Z2665,Z6764,Z2665,Z2665⟩,⟨Z3733,Z7453,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3784,Z7535,(R u65 Z20 65)⟩,⟨(R (R Z940 u20 20) u23 23),(R (R (R Z5060 u20 20) u32 32) u96 96),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5562,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6811,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z288,(R (R Z4203 u32 32) u96 96),Z7705,Z288⟩,⟨Z1227,(R Z5150 u20 20),Z1227,Z1227⟩,⟨(R u121 Z2121 121),(R Z5659 u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3018,Z6932,Z3018,Z3018⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4458 u32 32) u96 96),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u94 Z1481 94),Z5279,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R Z2319 u46 46),Z5770,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3385,Z7077,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z716 7),(R Z4907 u20 20),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1762 u100 100),Z5407,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z2512 57),Z6457,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3606,(R Z7291 u75 75),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3828,Z7572,(R u1 Z38 1)⟩,⟨(R u116 Z1003 116),(R Z5082 u20 20),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨(R u71 Z2012 71),(R (R (R Z5594 u32 32) u96 96) u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2830,Z6855,Z2830,Z2830⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z4330,Z7782,(R (R u7 Z317 7) u23 23)⟩,⟨(R u121 Z1271 121),(R Z5178 u20 20),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z5682 u100 100),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u121 Z3060 121),Z6967,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z519,(R Z4494 u100 100),Z519,Z519⟩,⟨(R (R Z1574 u23 23) u32 32),Z5307,(R (R Z1574 u23 23) u32 32),(R (R Z1574 u23 23) u32 32)⟩,⟨Z2406,Z5798,Z2406,Z2406⟩,⟨Z3446,Z7167,Z3446,Z3446⟩⟩,⟨⟨(R u76 Z785 76),Z4944,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1814 u100 100),(R Z5449 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2585,Z6673,Z2585,Z2585⟩,⟨Z3654,Z7342,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,Z7613,(R u65 Z71 65)⟩,⟨Z1067,(R Z5104 u20 20),Z1067,Z1067⟩,⟨Z2042,(R (R Z5618 u32 32) u96 96),Z2042,Z2042⟩,⟨(R Z2875 u87 87),Z6878,(R Z2875 u87 87),(R Z2875 u87 87)⟩⟩,⟨⟨(R u7 Z339 7),Z4383,Z7819,(R u7 Z339 7)⟩,⟨(R u94 Z1331 94),(R (R Z5222 u32 32) u96 96),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2214,(R Z5704 u100 100),Z2214,Z2214⟩,⟨Z3255,Z7005,Z3255,Z3255⟩⟩,⟨⟨Z629,Z4572,Z629,Z629⟩,⟨Z1680,(R Z5353 u100 100),Z1680,Z1680⟩,⟨Z2438,Z5840,Z2438,Z2438⟩,⟨Z3498,(R Z7224 u75 75),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4984 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1843 u52 52),Z5498,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 Z2644 116),Z6733,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3710,Z7383,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4107,Z7655,(R u76 Z184 76)⟩,⟨(R u94 Z1104 94),(R (R (R Z5124 u20 20) u32 32) u96 96),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R Z2079 u100 100),(R (R Z5638 u32 32) u96 96),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 Z2942 57),(R Z6905 u75 75),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z386,(R (R Z4434 u32 32) u96 96),Z386,Z386⟩,⟨(R (R Z1391 u75 75) u92 92),(R Z5253 u100 100),(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,⟨Z2253,Z5740,Z2253,Z2253⟩,⟨Z3326,Z7035,Z3326,Z3326⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4640,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1724,Z5376,Z1724,Z1724⟩,⟨Z2472,Z6007,Z2472,Z2472⟩,⟨Z3547,(R Z7267 u75 75),Z3547,Z3547⟩⟩,⟨⟨Z897,Z5015,Z897,Z897⟩,⟨Z1921,(R Z5527 u100 100),Z1921,Z1921⟩,⟨(R u124 (R u116 Z2701 116) 124),Z6773,(R u124 (R u116 Z2701 116) 124),(R u124 (R u116 Z2701 116) 124)⟩,⟨Z3739,Z7457,Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3759,Z7470,(R u1 Z5 1)⟩,⟨Z906,Z5033,Z906,Z906⟩,⟨Z1928,Z5536,Z1928,Z1928⟩,⟨(R u116 (R Z2715 u100 100) 116),Z6787,(R u116 (R Z2715 u100 100) 116),(R u116 (R Z2715 u100 100) 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4142 u20 20) u100 100),Z7667,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,(R (R Z5131 u20 20) u100 100),Z1114,Z1114⟩,⟨(R u57 Z2089 57),(R (R Z5644 u32 32) u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2948 57),Z6918,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4442 u32 32) u96 96),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R u28 (R (R Z1419 u12 12) u20 20) 28) u32 32) u60 60),Z5259,(R (R (R u28 (R (R Z1419 u12 12) u20 20) 28) u32 32) u60 60),(R (R (R u28 (R (R Z1419 u12 12) u20 20) 28) u32 32) u60 60)⟩,⟨(R u124 Z2274 124),Z5751,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3353,Z7059,Z3353,Z3353⟩⟩,⟨⟨(R u94 Z686 94),Z4663,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1735,Z5386,Z1735,Z1735⟩,⟨Z2485,Z6139,Z2485,Z2485⟩,⟨Z3570,(R Z7274 u75 75),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3801,Z7542,(R u65 Z27 65)⟩,⟨Z952,(R Z5066 u20 20),Z952,Z952⟩,⟨(R u7 Z1984 7),Z5573,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2780 62),Z6823,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z294,(R (R Z4263 u32 32) u96 96),Z7715,Z294⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z5157 u20 20),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2131,(R Z5666 u100 100),Z2131,Z2131⟩,⟨(R u57 Z3033 57),Z6938,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4469 u100 100),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5288,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2336,Z5780,Z2336,Z2336⟩,⟨Z3413,Z7098,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z725 7),(R Z4912 u20 20),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1771,(R (R (R Z5431 u32 32) u96 96) u100 100),Z1771,Z1771⟩,⟨(R u121 Z2542 121),Z6581,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3620,Z7299,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3835,Z7599,(R u1 Z43 1)⟩,⟨(R u116 Z1015 116),(R (R Z5090 u20 20) u100 100),(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨(R u71 Z2021 71),(R (R Z5605 u32 32) u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2850 u23 23),Z6860,(R Z2850 u23 23),(R Z2850 u23 23)⟩⟩,⟨⟨(R u71 Z324 71),Z4344,Z7791,(R u71 Z324 71)⟩,⟨(R u121 Z1280 121),(R Z5186 u20 20),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2190,(R Z5689 u100 100),Z2190,Z2190⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6976,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R u76 (R Z593 u75 75) 76) u92 92),(R Z4510 u100 100),(R (R u76 (R Z593 u75 75) 76) u92 92),(R (R u76 (R Z593 u75 75) 76) u92 92)⟩,⟨Z1595,Z5337,Z1595,Z1595⟩,⟨Z2417,Z5806,Z2417,Z2417⟩,⟨Z3458,(R Z7185 u75 75),Z3458,Z3458⟩⟩,⟨⟨(R u76 Z802 76),Z4960,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1820,Z5464,Z1820,Z1820⟩,⟨Z2613,Z6715,Z2613,Z2613⟩,⟨Z3665,Z7363,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3880,Z7619,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1075 u87 87),(R Z5112 u20 20),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2052,(R (R Z5624 u32 32) u96 96),Z2052,Z2052⟩,⟨Z2894,Z6888,Z2894,Z2894⟩⟩,⟨⟨(R u7 Z344 7),Z4410,Z7826,(R u7 Z344 7)⟩,⟨(R u28 Z1346 28),(R (R Z5240 u32 32) u96 96),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2232,Z5713,Z2232,Z2232⟩,⟨(R (R Z3260 u125 125) u128 128),Z7011,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z646,Z4591,Z646,Z646⟩,⟨(R u65 Z1698 65),(R Z5359 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2446,Z5847,Z2446,Z2446⟩,⟨Z3506,(R Z7241 u75 75),Z3506,Z3506⟩⟩,⟨⟨Z859,(R (R Z4990 u32 32) u96 96),Z859,Z859⟩,⟨Z1894,(R (R Z5512 u32 32) u96 96),Z1894,Z1894⟩,⟨(R u116 Z2649 116),(R Z6756 u75 75),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3718,Z7392,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3763,Z7506,(R u1 Z13 1)⟩,⟨Z912,Z5042,Z912,Z912⟩,⟨(R Z1949 u46 46),Z5543,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2741,Z6798,Z2741,Z2741⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4162 u20 20),Z7678,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1182,(R (R Z5137 u20 20) u100 100),Z1182,Z1182⟩,⟨(R u57 Z2097 57),(R (R Z5651 u32 32) u96 96),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2961 121),Z6924,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4447 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1469 u30 30),Z5265,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u76 Z2281 76),Z5757,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3372,Z7063,Z3372,Z3372⟩⟩,⟨⟨(R u94 Z695 94),Z4682,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1755,Z5397,Z1755,Z1755⟩,⟨(R (R Z2501 u110 110) u128 128),Z6271,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3586,(R Z7279 u75 75),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3818,Z7552,(R u65 Z31 65)⟩,⟨Z967,(R Z5072 u20 20),Z967,Z967⟩,⟨(R u7 Z1992 7),(R (R (R Z5587 u32 32) u96 96) u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2787 62),Z6834,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z298,Z4311,Z7771,Z298⟩,⟨(R u57 Z1244 57),(R Z5162 u20 20),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2157 u46 46),(R Z5671 u100 100),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 (R u121 Z3047 121) 124),Z6945,(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩⟩,⟨⟨(R u76 Z482 76),(R Z4473 u100 100),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5295,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5787,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3425,Z7142,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z745 71),(R Z4920 u20 20),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1782,(R (R Z5436 u32 32) u96 96),Z1782,Z1782⟩,⟨(R u121 Z2550 121),Z6611,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3642,Z7314,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3841,Z7604,(R u65 Z64 65)⟩,⟨(R Z1044 u23 23),(R Z5096 u20 20),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2030,(R (R Z5610 u32 32) u96 96),Z2030,Z2030⟩,⟨Z2856,Z6865,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z331 71),Z4352,Z7800,(R u71 Z331 71)⟩,⟨(R u28 Z1291 28),Z5202,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2198,(R Z5694 u100 100),Z2198,Z2198⟩,⟨Z3211,Z6987,Z3211,Z3211⟩⟩,⟨⟨(R (R u76 (R Z597 u75 75) 76) u92 92),Z4541,(R (R u76 (R Z597 u75 75) 76) u92 92),(R (R u76 (R Z597 u75 75) 76) u92 92)⟩,⟨(R (R Z1603 u87 87) u96 96),(R (R Z5345 u32 32) u96 96),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2425,Z5817,Z2425,Z2425⟩,⟨Z3472,(R Z7206 u75 75),Z3472,Z3472⟩⟩,⟨⟨(R u1 Z817 1),Z4976,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1827,Z5475,Z1827,Z1827⟩,⟨(R Z2634 u52 52),Z6720,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3677,Z7367,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3884,Z7624,(R (R Z162 u12 12) u20 20)⟩,⟨Z1082,(R (R (R Z5117 u20 20) u32 32) u96 96),Z1082,Z1082⟩,⟨Z2059,(R (R Z5629 u32 32) u96 96),Z2059,Z2059⟩,⟨(R u116 Z2910 116),Z6893,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4423 u32 32) u96 96) u100 100),Z7837,(R u71 Z364 71)⟩,⟨(R u28 Z1351 28),(R (R Z5244 u32 32) u96 96),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R Z2239 u75 75),Z5724,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3318,Z7017,Z3318,Z3318⟩⟩,⟨⟨Z651,Z4598,Z651,Z651⟩,⟨(R u65 Z1704 65),Z5367,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2451,Z5856,Z2451,Z2451⟩,⟨Z3522,(R Z7259 u75 75),Z3522,Z3522⟩⟩,⟨⟨Z884,(R Z4996 u100 100),Z884,Z884⟩,⟨Z1902,(R (R Z5516 u32 32) u96 96),Z1902,Z1902⟩,⟨Z2657,(R Z6760 u75 75),Z2657,Z2657⟩,⟨Z3725,Z7417,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3780,Z7531,(R u1 Z17 1)⟩,⟨Z916,Z5047,Z916,Z916⟩,⟨Z1963,Z5553,Z1963,Z1963⟩,⟨Z2764,Z6806,Z2764,Z2764⟩⟩,⟨⟨Z269,(R Z4172 u20 20),Z7701,Z269⟩,⟨(R (R (R Z1207 u20 20) u23 23) u32 32),(R Z5142 u20 20),(R (R (R Z1207 u20 20) u23 23) u32 32),(R (R (R Z1207 u20 20) u23 23) u32 32)⟩,⟨(R u121 Z2115 121),(R Z5656 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6928,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z458,(R (R Z4455 u32 32) u96 96),Z458,Z458⟩,⟨(R u94 Z1476 94),Z5272,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2310,Z5767,Z2310,Z2310⟩,⟨Z3378,Z7074,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z710 7),(R Z4904 u20 20),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1759 u100 100),Z5403,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6425,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3594,(R Z7284 u75 75),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z35,Z3825,Z7561,Z35⟩,⟨Z999,(R Z5078 u20 20),Z999,Z999⟩,⟨(R u7 Z1997 7),(R (R (R Z5591 u32 32) u96 96) u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2825,Z6851,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4320 u32 32) u96 96),Z7778,(R u7 Z308 7)⟩,⟨(R u121 Z1265 121),(R Z5174 u20 20),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2164,(R Z5676 u100 100),Z2164,Z2164⟩,⟨(R u121 Z3057 121),Z6954,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4484 u100 100),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1565,Z5302,Z1565,Z1565⟩,⟨Z2402,Z5795,Z2402,Z2402⟩,⟨Z3441,Z7148,Z3441,Z3441⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z4933,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1791,(R (R Z5440 u32 32) u96 96),Z1791,Z1791⟩,⟨(R Z2581 u52 52),Z6649,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3649,Z7337,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,Z7608,(R u65 Z68 65)⟩,⟨(R Z1049 u23 23),(R Z5101 u20 20),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2036,(R (R Z5614 u32 32) u96 96),Z2036,Z2036⟩,⟨Z2868,Z6873,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z336 7),(R Z4374 u100 100),Z7809,(R u7 Z336 7)⟩,⟨(R u94 Z1319 94),Z5212,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2210,(R Z5699 u100 100),Z2210,Z2210⟩,⟨(R Z3234 u64 64),Z7002,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z621,Z4564,Z621,Z621⟩,⟨(R u1 Z1663 1),(R (R Z5349 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2430,Z5834,Z2430,Z2430⟩,⟨Z3489,(R Z7221 u75 75),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4981 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1836,Z5494,Z1836,Z1836⟩,⟨(R u116 Z2640 116),Z6726,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3696,Z7378,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z4071 u32 32) u96 96),Z7637,(R (R Z166 u12 12) u20 20)⟩,⟨Z1089,(R (R (R Z5121 u20 20) u32 32) u96 96),Z1089,Z1089⟩,⟨Z2072,(R (R Z5634 u32 32) u96 96),Z2072,Z2072⟩,⟨(R (R Z2928 u118 118) u128 128),Z6897,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4431 u32 32) u96 96),Z7850,(R u71 Z368 71)⟩,⟨(R (R Z1388 u75 75) u92 92),(R Z5249 u100 100),(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨Z2243,Z5737,Z2243,Z2243⟩,⟨Z3322,Z7028,Z3322,Z3322⟩⟩,⟨⟨Z657,Z4619,Z657,Z657⟩,⟨Z1717,Z5372,Z1717,Z1717⟩,⟨Z2459,Z5993,Z2459,Z2459⟩,⟨Z3534,(R Z7264 u75 75),Z3534,Z3534⟩⟩,⟨⟨Z891,Z5005,Z891,Z891⟩,⟨Z1914,(R Z5522 u100 100),Z1914,Z1914⟩,⟨(R u124 (R u116 Z2694 116) 124),Z6767,(R u124 (R u116 Z2694 116) 124),(R u124 (R u116 Z2694 116) 124)⟩,⟨Z3735,Z7454,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3786,Z7536,(R u65 Z21 65)⟩,⟨(R (R Z942 u20 20) u23 23),(R (R Z5061 u20 20) u100 100),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5565,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6812,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z289,(R (R Z4204 u32 32) u96 96),Z7707,Z289⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z5151 u20 20),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R u121 Z2123 121),(R Z5660 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3029 57),Z6933,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4459 u32 32) u96 96),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1485,Z5281,Z1485,Z1485⟩,⟨(R Z2320 u46 46),Z5775,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3386,Z7087,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4908 u20 20) u32 32) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1764 u100 100),Z5409,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u57 Z2518 57),Z6463,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3608,Z7293,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3829,Z7579,(R u1 Z39 1)⟩,⟨(R u116 Z1006 116),(R Z5083 u20 20),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R u71 Z2013 71),(R (R (R Z5595 u32 32) u96 96) u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2831,Z6856,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z318 71),Z4332,Z7783,(R u71 Z318 71)⟩,⟨(R u121 Z1274 121),(R Z5179 u20 20),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5683 u100 100),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u124 (R u116 Z3105 116) 124),Z6968,(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4498 u100 100),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1576 u32 32),Z5309,(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨Z2407,Z5799,Z2407,Z2407⟩,⟨Z3447,(R Z7177 u75 75),Z3447,Z3447⟩⟩,⟨⟨(R u76 Z791 76),Z4945,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1815 u100 100),(R Z5451 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2586 u52 52),Z6675,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3656,Z7346,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3876,Z7614,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1070 u87 87),(R Z5106 u20 20),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2044,(R (R Z5619 u32 32) u96 96),Z2044,Z2044⟩,⟨(R Z2876 u87 87),(R Z6884 u75 75),(R Z2876 u87 87),(R Z2876 u87 87)⟩⟩,⟨⟨(R u7 Z340 7),Z4387,Z7820,(R u7 Z340 7)⟩,⟨(R (R Z1338 u92 92) u122 122),Z5234,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2217,(R Z5706 u100 100),Z2217,Z2217⟩,⟨Z3256,Z7006,Z3256,Z3256⟩⟩,⟨⟨Z632,Z4574,Z632,Z632⟩,⟨(R u65 Z1689 65),(R Z5354 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2439,Z5842,Z2439,Z2439⟩,⟨Z3500,(R Z7226 u75 75),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4985 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1844 u52 52),Z5499,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 Z2645 116),Z6742,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3712,Z7384,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4130 u20 20),Z7656,(R Z190 u100 100)⟩,⟨(R u94 Z1107 94),(R (R (R Z5126 u20 20) u32 32) u96 96),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R Z2081 u100 100),(R (R Z5639 u32 32) u96 96),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z2943 57),(R Z6908 u75 75),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z387,(R (R Z4435 u32 32) u96 96),Z387,Z387⟩,⟨(R (R Z1392 u75 75) u92 92),(R Z5254 u100 100),(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨(R (R Z2265 u12 12) u60 60),Z5742,(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨Z3328,(R Z7044 u75 75),Z3328,Z3328⟩⟩,⟨⟨Z679,Z4647,Z679,Z679⟩,⟨Z1726,Z5377,Z1726,Z1726⟩,⟨(R (R Z2475 u46 46) u64 64),Z6029,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3550,(R Z7268 u75 75),Z3550,Z3550⟩⟩,⟨⟨Z899,Z5018,Z899,Z899⟩,⟨Z1922,(R Z5528 u100 100),Z1922,Z1922⟩,⟨(R u124 (R u116 Z2703 116) 124),Z6774,(R u124 (R u116 Z2703 116) 124),(R u124 (R u116 Z2703 116) 124)⟩,⟨Z3750,Z7458,Z3750,Z3750⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3760,Z7492,(R u1 Z6 1)⟩,⟨Z909,Z5036,Z909,Z909⟩,⟨Z1931,Z5539,Z1931,Z1931⟩,⟨Z2719,Z6788,Z2719,Z2719⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4144 u20 20) u100 100),Z7668,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u94 Z1116 94),(R (R Z5132 u20 20) u100 100),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u57 Z2091 57),(R (R Z5646 u32 32) u96 96),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2955 121),Z6919,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4443 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R u28 (R (R Z1420 u12 12) u20 20) 28) u32 32) u60 60),Z5262,(R (R (R u28 (R (R Z1420 u12 12) u20 20) 28) u32 32) u60 60),(R (R (R u28 (R (R Z1420 u12 12) u20 20) 28) u32 32) u60 60)⟩,⟨(R u76 Z2275 76),Z5753,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3355,Z7060,Z3355,Z3355⟩⟩,⟨⟨Z689,Z4664,Z689,Z689⟩,⟨Z1743,Z5387,Z1743,Z1743⟩,⟨Z2487,(R Z6197 u75 75),Z2487,Z2487⟩,⟨Z3581,(R Z7275 u75 75),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3803,Z7547,(R u65 Z28 65)⟩,⟨Z958,(R Z5067 u20 20),Z958,Z958⟩,⟨(R u7 Z1986 7),Z5574,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2781 62),Z6824,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z295,Z4283,Z7723,Z295⟩,⟨Z1235,(R Z5158 u20 20),Z1235,Z1235⟩,⟨Z2136,(R Z5667 u100 100),Z2136,Z2136⟩,⟨(R u57 Z3034 57),Z6939,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4470 u100 100),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5292,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2339,Z5782,Z2339,Z2339⟩,⟨Z3415,Z7101,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z733 71),(R Z4914 u20 20),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1773,(R (R Z5433 u32 32) u96 96),Z1773,Z1773⟩,⟨(R u121 Z2544 121),Z6585,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3627,Z7300,Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3837,Z7600,(R u1 Z45 1)⟩,⟨(R Z1017 u92 92),(R Z5092 u20 20),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u71 Z2022 71),(R (R Z5607 u32 32) u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2852,Z6862,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z326 71),Z4346,Z7793,(R u71 Z326 71)⟩,⟨Z1282,(R Z5187 u20 20),Z1282,Z1282⟩,⟨Z2193,(R Z5690 u100 100),Z2193,Z2193⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6977,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u76 (R Z594 u75 75) 76),(R Z4511 u100 100),(R u76 (R Z594 u75 75) 76),(R u76 (R Z594 u75 75) 76)⟩,⟨Z1598,(R (R (R Z5340 u32 32) u96 96) u100 100),Z1598,Z1598⟩,⟨Z2418,Z5807,Z2418,Z2418⟩,⟨Z3469,(R Z7193 u75 75),Z3469,Z3469⟩⟩,⟨⟨(R Z808 u96 96),Z4963,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1822,Z5467,Z1822,Z1822⟩,⟨Z2626,Z6716,Z2626,Z2626⟩,⟨Z3668,Z7364,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3881,Z7620,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,(R Z5114 u20 20),Z1076,Z1076⟩,⟨Z2053,(R (R Z5626 u32 32) u96 96),Z2053,Z2053⟩,⟨(R (R Z2899 u52 52) u64 64),Z6889,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4412,Z7827,(R u71 Z361 71)⟩,⟨(R u28 Z1347 28),(R (R Z5241 u32 32) u96 96),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2236,Z5714,Z2236,Z2236⟩,⟨(R (R Z3261 u125 125) u128 128),Z7012,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z647,Z4594,Z647,Z647⟩,⟨(R u65 Z1700 65),(R Z5360 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2448,Z5851,Z2448,Z2448⟩,⟨Z3517,(R Z7242 u75 75),Z3517,Z3517⟩⟩,⟨⟨Z864,(R Z4991 u100 100),Z864,Z864⟩,⟨Z1897,(R (R Z5513 u32 32) u96 96),Z1897,Z1897⟩,⟨Z2651,(R Z6757 u75 75),Z2651,Z2651⟩,⟨Z3719,Z7396,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3775,Z7507,(R u1 Z14 1)⟩,⟨Z913,Z5043,Z913,Z913⟩,⟨(R Z1950 u46 46),Z5545,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2757,Z6799,Z2757,Z2757⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4166 u20 20),Z7697,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1203 u20 20) u23 23) u32 32),(R Z5138 u20 20),(R (R (R Z1203 u20 20) u23 23) u32 32),(R (R (R Z1203 u20 20) u23 23) u32 32)⟩,⟨(R u57 Z2099 57),(R Z5653 u100 100),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2962 121),Z6925,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4448 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1470 u30 30),Z5267,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u124 (R u76 Z2284 76) 124),Z5760,(R u124 (R u76 Z2284 76) 124),(R u124 (R u76 Z2284 76) 124)⟩,⟨Z3373,Z7068,Z3373,Z3373⟩⟩,⟨⟨(R Z700 u110 110),Z4698,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1756,Z5398,Z1756,Z1756⟩,⟨(R (R Z2503 u110 110) u128 128),Z6319,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3589,(R Z7280 u75 75),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3821,Z7554,(R u65 Z32 65)⟩,⟨(R Z968 u87 87),(R Z5073 u20 20),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u7 Z1993 7),(R (R (R Z5588 u32 32) u96 96) u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2789 62),Z6848,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z302 7),Z4316,Z7772,(R u7 Z302 7)⟩,⟨(R u57 Z1245 57),(R Z5164 u20 20),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2159 u46 46),(R Z5673 u100 100),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 (R u121 Z3048 121) 124),Z6946,(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩⟩,⟨⟨Z486,(R Z4474 u100 100),Z486,Z486⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5298,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5790,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3427,Z7144,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z746 71),Z4929,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1787,(R (R Z5437 u32 32) u96 96),Z1787,Z1787⟩,⟨(R u121 Z2551 121),Z6633,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3644,Z7320,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,Z7605,(R u65 Z65 65)⟩,⟨(R Z1046 u23 23),(R Z5097 u20 20),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2032,(R (R Z5611 u32 32) u96 96),Z2032,Z2032⟩,⟨Z2859,Z6866,Z2859,Z2859⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4358,Z7802,(R (R u71 Z333 71) u87 87)⟩,⟨Z1296,Z5204,Z1296,Z1296⟩,⟨Z2204,(R Z5695 u100 100),Z2204,Z2204⟩,⟨Z3231,Z6988,Z3231,Z3231⟩⟩,⟨⟨Z599,Z4543,Z599,Z599⟩,⟨(R (R Z1604 u87 87) u96 96),(R (R Z5346 u32 32) u96 96),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨Z2426,Z5823,Z2426,Z2426⟩,⟨Z3473,(R Z7209 u75 75),Z3473,Z3473⟩⟩,⟨⟨(R u1 Z823 1),Z4978,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1829,Z5478,Z1829,Z1829⟩,⟨(R Z2635 u52 52),Z6723,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3689,Z7371,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3885,Z7626,(R Z163 u12 12)⟩,⟨Z1083,(R (R (R Z5118 u20 20) u32 32) u96 96),Z1083,Z1083⟩,⟨Z2064,(R (R Z5631 u32 32) u96 96),Z2064,Z2064⟩,⟨(R u116 Z2911 116),Z6894,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4427 u32 32) u96 96),Z7843,(R u71 Z365 71)⟩,⟨Z1358,(R (R Z5246 u32 32) u96 96),Z1358,Z1358⟩,⟨(R Z2240 u75 75),Z5732,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3319,Z7018,Z3319,Z3319⟩⟩,⟨⟨Z652,Z4610,Z652,Z652⟩,⟨Z1706,Z5368,Z1706,Z1706⟩,⟨Z2452,Z5857,Z2452,Z2452⟩,⟨Z3524,(R Z7260 u75 75),Z3524,Z3524⟩⟩,⟨⟨(R Z885 u20 20),(R Z4997 u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1903,(R (R Z5517 u32 32) u96 96),Z1903,Z1903⟩,⟨Z2658,(R Z6761 u75 75),Z2658,Z2658⟩,⟨Z3726,Z7425,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3782,Z7532,(R u1 Z18 1)⟩,⟨Z917,Z5053,Z917,Z917⟩,⟨(R (R Z1971 u110 110) u118 118),Z5556,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6809,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z270,(R Z4176 u20 20),Z7702,Z270⟩,⟨Z1220,(R Z5145 u20 20),Z1220,Z1220⟩,⟨(R u121 Z2117 121),(R Z5657 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6929,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z459,(R (R Z4456 u32 32) u96 96),Z459,Z459⟩,⟨(R u94 Z1478 94),Z5273,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R Z2316 u46 46),Z5768,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3382,Z7075,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z713 7),(R Z4905 u20 20),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1760 u100 100),Z5404,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2507,Z6427,Z2507,Z2507⟩,⟨Z3595,(R Z7286 u75 75),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3826,Z7563,(R u1 Z36 1)⟩,⟨(R u116 Z1000 116),(R Z5079 u20 20),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R u71 Z2007 71),(R (R (R Z5592 u32 32) u96 96) u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2826,Z6852,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z310 7),(R Z4322 u100 100),Z7779,(R u7 Z310 7)⟩,⟨(R u121 Z1268 121),(R Z5175 u20 20),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2171,(R Z5677 u100 100),Z2171,Z2171⟩,⟨(R u121 Z3058 121),Z6962,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4488 u100 100),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1566,Z5303,Z1566,Z1566⟩,⟨Z2403,Z5796,Z2403,Z2403⟩,⟨Z3443,Z7154,Z3443,Z3443⟩⟩,⟨⟨(R Z780 u12 12),Z4936,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1802,(R (R Z5442 u32 32) u96 96),Z1802,Z1802⟩,⟨(R Z2582 u52 52),Z6653,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3651,Z7338,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3873,Z7609,(R u65 Z69 65)⟩,⟨Z1056,(R (R (R Z5102 u20 20) u32 32) u96 96),Z1056,Z1056⟩,⟨Z2038,(R (R Z5616 u32 32) u96 96),Z2038,Z2038⟩,⟨(R Z2873 u87 87),Z6874,(R Z2873 u87 87),(R Z2873 u87 87)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4375 u100 100),Z7812,(R u7 Z337 7)⟩,⟨(R u94 Z1320 94),Z5216,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2212,(R Z5701 u100 100),Z2212,Z2212⟩,⟨(R Z3235 u64 64),Z7003,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z623,Z4566,Z623,Z623⟩,⟨(R u1 Z1666 1),(R (R Z5351 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2431,Z5838,Z2431,Z2431⟩,⟨Z3491,(R Z7222 u75 75),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4982 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1839 u52 52),Z5495,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 Z2642 116),Z6727,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3707,Z7379,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z4072 u32 32) u96 96),Z7652,(R u76 Z178 76)⟩,⟨(R Z1101 u30 30),(R (R (R Z5122 u20 20) u32 32) u96 96),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2077 u100 100),(R (R Z5635 u32 32) u96 96),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z2938 57),Z6898,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4432 u32 32) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1389 u92 92),(R Z5251 u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2244,Z5738,Z2244,Z2244⟩,⟨Z3323,Z7031,Z3323,Z3323⟩⟩,⟨⟨Z663,Z4626,Z663,Z663⟩,⟨Z1720,Z5373,Z1720,Z1720⟩,⟨Z2461,Z5999,Z2461,Z2461⟩,⟨Z3545,(R Z7265 u75 75),Z3545,Z3545⟩⟩,⟨⟨Z892,Z5006,Z892,Z892⟩,⟨Z1919,(R Z5524 u100 100),Z1919,Z1919⟩,⟨(R u124 (R u116 Z2697 116) 124),Z6771,(R u124 (R u116 Z2697 116) 124),(R u124 (R u116 Z2697 116) 124)⟩,⟨Z3737,Z7455,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3787,Z7538,(R u65 Z22 65)⟩,⟨(R Z943 u23 23),(R Z5062 u20 20),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5566,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R Z2771 u125 125),Z6813,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z291,(R Z4208 u100 100),Z7708,Z291⟩,⟨(R (R Z1230 u87 87) u96 96),(R Z5152 u20 20),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨(R u121 Z2125 121),(R Z5663 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3030 57),Z6934,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z469 76),(R (R Z4466 u32 32) u96 96),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1487,Z5282,Z1487,Z1487⟩,⟨Z2321,Z5776,Z2321,Z2321⟩,⟨Z3388,Z7088,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4909 u20 20) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1765,Z5411,Z1765,Z1765⟩,⟨(R u57 Z2521 57),Z6469,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3610,Z7294,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,Z7582,(R u1 Z40 1)⟩,⟨Z1008,(R Z5085 u20 20),Z1008,Z1008⟩,⟨(R u71 Z2016 71),(R (R (R Z5597 u32 32) u96 96) u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2836,Z6857,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z319 71),Z4334,Z7787,(R u71 Z319 71)⟩,⟨(R u121 Z1276 121),(R Z5180 u20 20),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5684 u100 100),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),Z6973,(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4500 u100 100),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R Z1578 u23 23) u32 32),(R (R Z5314 u32 32) u96 96),(R (R Z1578 u23 23) u32 32),(R (R Z1578 u23 23) u32 32)⟩,⟨Z2408,Z5801,Z2408,Z2408⟩,⟨Z3451,(R Z7179 u75 75),Z3451,Z3451⟩⟩,⟨⟨(R u76 Z795 76),Z4947,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1816 u100 100),Z5454,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u116 Z2590 116),Z6677,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3658,Z7347,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3877,Z7615,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1072 u87 87),(R Z5108 u20 20),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z2047,(R (R Z5620 u32 32) u96 96),Z2047,Z2047⟩,⟨(R Z2877 u87 87),Z6885,(R Z2877 u87 87),(R Z2877 u87 87)⟩⟩,⟨⟨(R u7 Z341 7),Z4391,Z7822,(R u7 Z341 7)⟩,⟨Z1341,(R (R (R Z5235 u32 32) u96 96) u100 100),Z1341,Z1341⟩,⟨Z2220,Z5710,Z2220,Z2220⟩,⟨Z3257,Z7008,Z3257,Z3257⟩⟩,⟨⟨Z638,Z4575,Z638,Z638⟩,⟨(R u65 Z1692 65),(R Z5356 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2440,Z5843,Z2440,Z2440⟩,⟨Z3501,(R Z7229 u75 75),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4986 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1871,Z5507,Z1871,Z1871⟩,⟨(R u116 Z2646 116),(R Z6748 u75 75),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3713,Z7385,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z194,(R (R (R Z4138 u20 20) u32 32) u96 96),Z7659,Z194⟩,⟨Z1108,(R (R Z5127 u20 20) u100 100),Z1108,Z1108⟩,⟨(R Z2082 u100 100),(R (R Z5640 u32 32) u96 96),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z2945 57),(R Z6910 u75 75),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4439 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1393 u75 75),(R Z5255 u100 100),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R (R Z2267 u12 12) u60 60),Z5743,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z3335,(R Z7047 u75 75),Z3335,Z3335⟩⟩,⟨⟨Z680,Z4654,Z680,Z680⟩,⟨Z1729,Z5379,Z1729,Z1729⟩,⟨(R (R Z2477 u46 46) u64 64),Z6031,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3564,(R Z7269 u75 75),Z3564,Z3564⟩⟩,⟨⟨Z902,Z5026,Z902,Z902⟩,⟨Z1923,(R Z5529 u100 100),Z1923,Z1923⟩,⟨(R u116 Z2705 116),Z6776,(R u116 Z2705 116),(R u116 Z2705 116)⟩,⟨Z3756,Z7461,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3761,Z7495,(R u1 Z7 1)⟩,⟨Z910,Z5037,Z910,Z910⟩,⟨Z1937,Z5541,Z1937,Z1937⟩,⟨Z2735,Z6794,Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4150 u20 20),Z7673,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u94 Z1119 94),(R (R Z5133 u20 20) u100 100),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u57 Z2093 57),(R (R Z5647 u32 32) u96 96),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2956 121),Z6920,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4445 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1447,Z5263,Z1447,Z1447⟩,⟨(R u124 (R u76 Z2278 76) 124),Z5754,(R u124 (R u76 Z2278 76) 124),(R u124 (R u76 Z2278 76) 124)⟩,⟨Z3357,Z7061,Z3357,Z3357⟩⟩,⟨⟨(R u94 Z690 94),Z4671,(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1744,Z5391,Z1744,Z1744⟩,⟨Z2489,Z6245,Z2489,Z2489⟩,⟨Z3583,(R Z7277 u75 75),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3805,Z7548,(R u65 Z29 65)⟩,⟨(R Z964 u87 87),(R Z5068 u20 20),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u7 Z1987 7),Z5583,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2783 62),Z6831,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z296,Z4299,Z7729,Z296⟩,⟨(R u57 Z1239 57),(R Z5159 u20 20),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2145,(R Z5668 u100 100),Z2145,Z2145⟩,⟨(R u124 (R u121 Z3045 121) 124),Z6940,(R u124 (R u121 Z3045 121) 124),(R u124 (R u121 Z3045 121) 124)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4471 u100 100),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5293,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5783,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3422,Z7112,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z739 71),(R Z4915 u20 20),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1776,(R (R Z5434 u32 32) u96 96),Z1776,Z1776⟩,⟨(R u121 Z2547 121),Z6589,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3632,Z7301,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3839,Z7601,(R u65 Z62 65)⟩,⟨Z1023,(R Z5093 u20 20),Z1023,Z1023⟩,⟨(R u71 Z2023 71),(R (R Z5608 u32 32) u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2853,Z6863,Z2853,Z2853⟩⟩,⟨⟨(R u71 Z327 71),Z4348,Z7798,(R u71 Z327 71)⟩,⟨Z1288,(R Z5191 u20 20),Z1288,Z1288⟩,⟨Z2194,(R Z5692 u100 100),Z2194,Z2194⟩,⟨(R u62 Z3181 62),Z6979,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R u76 (R Z595 u75 75) 76) u92 92),Z4514,(R (R u76 (R Z595 u75 75) 76) u92 92),(R (R u76 (R Z595 u75 75) 76) u92 92)⟩,⟨(R (R Z1600 u87 87) u96 96),(R (R Z5342 u32 32) u96 96),(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2420,Z5808,Z2420,Z2420⟩,⟨Z3470,(R Z7196 u75 75),Z3470,Z3470⟩⟩,⟨⟨Z811,(R (R Z4966 u32 32) u96 96),Z811,Z811⟩,⟨Z1823,Z5468,Z1823,Z1823⟩,⟨Z2629,Z6717,Z2629,Z2629⟩,⟨Z3670,Z7365,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3882,Z7622,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,(R (R (R (R Z5115 u20 20) u32 32) u96 96) u100 100),Z1077,Z1077⟩,⟨Z2055,(R (R Z5627 u32 32) u96 96),Z2055,Z2055⟩,⟨(R (R Z2900 u52 52) u64 64),Z6890,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),Z4419,Z7829,(R u71 Z362 71)⟩,⟨(R u28 Z1349 28),(R (R Z5242 u32 32) u96 96),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R Z2237 u75 75),Z5716,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R Z3263 u125 125),Z7015,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z649,Z4595,Z649,Z649⟩,⟨(R u65 Z1701 65),(R Z5362 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2449,Z5853,Z2449,Z2449⟩,⟨Z3519,(R Z7245 u75 75),Z3519,Z3519⟩⟩,⟨⟨Z873,(R Z4992 u100 100),Z873,Z873⟩,⟨Z1899,(R (R Z5514 u32 32) u96 96),Z1899,Z1899⟩,⟨Z2652,(R Z6758 u75 75),Z2652,Z2652⟩,⟨Z3721,Z7405,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3776,Z7515,(R u1 Z15 1)⟩,⟨Z914,Z5044,Z914,Z914⟩,⟨Z1951,Z5547,Z1951,Z1951⟩,⟨Z2758,Z6800,Z2758,Z2758⟩⟩,⟨⟨Z267,(R Z4168 u20 20),Z7698,Z267⟩,⟨(R (R (R Z1204 u20 20) u23 23) u32 32),(R Z5139 u20 20),(R (R (R Z1204 u20 20) u23 23) u32 32),(R (R (R Z1204 u20 20) u23 23) u32 32)⟩,⟨(R u57 Z2100 57),(R Z5654 u100 100),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2963 121),Z6926,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z436 u75 75),(R (R Z4450 u32 32) u96 96),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R Z1472 u30 30),Z5268,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u124 (R u76 Z2287 76) 124),Z5761,(R u124 (R u76 Z2287 76) 124),(R u124 (R u76 Z2287 76) 124)⟩,⟨Z3375,Z7069,Z3375,Z3375⟩⟩,⟨⟨Z705,Z4700,Z705,Z705⟩,⟨Z1757,Z5399,Z1757,Z1757⟩,⟨(R (R Z2504 u110 110) u128 128),Z6371,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3591,(R Z7282 u75 75),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3823,Z7556,(R u65 Z33 65)⟩,⟨(R Z969 u87 87),(R (R (R Z5075 u20 20) u32 32) u96 96),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u7 Z1995 7),(R (R (R Z5589 u32 32) u96 96) u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2790 62),Z6849,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4318 u32 32) u96 96),Z7775,(R u7 Z304 7)⟩,⟨(R u57 Z1248 57),(R Z5165 u20 20),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2161 u46 46),(R Z5674 u100 100),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z3055 121),Z6947,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z491,(R Z4475 u100 100),Z491,Z491⟩,⟨(R (R u94 Z1547 94) u96 96),Z5299,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨(R Z2347 u125 125),Z5791,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3428,Z7145,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z751 71),Z4931,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1788,(R (R Z5438 u32 32) u96 96),Z1788,Z1788⟩,⟨Z2556,Z6635,Z2556,Z2556⟩,⟨Z3645,Z7326,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,Z7606,(R u65 Z66 65)⟩,⟨(R Z1047 u23 23),(R Z5098 u20 20),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z2033,(R (R Z5612 u32 32) u96 96),Z2033,Z2033⟩,⟨Z2862,Z6869,Z2862,Z2862⟩⟩,⟨⟨Z334,(R (R Z4371 u32 32) u96 96),Z7803,Z334⟩,⟨(R u28 Z1302 28),Z5205,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2207,(R Z5697 u100 100),Z2207,Z2207⟩,⟨(R Z3232 u64 64),Z6989,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z609,Z4554,Z609,Z609⟩,⟨(R Z1605 u87 87),(R (R Z5347 u32 32) u96 96),(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨Z2428,Z5825,Z2428,Z2428⟩,⟨Z3475,(R Z7218 u75 75),Z3475,Z3475⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R Z4979 u32 32) u96 96) u100 100),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1831,Z5488,Z1831,Z1831⟩,⟨(R Z2637 u52 52),Z6724,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3690,Z7372,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3886,Z7627,(R Z164 u20 20)⟩,⟨Z1086,(R (R (R Z5119 u20 20) u32 32) u96 96),Z1086,Z1086⟩,⟨Z2070,(R (R Z5632 u32 32) u96 96),Z2070,Z2070⟩,⟨Z2914,Z6895,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4428 u32 32) u96 96),Z7845,(R u71 Z366 71)⟩,⟨Z1378,(R Z5247 u100 100),Z1378,Z1378⟩,⟨(R Z2241 u75 75),Z5733,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3320,Z7019,Z3320,Z3320⟩⟩,⟨⟨Z653,Z4611,Z653,Z653⟩,⟨Z1712,Z5369,Z1712,Z1712⟩,⟨Z2453,Z5859,Z2453,Z2453⟩,⟨Z3525,(R Z7261 u75 75),Z3525,Z3525⟩⟩,⟨⟨(R Z887 u20 20),(R Z4998 u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1905,(R (R Z5518 u32 32) u96 96),Z1905,Z1905⟩,⟨Z2659,(R Z6763 u75 75),Z2659,Z2659⟩,⟨Z3732,Z7428,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3783,Z7533,(R u65 Z19 65)⟩,⟨(R (R Z938 u20 20) u23 23),(R Z5058 u20 20),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨(R Z1973 u118 118),Z5558,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6810,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z286,(R Z4178 u20 20),Z7704,Z286⟩,⟨Z1224,(R Z5148 u20 20),Z1224,Z1224⟩,⟨(R u121 Z2119 121),(R Z5658 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6931,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4457 u32 32) u96 96),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u94 Z1479 94),Z5276,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2318 u46 46),Z5769,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3384,Z7076,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z714 7),(R Z4906 u20 20),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1761 u100 100),Z5405,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u57 Z2509 57),Z6431,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3596,(R Z7287 u75 75),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3827,Z7569,(R u1 Z37 1)⟩,⟨Z1002,(R Z5081 u20 20),Z1002,Z1002⟩,⟨(R u71 Z2010 71),(R (R (R Z5593 u32 32) u96 96) u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2827,Z6853,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z315 7),Z4328,Z7781,(R u7 Z315 7)⟩,⟨(R u121 Z1270 121),(R Z5177 u20 20),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2177,(R Z5681 u100 100),Z2177,Z2177⟩,⟨(R u121 Z3059 121),Z6965,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4490 u100 100),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1572,Z5304,Z1572,Z1572⟩,⟨Z2404,Z5797,Z2404,Z2404⟩,⟨Z3445,Z7158,Z3445,Z3445⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z4940 u100 100),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R Z1813 u100 100),(R Z5444 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2584 u52 52),Z6655,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3653,Z7340,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,Z7612,(R u65 Z70 65)⟩,⟨Z1058,(R (R Z5103 u20 20) u100 100),Z1058,Z1058⟩,⟨Z2041,(R (R Z5617 u32 32) u96 96),Z2041,Z2041⟩,⟨(R Z2874 u87 87),Z6875,(R Z2874 u87 87),(R Z2874 u87 87)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4376 u100 100),Z7814,(R u7 Z338 7)⟩,⟨Z1322,Z5218,Z1322,Z1322⟩,⟨Z2213,(R Z5702 u100 100),Z2213,Z2213⟩,⟨Z3254,Z7004,Z3254,Z3254⟩⟩,⟨⟨Z625,Z4570,Z625,Z625⟩,⟨(R u1 Z1672 1),(R Z5352 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2433,Z5839,Z2433,Z2433⟩,⟨Z3495,(R Z7223 u75 75),Z3495,Z3495⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4983 u32 32) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1842 u52 52),Z5496,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u116 Z2643 116),Z6732,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3708,Z7380,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4076 u100 100),Z7654,(R u76 Z181 76)⟩,⟨Z1103,(R (R (R Z5123 u20 20) u32 32) u96 96),Z1103,Z1103⟩,⟨(R Z2078 u100 100),(R (R Z5637 u32 32) u96 96),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z2939 57),Z6900,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4433 u32 32) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1390 u75 75) u92 92),(R Z5252 u100 100),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨Z2247,Z5739,Z2247,Z2247⟩,⟨Z3325,Z7033,Z3325,Z3325⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4635,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1723,Z5375,Z1723,Z1723⟩,⟨Z2463,Z6005,Z2463,Z2463⟩,⟨Z3546,(R Z7266 u75 75),Z3546,Z3546⟩⟩,⟨⟨Z894,Z5009,Z894,Z894⟩,⟨Z1920,(R Z5526 u100 100),Z1920,Z1920⟩,⟨(R u116 Z2699 116),Z6772,(R u116 Z2699 116),(R u116 Z2699 116)⟩,⟨Z3738,Z7456,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3789,Z7539,(R u65 Z23 65)⟩,⟨Z945,(R Z5063 u20 20),Z945,Z945⟩,⟨Z1977,Z5569,Z1977,Z1977⟩,⟨(R u62 Z2774 62),Z6817,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z292,Z4251,Z7713,Z292⟩,⟨(R Z1231 u87 87),(R Z5154 u20 20),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u121 Z2126 121),(R Z5664 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3031 57),Z6935,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4467 u32 32) u96 96),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1490,Z5286,Z1490,Z1490⟩,⟨Z2332,Z5778,Z2332,Z2332⟩,⟨Z3390,Z7090,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z722 7),(R Z4910 u20 20),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1767,Z5414,Z1767,Z1767⟩,⟨(R u121 Z2538 121),Z6471,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3611,Z7295,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3831,Z7597,(R u1 Z41 1)⟩,⟨(R u116 Z1009 116),(R Z5087 u20 20),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨(R u71 Z2018 71),(R (R Z5598 u32 32) u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2848 u23 23),Z6858,(R Z2848 u23 23),(R Z2848 u23 23)⟩⟩,⟨⟨(R u71 Z320 71),Z4336,Z7788,(R u71 Z320 71)⟩,⟨(R u121 Z1277 121),(R Z5183 u20 20),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z5687 u100 100),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6974,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4502 u100 100),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1591,Z5321,Z1591,Z1591⟩,⟨Z2413,Z5803,Z2413,Z2413⟩,⟨Z3455,(R Z7182 u75 75),Z3455,Z3455⟩⟩,⟨⟨(R u76 Z797 76),Z4951,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1817,Z5458,Z1817,Z1817⟩,⟨(R u116 Z2602 116),Z6679,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3661,Z7350,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3878,Z7617,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1073 u87 87),(R Z5110 u20 20),(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨Z2048,(R (R Z5621 u32 32) u96 96),Z2048,Z2048⟩,⟨Z2878,Z6886,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z342 7),Z4399,Z7823,(R u7 Z342 7)⟩,⟨(R u28 Z1343 28),(R (R Z5237 u32 32) u96 96),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2223,Z5711,Z2223,Z2223⟩,⟨(R (R Z3258 u125 125) u128 128),Z7009,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z641,Z4578,Z641,Z641⟩,⟨(R u65 Z1694 65),(R Z5357 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2441,Z5844,Z2441,Z2441⟩,⟨Z3503,(R Z7232 u75 75),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4987 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1879,(R (R (R Z5509 u32 32) u96 96) u100 100),Z1879,Z1879⟩,⟨(R u116 Z2647 116),(R Z6752 u75 75),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3715,Z7387,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4139 u20 20) u32 32) u96 96),Z7660,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u94 Z1110 94),(R (R Z5128 u20 20) u100 100),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2083,(R (R Z5642 u32 32) u96 96),Z2083,Z2083⟩,⟨(R u57 Z2946 57),(R Z6911 u75 75),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4440 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R u28 (R (R Z1415 u12 12) u20 20) 28) u32 32),(R Z5257 u100 100),(R (R u28 (R (R Z1415 u12 12) u20 20) 28) u32 32),(R (R u28 (R (R Z1415 u12 12) u20 20) 28) u32 32)⟩,⟨(R u124 Z2271 124),Z5744,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3351,Z7054,Z3351,Z3351⟩⟩,⟨⟨(R u94 Z681 94),Z4656,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1732,Z5381,Z1732,Z1732⟩,⟨(R Z2479 u64 64),Z6067,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3566,(R Z7272 u75 75),Z3566,Z3566⟩⟩,⟨⟨Z904,Z5030,Z904,Z904⟩,⟨Z1924,(R Z5531 u100 100),Z1924,Z1924⟩,⟨(R u124 (R u116 Z2707 116) 124),Z6785,(R u124 (R u116 Z2707 116) 124),(R u124 (R u116 Z2707 116) 124)⟩,⟨Z3757,Z7463,Z3757,Z3757⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31332 ok31332)
