import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s15558 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7852081178) (lf 155653) (lf 155653)) (lf 129757137731789) (lf 1711431637323710524) (lf 8412670144302153367576)) (node (node (lf 5972893705) (lf 6979665932) (lf 5972893705) (lf 5972893705)) (lf 136903762043093) (lf 3211591) (lf 117659824472116)) (node (node (lf 129754184655012) (lf 999917870841004106) (lf 129754184655012) (lf 129754184655012)) (lf 843875) (lf 3441023) (lf 8486421102795223040044)) (node (lf 11584834534455803985946) (lf 13577312605488510992464) (lf 123158993305676) (lf 9150593966940080570422))) (node (node (node (lf 42334217805837) (lf 1130522264866586662) (lf 42334217805837) (lf 42334217805837)) (lf 12396644407632502292496) (lf 17248952545) (lf 117658213859356)) (node (node (lf 10478164998020038557708) (lf 82466190868502) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 9150593986187843240088) (lf 3440987) (lf 125356808634426)) (node (lf 1466419) (lf 1108016365720846534) (lf 98966515908636) (lf 7822239241346715402292)) (node (lf 4228309039) (lf 2007219) (lf 131956697071716) (lf 8855464088253328293964))) (node (node (node (lf 29139004497941) (lf 1130522265537675312) (lf 29139004497941) (lf 29139004497941)) (lf 51133264076869) (lf 3162391) (lf 8855247889082935050268)) (node (node (lf 1351717) (lf 1071939182069088278) (lf 1351717) (lf 1351717)) (lf 6241820749) (lf 3391851) (lf 136353804124246)) (node (lf 93091568025196665124454420) (lf 1630363545496207402) (lf 1753174) (lf 9150503893848021368884)) (node (lf 125908377247941) (lf 2040053) (lf 102264782405656) (lf 9150666047623862812768))) (node (node (node (lf 10256632915856673923090) (lf 1130525566220091472) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 9076798002144061571222) (lf 3309873) (lf 8855392004271011168284)) (node (node (lf 1417261) (lf 972867686445547556) (lf 1417261) (lf 1417261)) (lf 15034212566) (lf 3424633) (lf 6863008545114027376684)) (node (lf 1107989974220161174) (lf 15906676941) (lf 112162266251316) (lf 9150666023434607001652)) (node (lf 118761216065732) (lf 16577781975) (lf 7527082313574408159256) (lf 16844668940)))) (node (node (node (node (lf 548883) (lf 138001997414426) (lf 548883) (lf 548883)) (lf 6376005711) (lf 2105581) (lf 8855401009271242670104)) (node (node (lf 10268876937) (lf 675621309711040532) (lf 10268876937) (lf 10268876937)) (lf 16711885015) (lf 3178833) (lf 131953475846196)) (node (lf 7449485359) (lf 107598678076773038304280644) (lf 1245208) (lf 8265096202707324796972)) (node (lf 16778748082) (lf 1153054011731837136) (lf 117661971955796) (lf 8265105217603160948794))) (node (node (node (lf 385055) (lf 138001460477994) (lf 385055) (lf 385055)) (lf 15101206733) (lf 3195139) (lf 6641602571436743295004)) (node (node (lf 4228112411) (lf 855766396733571094) (lf 4228112411) (lf 4228112411)) (lf 5570650139) (lf 3375457) (lf 117661435084876)) (node (lf 3959873587) (lf 1108016365720617126) (lf 116558702215196) (lf 8855256909476329340980)) (node (lf 12819316918) (lf 2023603) (lf 136355548954736) (lf 8265105231896812109908))) (node (node (node (lf 46732801187861) (lf 138001460576318) (lf 46732801187861) (lf 46732801187861)) (lf 9003002018649834406084) (lf 3195163) (lf 7896026204447548293148)) (node (node (lf 125356406571173) (lf 4966400026) (lf 125356406571173) (lf 125356406571173)) (lf 15101305037) (lf 3375473) (lf 136354475212896)) (node (lf 1499191) (lf 925805) (lf 1966192) (lf 9150539922645040398388)) (node (lf 1468229558850871362) (lf 2023543) (lf 123155503644696) (lf 137997836189704))) (node (node (node (lf 118209782161559) (lf 972852292208508936) (lf 118209782161559) (lf 118209782161559)) (lf 53332287348821) (lf 3424567) (lf 9150593952646429409308)) (node (node (lf 33538124898341) (lf 972868785957175334) (lf 33538124898341) (lf 33538124898341)) (lf 1827030) (lf 3187075) (lf 8412535047308448284716)) (node (lf 3691421721) (lf 7584211047) (lf 131953475846196) (lf 7822338321638029361206)) (node (lf 647243) (lf 8121147497) (lf 8855247886883911794712) (lf 138003608223756)))) (node (node (node (node (lf 2483134469) (lf 138003608223770) (lf 2483134469) (lf 2483134469)) (lf 7449731147) (lf 7986864191) (lf 9150593950447406153752)) (node (node (lf 3959660571) (lf 972858889278275604) (lf 3959660571) (lf 3959660571)) (lf 136904298930389) (lf 3424597) (lf 123157516910646)) (node (lf 4228243495) (lf 1099008066820260036) (lf 102264782405656) (lf 8855446056262632734764)) (node (lf 4094074925) (lf 974965) (lf 136353669906516) (lf 8855392030659290234956))) (node (node (node (lf 5435957261) (lf 138003205521450) (lf 5435957261) (lf 5435957261)) (lf 131956429430988) (lf 3178761) (lf 8486276978811053899804)) (node (node (lf 6375858207) (lf 8191210135125922136086) (lf 6375858207) (lf 6375858207)) (lf 1810525) (lf 3514795) (lf 125358553464916)) (node (lf 12550840499) (lf 66528037642343) (lf 131951865233436) (lf 8486340042399976734772)) (node (lf 5033746499) (lf 1859795) (lf 6715317487938654404632) (lf 9150593983432754987092))) (node (node (node (lf 117110136348821) (lf 1130534361105285182) (lf 117110136348821) (lf 117110136348821)) (lf 9003002018649834291348) (lf 3162407) (lf 8855274910680699322396)) (node (node (lf 1324087980348203042) (lf 118753161986074) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 1008927826794610844) (lf 3482023) (lf 6862999537914772619308)) (node (lf 3691307031) (lf 7584194661) (lf 116559775957036) (lf 9150548929844295155764)) (node (lf 15436792007) (lf 8121147447) (lf 136349643374616) (lf 1130507969201946632))) (node (node (node (lf 117659959230615) (lf 81370839941132) (lf 117659959230615) (lf 117659959230615)) (lf 53332287348761) (lf 3391803) (lf 112161729380396)) (node (node (lf 33538124849165) (lf 999917870841004074) (lf 33538124849165) (lf 33538124849165)) (lf 1585320401457348696) (lf 3416479) (lf 8264979109117012951084)) (node (lf 171527438237720) (lf 16108085478) (lf 116560447045686) (lf 8265096208204882935862)) (node (lf 44535388921869) (lf 1153058410315284696) (lf 8264961083723387158552) (lf 137998775959574)))) (node (node (node (node (lf 145137145610249) (lf 1130507971215212582) (lf 145137145610249) (lf 145137145610249)) (lf 1712209) (lf 210014640521278) (lf 100066027552796)) (node (node (lf 15944730714125) (lf 891794097059708948) (lf 15944730714125) (lf 15944730714125)) (lf 16711950553) (lf 3424599) (lf 136351656640566)) (node (lf 1369121227842879504) (lf 1099008066820014244) (lf 131951596797976) (lf 8855473077860397006892)) (node (lf 34638576148527) (lf 811059) (lf 131955757547606) (lf 8486466156383682871372))) (node (node (node (lf 1543675923) (lf 1130507971886301232) (lf 1543675923) (lf 1543675923)) (lf 712787) (lf 3162383) (lf 6862999529118679597084)) (node (node (lf 1843353) (lf 82470352011286) (lf 1843353) (lf 1843353)) (lf 761885) (lf 3457381) (lf 123159664394326)) (node (lf 33538661834789) (lf 7449976875) (lf 1490998) (lf 7896125296833490157620)) (node (lf 55531042021381) (lf 991349) (lf 9150287705672744402968) (lf 8855464093750886432854))) (node (node (node (lf 116560313417877) (lf 138002668585034) (lf 116560313417877) (lf 116560313417877)) (lf 122610110881991) (lf 3457325) (lf 8855355975473992138780)) (node (node (lf 1884327) (lf 90164919877668) (lf 1884327) (lf 1884327)) (lf 794719) (lf 3506547) (lf 8264952087519248678956)) (node (lf 100617327796375) (lf 7315497005) (lf 131952938975276) (lf 9150593965840568942644)) (node (lf 14027382921) (lf 7986667575) (lf 7822194189957278826520) (lf 137997836943368))) (node (node (node (lf 48929945346069) (lf 2818785292) (lf 48929945346069) (lf 48929945346069)) (lf 66526426865689) (lf 3309887) (lf 100067638165556)) (node (node (lf 11812577444) (lf 108858631077958) (lf 11812577444) (lf 11812577444)) (lf 9445746397716005191888) (lf 3539325) (lf 7822338316140471222316)) (node (lf 34638576115739) (lf 1974385) (lf 123157785346106) (lf 8855401025763917086774)) (node (lf 100344827939107644646129676) (lf 2056379) (lf 8265060162915189489688) (lf 1130517865746268182))))) (node (node (node (node (node (lf 286725) (lf 16844668954) (lf 286725) (lf 286725)) (lf 129757137707204) (lf 2105595) (lf 8855392002071987912728)) (node (node (lf 10268893333) (lf 96764002959372) (lf 10268893333) (lf 10268893333)) (lf 119311441764505) (lf 3227975) (lf 123157382692916)) (node (node (lf 3288719403) (lf 118754235842634) (lf 3288719403) (lf 3288719403)) (lf 15504023779) (lf 3473791) (lf 8855355984270085161004)) (node (lf 11584825526706189451290) (lf 13577312605488510992432) (lf 126457528238156) (lf 9150611981338590085174))) (node (node (node (lf 9887652997286160605188) (lf 1130525563401519142) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 12396716465226540220432) (lf 2105585) (lf 123155772080156)) (node (node (lf 14832345237) (lf 999881586956779542) (lf 14832345237) (lf 14832345237)) (lf 6241738779) (lf 3473755) (lf 126456320278586)) (node (lf 3691421747) (lf 1108016365720846502) (lf 100066027552796) (lf 7896026217641687826484)) (node (lf 4228309023) (lf 2056439) (lf 136354743648356) (lf 9150611993433217990732))) (node (node (node (lf 46731190542357) (lf 1130525564072607792) (lf 46731190542357) (lf 46731190542357)) (lf 51133264076821) (lf 3227927) (lf 9150395794262824747036)) (node (node (lf 55528894341157) (lf 90162772344858) (lf 55528894341157) (lf 55528894341157)) (lf 6241820701) (lf 3441003) (lf 125359358771296)) (node (lf 134152566751396) (lf 1630363545496010794) (lf 1835104) (lf 7896161325630509187124)) (node (lf 125358554316997) (lf 2007269) (lf 112160387203096) (lf 9150666049822886068324))) (node (node (node (lf 10256777031044749778962) (lf 1130534362850115672) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 9076770979996205891734) (lf 3424565) (lf 9150539909450900865052)) (node (node (lf 26941055131685) (lf 855775192826593318) (lf 26941055131685) (lf 26941055131685)) (lf 15034212566) (lf 3449251) (lf 7527091331768779194412)) (node (lf 1107986125593821334) (lf 15906676909) (lf 116560312827956) (lf 7822257256844736544822)) (node (lf 118760544960648) (lf 16577781943) (lf 7896017195049270280216) (lf 138000520839180)))) (node (node (node (node (lf 548899) (lf 16844931098) (lf 548899) (lf 548899)) (lf 7449747535) (lf 2105565) (lf 9150548914451132366872)) (node (node (lf 14563877013) (lf 675621310784782356) (lf 14563877013) (lf 14563877013)) (lf 14564384921) (lf 3342673) (lf 102266795671606)) (node (lf 3154468903) (lf 107598678076773038304280612) (lf 94568200896536) (lf 8265105209906579554348)) (node (lf 4094124085) (lf 1153054011731837104) (lf 123159530176596) (lf 8855473085556978401338))) (node (node (node (lf 1216014783430770704) (lf 138001997414442) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 16174948557) (lf 3252619) (lf 6715389547731715719196)) (node (node (lf 6375596059) (lf 972859988790034454) (lf 6375596059) (lf 6375596059)) (lf 1558297154291384394) (lf 3408225) (lf 123158993305676)) (node (lf 3959840803) (lf 9076870067985174806694) (lf 117658213859356) (lf 9150404814656219037748)) (node (lf 1564849) (lf 2056419) (lf 85772107743256) (lf 8855401042256591503444))) (node (node (node (lf 99516339658901) (lf 1130517868430622782) (lf 99516339658901) (lf 99516339658901)) (lf 9003002018649834406036) (lf 3293467) (lf 8264961085922410414108)) (node (node (lf 15302230181) (lf 118753161723930) (lf 15302230181) (lf 15302230181)) (lf 14832804045) (lf 3408241) (lf 136354743648356)) (node (lf 3691405335) (lf 893029) (lf 2031736) (lf 8265105214304626065460)) (node (lf 1468229559387799623) (lf 991351) (lf 125354526933016) (lf 137997836304392))) (node (node (node (lf 12215058583) (lf 8191327221019652587528) (lf 12215058583) (lf 12215058583)) (lf 66526426882133) (lf 3178809) (lf 98967589650476)) (node (node (lf 24741897609229) (lf 1071947978162110502) (lf 24741897609229) (lf 24741897609229)) (lf 1843297) (lf 3219847) (lf 8855256905078282829868)) (node (lf 8120623157) (lf 925807) (lf 136351522422836) (lf 7896125297933001785398)) (node (lf 614467) (lf 8121147481) (lf 6863008534118911098904) (lf 138004682096652)))) (node (node (node (node (lf 1188963496839159812) (lf 138004682096666) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 6375989319) (lf 7449862207) (lf 9150611964845915668504)) (node (node (lf 3959676955) (lf 81370839990292) (lf 3959676955) (lf 3959676955)) (lf 16711885013) (lf 3490133) (lf 125356540198966)) (node (lf 7449468967) (lf 1099008066820260004) (lf 116558433779736) (lf 9150593961442522431532)) (node (lf 4094074909) (lf 974947) (lf 123159664394326) (lf 9150539935839179931724))) (node (node (node (lf 3288473609) (lf 138003608223786) (lf 3288473609) (lf 3288473609)) (lf 1728595) (lf 3293449) (lf 8855211860285916020764)) (node (node (lf 1286297) (lf 8781505945485701529622) (lf 1286297) (lf 1286297)) (lf 794717) (lf 3375461) (lf 126458065109076)) (node (lf 12550856883) (lf 66528037642341) (lf 136349911810076) (lf 8855274923874838855732)) (node (lf 5570617411) (lf 1859763) (lf 7526974227183351070744) (lf 9150611997831264501844))) (node (node (node (lf 98966516727957) (lf 138001997447238) (lf 98966516727957) (lf 98966516727957)) (lf 1761367) (lf 3227943) (lf 9150422815860589019164)) (node (node (lf 1324114368627269666) (lf 999917870841004058) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 1826911) (lf 3359091) (lf 7527082324569524437036)) (node (lf 34638307581975) (lf 7584194637) (lf 117659287601196) (lf 8412724202890844700724)) (node (lf 14027382981) (lf 974951) (lf 6641602569237720039448) (lf 137997836697608))) (node (node (node (lf 14362787991) (lf 82466190835724) (lf 14362787991) (lf 14362787991)) (lf 66526426882073) (lf 3440955) (lf 116559775957036)) (node (node (lf 90673421238059478307651620) (lf 118754235842602) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1585320401323098192) (lf 3441021) (lf 8486340038001930223660)) (node (lf 171531867439128) (lf 16108085478) (lf 117659958689846) (lf 8412670160794827784246)) (node (lf 59928551710733) (lf 140754200477940) (lf 8412535036313332006936) (lf 1130500273559961622)))) (node (node (node (node (lf 1245321) (lf 1130512369261789222) (lf 1245321) (lf 1245321)) (lf 62127843434573) (lf 210014103650366) (lf 102265050841116)) (node (node (lf 33537051025429) (lf 936830093333495828) (lf 33537051025429) (lf 33537051025429)) (lf 15101272217) (lf 3490135) (lf 112162668904506)) (node (lf 1369155862660497424) (lf 1892455) (lf 136349643374616) (lf 9150666019036560490540)) (node (lf 34638576148511) (lf 679987) (lf 136353804124246) (lf 8486511192379956658252))) (node (node (node (lf 1812127763) (lf 1130512369932877872) (lf 1812127763) (lf 1812127763)) (lf 14430150867) (lf 3211535) (lf 7822230220953321111580)) (node (node (lf 15033663640) (lf 936831192845123606) (lf 15033663640) (lf 15033663640)) (lf 6510321749) (lf 3506533) (lf 125358687682646)) (node (lf 4094074917) (lf 7449894987) (lf 1523770) (lf 8265060178308352278580)) (node (lf 14295867589) (lf 958565) (lf 94568200896536) (lf 9150612004428334268512))) (node (node (node (lf 954862087519273109) (lf 138003205521482) (lf 954862087519273109) (lf 954862087519273109)) (lf 122609976533143) (lf 3522861) (lf 9150503880653881835548)) (node (node (lf 15436529831) (lf 90166933143588) (lf 15436529831) (lf 15436529831)) (lf 6510338079) (lf 3252619) (lf 8486313016404165951532)) (node (lf 105015642742935) (lf 16175177957) (lf 136350985551916) (lf 8855464075059188760628)) (node (lf 14564335813) (lf 16712130791) (lf 8412490000317058220056) (lf 1130534357481406472))) (node (node (node (lf 1677910025) (lf 118753161592844) (lf 1677910025) (lf 1677910025)) (lf 66526963769369) (lf 3350935) (lf 102266661453876)) (node (node (lf 129754184655012) (lf 936857581124190278) (lf 129754184655012) (lf 129754184655012)) (lf 1859683) (lf 3359103) (lf 7896125292435443646508)) (node (lf 34638576050203) (lf 62129856913457) (lf 126456320278586) (lf 9150548930943806783542)) (node (lf 1062970472298815684) (lf 958525) (lf 8412634115505134338072) (lf 1130525562327777302))))) (node (node (node (node (node (lf 548869) (lf 138000520839194) (lf 548869) (lf 548869)) (lf 5436465227) (lf 2056429) (lf 9150539907251877609496)) (node (node (lf 84122774184073) (lf 108858631045132) (lf 84122774184073) (lf 84122774184073)) (lf 15101272279) (lf 3342663) (lf 125356405981236)) (node (node (lf 3288719399) (lf 972891875701358672) (lf 3288719399) (lf 3288719399)) (lf 15436906723) (lf 3506559) (lf 9150503889449974857772)) (node (lf 137451705688242) (lf 13577312604388730732592) (lf 131955086458956) (lf 7896161328929044070458))) (node (node (node (lf 9887797112474236461060) (lf 1130534359494672422) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 101553901350691461298487312) (lf 2105569) (lf 125354795368476)) (node (node (lf 14765236372) (lf 82470351618070) (lf 14765236372) (lf 14765236372)) (lf 6376022091) (lf 3490139) (lf 131953878499386)) (node (lf 3959857203) (lf 1071983720075411622) (lf 102265050841116) (lf 8264961099116549947444)) (node (lf 11732412989545260630046) (lf 2023651) (lf 131956831289446) (lf 8855473095452583051340))) (node (node (node (lf 46732801155093) (lf 1130534360165761072) (lf 46732801155093) (lf 46732801155093)) (lf 102762974726248130400632900) (lf 3293463) (lf 6863008536317934354460)) (node (node (lf 125906229502117) (lf 972868784883023898) (lf 125906229502117) (lf 125906229502117)) (lf 6241755165) (lf 3457387) (lf 126458870415456)) (node (lf 134152566751380) (lf 1630362445313294378) (lf 1867876) (lf 8265096207105371308084)) (node (lf 1630279) (lf 2007253) (lf 116558433779736) (lf 16845283370))) (node (node (node (lf 10256777044238889312274) (lf 1130534363252768862) (lf 10256777044238889312274) (lf 10256777044238889312274)) (lf 9076798002144061472918) (lf 3473717) (lf 8265105201110486532124)) (node (node (lf 33538393350187) (lf 8191210143922015158310) (lf 33538393350187) (lf 33538393350187)) (lf 1835231) (lf 3473785) (lf 7822239236948668891180)) (node (lf 1107989974220062870) (lf 15906480301) (lf 117659824472116) (lf 8264979114614571089974)) (node (lf 118761216065672) (lf 16577650871) (lf 8264952076524132401176) (lf 16844931084)))) (node (node (node (node (lf 1161964990027153412) (lf 138002668584986) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 5302214727) (lf 1941725) (lf 8412724187497681911832)) (node (node (lf 14563877001) (lf 675621312932266004) (lf 14563877001) (lf 14563877001)) (lf 136903762043033) (lf 3375445) (lf 112162400469046)) (node (lf 4228243499) (lf 107598678076771388835266596) (lf 98966247473176) (lf 8855401020266358947884)) (node (lf 4094124077) (lf 9445818464107209818288) (lf 125358553464916) (lf 8265096220299510841420))) (node (node (node (lf 1140957193) (lf 16844931114) (lf 1140957193) (lf 1140957193)) (lf 132506252353741) (lf 3318163) (lf 6862963500321660567580)) (node (node (lf 4228112407) (lf 82470351749142) (lf 4228112407) (lf 4228112407)) (lf 1558297154291384346) (lf 3440993) (lf 131955086458956)) (node (lf 3959840787) (lf 62129454243941) (lf 123155772080156) (lf 7527109350565335220276)) (node (lf 2105521) (lf 2056403) (lf 6346382606463792283672) (lf 9150548947436481200212))) (node (node (node (lf 117108525703317) (lf 1130522266477199422) (lf 117108525703317) (lf 117108525703317)) (lf 9002984002601856041108) (lf 3490077) (lf 8855256896282189807644)) (node (node (lf 15302295717) (lf 972886377069330458) (lf 15302295717) (lf 15302295717)) (lf 14832803997) (lf 3441009) (lf 131956831289446)) (node (lf 4228309031) (lf 893005) (lf 98967589650476) (lf 8412679166894570913844)) (node (lf 12027736550504854511682) (lf 8121147495) (lf 126454038577176) (lf 137997836435464))) (node (node (node (lf 14362542231) (lf 972852293282758664) (lf 14362542231) (lf 14362542231)) (lf 48934106603545) (lf 3309881) (lf 100067101294636)) (node (node (lf 33538393350181) (lf 96761989693482) (lf 33538393350181) (lf 33538393350181)) (lf 53332690018385) (lf 3375485) (lf 9150404810258172526636)) (node (lf 8120623129) (lf 7584211047) (lf 102266795671606) (lf 8265060179407863906358)) (node (lf 1679437) (lf 8121032793) (lf 7527091320773662916632) (lf 137998775828502)))) (node (node (node (node (lf 1188963496839159812) (lf 137999849701414) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 7449731143) (lf 210014640652382) (lf 94568469331996)) (node (node (lf 10404224882845128286226) (lf 738671705568083988) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 14564368537) (lf 3359063) (lf 126456051843126)) (node (lf 7449600047) (lf 1099004218327990436) (lf 117657945423896) (lf 8855464070661142249516)) (node (lf 4094009373) (lf 974931) (lf 125358687682646) (lf 8265105227498765598796))) (node (node (node (lf 5435957257) (lf 16845176874) (lf 5435957257) (lf 5435957257)) (lf 5839167571) (lf 3195149) (lf 9150359765465805717532)) (node (node (lf 15100780697) (lf 891795196571336726) (lf 15100780697) (lf 15100780697)) (lf 761941) (lf 3391845) (lf 131955623329876)) (node (lf 1482805) (lf 1621361844068098150) (lf 1409068) (lf 9150422829054728552500)) (node (lf 1613893) (lf 1728691) (lf 7822122132363240767512) (lf 8855446079352376918102))) (node (node (node (lf 116558702772373) (lf 1130517868967493702) (lf 116558702772373) (lf 116558702772373)) (lf 48934106488855) (lf 3309863) (lf 7822338307344378200092)) (node (node (lf 1324114369164197927) (lf 118754235842586) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 6510338135) (lf 3391859) (lf 7822230229749414133804)) (node (lf 93696104730988573316399126) (lf 7315693645) (lf 123156845821996) (lf 8486511179185817124916)) (node (lf 14564253893) (lf 974935) (lf 6715389545532692463640) (lf 1130517864806744072))) (node (node (node (lf 1253401) (lf 82468338319372) (lf 1253401) (lf 1253401)) (lf 66526963769429) (lf 3506491) (lf 117659287601196)) (node (node (lf 90673421238057828838834188) (lf 972874283515314224) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 15101321433) (lf 3473789) (lf 8855274919476792344620)) (node (lf 1531963) (lf 1966319) (lf 123157516910646) (lf 8265105215404137693238)) (node (lf 59928820162629) (lf 1153058410315284696) (lf 8855256894083166552088) (lf 1130507970141470742)))) (node (node (node (node (lf 24740957921293) (lf 137999849963558) (lf 24740957921293) (lf 24740957921293)) (lf 62128917192781) (lf 17249018097) (lf 112160655638556)) (node (node (lf 10478164998020038606860) (lf 972858890352525332) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 136904298930329) (lf 3359067) (lf 116560715481146)) (node (lf 16174686381) (lf 61029808136231) (lf 1277980) (lf 6863008549512073887796)) (node (lf 4228341815) (lf 13651122103079349665842) (lf 126458870415456) (lf 8855446073854818779212))) (node (node (node (lf 1220629) (lf 138000521052208) (lf 1220629) (lf 1220629)) (lf 14363033811) (lf 3244303) (lf 8264952078723155656732)) (node (node (lf 2885984291) (lf 8191327228716233981974) (lf 2885984291) (lf 2885984291)) (lf 6510321741) (lf 3228009) (lf 126458199326806)) (node (lf 4094074901) (lf 7449698347) (lf 1671244) (lf 8412634130898297126964)) (node (lf 15369609413) (lf 958549) (lf 98966247473176) (lf 8855473106447699329120))) (node (node (node (lf 1237015) (lf 138003608223818) (lf 1237015) (lf 1237015)) (lf 9076798002144061571270) (lf 3178801) (lf 7896161312436369653788)) (node (node (lf 3959791659) (lf 792723701350400036) (lf 3959791659) (lf 3959791659)) (lf 6510338135) (lf 3375481) (lf 8855247897879028072492)) (node (lf 855784546461073558) (lf 16175177933) (lf 100067638165556) (lf 9150611980239078457396)) (node (lf 14027366537) (lf 16712130775) (lf 8855211858086892765208) (lf 137998775795724))) (node (node (node (lf 48929945346057) (lf 90166933094412) (lf 48929945346057) (lf 48929945346057)) (lf 123709622509781) (lf 3547567) (lf 112162266251316)) (node (node (lf 15839133869) (lf 972886378143219782) (lf 15839133869) (lf 15839133869)) (lf 6913040483) (lf 3383707) (lf 8265060173910305767468)) (node (lf 11584834534455804051498) (lf 62129856716849) (lf 136351925076026) (lf 8412724203990356328502)) (node (lf 120960239378628) (lf 892989) (lf 7896161310237346398232) (lf 1130534358420930582))))) (node (node (node (node (node (lf 286739) (lf 138001460477978) (lf 286739) (lf 286739)) (lf 5436465223) (lf 2056413) (lf 8265105198911463276568)) (node (node (lf 10268893321) (lf 118754235842572) (lf 10268893321) (lf 10268893321)) (lf 136904298930391) (lf 3490125) (lf 126455917625396)) (node (node (lf 4228259887) (lf 1071975465952804952) (lf 4228259887) (lf 4228259887)) (lf 1876069) (lf 85772107743256) (lf 7896161321232462676012)) (node (lf 16778772667) (lf 132507191877809) (lf 136353133035596) (lf 8265096210403906191418))) (node (node (node (lf 253969) (lf 138000520839210) (lf 253969) (lf 253969)) (lf 12396716473473078771728) (lf 3187075) (lf 131951865233436)) (node (node (lf 2080595991) (lf 8191093041535610290198) (lf 2080595991) (lf 2080595991)) (lf 6375956507) (lf 3318163) (lf 116561923440716)) (node (lf 3557187603) (lf 1108012517094375590) (lf 112160655638556) (lf 8412535051706494795828)) (node (lf 12819325111) (lf 2023635) (lf 136354877866086) (lf 9150666036628746534988))) (node (node (node (lf 46731190509573) (lf 1130512370872401982) (lf 46731190509573) (lf 46731190509573)) (lf 102762974726248130400632852) (lf 3326231) (lf 7822239228152575868956)) (node (node (lf 12081004709) (lf 999890383049900058) (lf 12081004709) (lf 12081004709)) (lf 15101305045) (lf 3506539) (lf 131956428636256)) (node (lf 134152566636692) (lf 1941613) (lf 1884262) (lf 8855392017465150701620)) (node (lf 1468220762757849154) (lf 2007221) (lf 117657945423896) (lf 16845283402))) (node (node (node (lf 10256777044239291965458) (lf 675614717875765256) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 1777753) (lf 3522869) (lf 8855446047466539712540)) (node (node (lf 26941055131661) (lf 8781505954281794551846) (lf 26941055131661) (lf 26941055131661)) (lf 15034212566) (lf 3506553) (lf 8264961094718503436332)) (node (lf 9076653868811560468630) (lf 1957999) (lf 123157382692916) (lf 8486340043499488362550)) (node (lf 630859) (lf 2039929) (lf 8412526029114077249560) (lf 138002668584972)))) (node (node (node (node (lf 1409392645) (lf 138003205521434) (lf 1409392645) (lf 1409392645)) (lf 6375989323) (lf 1153058959936815324) (lf 8855446045267516456984)) (node (node (lf 972861642219094152) (lf 675621314945531924) (lf 972861642219094152) (lf 972861642219094152)) (lf 15101272277) (lf 3391829) (lf 116560447045686)) (node (lf 7449468971) (lf 107598678076773038304034852) (lf 100065759117336) (lf 8486511174787770613804)) (node (lf 4094124061) (lf 1153054011597390000) (lf 131955623329876) (lf 8486457149184428113996))) (node (node (node (lf 3288473613) (lf 138002668585002) (lf 3288473613) (lf 3288473613)) (lf 16175079633) (lf 3482023) (lf 7822194192156302082076)) (node (node (lf 6375596055) (lf 792716004769005590) (lf 6375596055) (lf 6375596055)) (lf 1558296054108602394) (lf 3490145) (lf 123159530176596)) (node (lf 12282405043) (lf 66527500755045) (lf 125354795368476) (lf 8264979113515059462196)) (node (lf 17181425840) (lf 2056371) (lf 6641530511643681980440) (lf 8855446078252865290324))) (node (node (node (lf 117110136316053) (lf 1130525565012131902) (lf 117110136316053) (lf 117110136316053)) (lf 9003002017000365523092) (lf 3522845) (lf 8264979100320919928860)) (node (node (lf 125356406571173) (lf 108858631045146) (lf 125356406571173) (lf 125356406571173)) (lf 14832738461) (lf 3457393) (lf 6715425585324827770924)) (node (lf 4228309015) (lf 892973) (lf 102266124582956) (lf 8855401024664405458996)) (node (lf 15503909063) (lf 8121147479) (lf 131951596797976) (lf 1130500272620437512))) (node (node (node (lf 117659959230615) (lf 81368826675212) (lf 117659959230615) (lf 117659959230615)) (lf 66526963769431) (lf 3359035) (lf 102266124582956)) (node (node (lf 26941055082509) (lf 96764002959402) (lf 26941055082509) (lf 26941055082509)) (lf 12986944728738600517712) (lf 3391869) (lf 7527109346167288709164)) (node (lf 8120606745) (lf 909415) (lf 112162400469046) (lf 9150503894947532996662)) (node (lf 44535388921925) (lf 13872496543863466164312) (lf 7896026202248525037592) (lf 1130494776001740822)))) (node (node (node (node (lf 145136608681988) (lf 1130500274633703462) (lf 145136608681988) (lf 145136608681988)) (lf 7449862223) (lf 210014640652350) (lf 98966515908636)) (node (node (lf 1286173) (lf 6493992585651732906004) (lf 1286173) (lf 1286173)) (lf 136903762026649) (lf 3408215) (lf 131953610063926)) (node (lf 1450033) (lf 9003074083391570215076) (lf 123155503644696) (lf 9150611975841031946284)) (node (lf 1564735) (lf 811091) (lf 126458199326806) (lf 8412679180088710447180))) (node (node (node (lf 5436219409) (lf 138004682096682) (lf 5436219409) (lf 5436219409)) (lf 696403) (lf 3244301) (lf 6715425576528734748700)) (node (node (lf 1843357) (lf 999881586957172758) (lf 1843357) (lf 1843357)) (lf 761933) (lf 3424613) (lf 136353669906516)) (node (lf 3557187621) (lf 7449976907) (lf 1474612) (lf 7822338320538517733428)) (node (lf 55531042086981) (lf 9224480056518695862450) (lf 8264843990133075312664) (lf 9150593984532266614870))) (node (node (node (lf 116560313385109) (lf 1130534361642156102) (lf 116560313385109) (lf 116560313385109)) (lf 103367511432038939215151126) (lf 3195179) (lf 8265060165114212745244)) (node (node (lf 1491111) (lf 1071975465952673818) (lf 1491111) (lf 1491111)) (lf 6510338127) (lf 3424627) (lf 7896017206044386557996)) (node (lf 105015642841255) (lf 7315693613) (lf 126455380754476) (lf 8855446060660679245876)) (node (lf 13356277897) (lf 974903) (lf 7527046284777389129752) (lf 1130525561388253192))) (node (node (node (lf 1677910037) (lf 82470351585292) (lf 1677910037) (lf 1677910037)) (lf 53332287332377) (lf 3522875) (lf 123156845821996)) (node (node (lf 130304007577765) (lf 8781650082664010203198) (lf 130304007577765) (lf 130304007577765)) (lf 15101321425) (lf 3506557) (lf 9150422824656682041388)) (node (lf 34638710399003) (lf 1958118) (lf 112162668904506) (lf 8412679167994082541622)) (node (lf 44535388872717) (lf 140754200461528) (lf 7896125281440327368728) (lf 137998776221718)))) (node (node (node (node (lf 24740957888517) (lf 1130517866820010022) (lf 24740957888517) (lf 24740957888517)) (lf 62127843418129) (lf 2105593) (lf 116558702215196)) (node (node (lf 85837127663780156267462668) (lf 747680004065935382) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 16711884953) (lf 3391835) (lf 123157785346106)) (node (lf 16107577516) (lf 131407143297191) (lf 94568469331996) (lf 7527091336166825705524)) (node (lf 4228341791) (lf 2056437) (lf 136354475212896) (lf 9150593979034708475980))) (node (node (node (lf 46732801122323) (lf 1130517867491098672) (lf 46732801122323) (lf 46732801122323)) (lf 46734814781461) (lf 3293455) (lf 8486313007608072929308)) (node (node (lf 2886000675) (lf 972859989864153110) (lf 2886000675) (lf 2886000675)) (lf 6510321693) (lf 3359083) (lf 131955757547606)) (node (lf 3557072917) (lf 1630363545496207434) (lf 1736788) (lf 8855355988668131672116)) (node (lf 15369674949) (lf 958517) (lf 100065759117336) (lf 9150621011627589025888))) (node (node (node (lf 47832447000599) (lf 138004682096714) (lf 47832447000599) (lf 47832447000599)) (lf 8191327264458147414166) (lf 3211569) (lf 8265096193911231774748)) (node (node (lf 10994520702001000833058) (lf 999889283538567204) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 778327) (lf 3408249) (lf 9150395803058917769260)) (node (lf 1107989974220161190) (lf 16175177901) (lf 102266661453876) (lf 8855473082258443518004)) (node (lf 14564237449) (lf 16712130743) (lf 6862999526919656341528) (lf 137999715434508))) (node (node (node (lf 5972893719) (lf 4966400012) (lf 5972893719) (lf 5972893719)) (lf 14564384981) (lf 3162439) (lf 116560312827956)) (node (node (lf 15839109284) (lf 114356189265994) (lf 15839109284) (lf 15839109284)) (lf 827491) (lf 3408255) (lf 8412634126500250615852)) (node (lf 11584834534455804051482) (lf 62129722695761) (lf 116561923440716) (lf 8855446061760190873654)) (node (lf 129756332400836) (lf 761917) (lf 8265096191712208519192) (lf 137999849668634))))))
set_option maxRecDepth 524288 in
private def p15558 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xba412981c688a3000441b80a905ca0bac228842906ea20ac3fd837908c211fc24184e909b6122421e82270056041c413445185d202a422887eb0fca1fec0578259102a20c43f8882380fa000e0a980028ff720ac106882c8fd7041c08888168fcb02a4015843d09b6120c230882b05d2094c05480af102a043c3f8446185d2094c4ba882c88a30ba412980a907560e8c08b837506ee0c9c057882d102a209c3f88111040a043e01d815300cd0006000810f10ca217419e883288270cec48c43878356212a10bc7eb10a1043e00082a710be20b408782170156104c0158033107a06ac1c3441380020a9c42f882d021e0fe421e84db08a6209442481a90292255440e81ab00c10e1e2098848800300041fc853a800b00cc10680048237046c2288954842700ac21c84e90912088a06ac375070e20f420283f90fca03f4073854e802f082401a822705aa072a000c093002e03543fd83f912fe213c0d481490356210c419803300f6040c00084a708c20dd41bc811a81ab03541bb831b06ea0e1c4a882a7002e024c424883d006625a4214882d10a6040c109800481ab2544153801701260fe44ac884910b206a41048149035620f441681030025005e04983f912fa25fc42781a90292056c411801706ea0ddc1bc838706360354421401787f206a40a48861006a21744308205002e20ca4bfc17b106525f61fc82a712a2255c0d4814902b625f41ba837706f20e1c18d881d107a0356019810501a925f64a882a7012625f442c820907f2212442c8035035205240ad881d002f042c00b495182f62542069c31b01a525f6153882c92cb0c9c1bb485586ea10a441d838710a9209e4138387105d253e4a7882892b31fec15387f687170e2c086810f108e10a4428438b905220ac214838a92af213c153884892a320b41538832929f135441b481392ca204a412c41310bd13562098832871704341c54485887200aa23cc803017e034a22ac20f101510b62168113022a2062216c82502222142069c42d01a5035606a84510235111627884d5073900664a8801888530c7c1bb438b822a20da068c403080a0de41c5831f105620ec423810d0066046a003c14f1051000e00084a708aa0344003800312ad000621984450001085e10b894e801b003401589590851069605481a4889711ec24241a5834a025423c84a708950996015822704ca10e24bdc2b304720b54156447189e211c24bcc1ab100925de20084df09e213ba4bac1b1038d25ce1c38374893f13c424f44e189c613824b8c49b09621412247c4f1091d25be08d837906e110661ea82dd083125b620181ae92d704a40ce817e89f713f427d894292cb200c19e880a8faf1f5c3e5446b88061014491842b871e0dd2213c109005610f421584530872109c22e846b06da046a00bc02b002e2552033c02b12ca019a237c4fd08dd25a61fc83af0746058c0d44967903a0c74429443589d610d24b1c14912a924661ce84011232134a420c419106b100448c84fa8967242c25947df90aa02bc430401792c6114a002c02b087210f4213842b0862120c00280168fbb20d41f6883088d702fc06941c983620722057c25b05d101863f583f9015e209c3f08109005e06a40a4815b0fe21f743ef846b002600ac3e6843d08560bd422180608fbf082c10b882f124620ca3eec03b10050bd603a801a815f0bd43f5810f108a101420183f9035205240ad88410fba14d407187df015e0e343f3837d0fd3037435240af880a0eac1cf89230fd2085c05780130f92077418880ca802700cc03d802b087210f4213842b0862110c000c01300020182420c0e70a691f8e0118119086a117e275845e85eb1fac1fc87e3035205240ad89670fe6043c491883f0062082c402895f007600ac21e842b0886019c030825300fe0b8c17a884092cf210c4b388048113022400d4967854e20f24b2c44312c7136c21e496192c2204405787ec92c3029c05587fa800b00140e4495f900a029c3f9446b9006029c3f8444188d613a4220495180562544218495d814e01824adc08700351fae3f581ab108b101407e47eb906e14d40d5884501ce1faa4acc4eb0875255e0308013088213a421844c189fe10fe27884c0885b1154015842d087d255605f80d092a70464015845d12a313a421c494f841e217a267c383085f10bc267494d8796105c486c90d07dd252e1e281bb059609224a4c3c505020fd24a3c3c105260fc24a2c06902c5250e1e584189283012c49fc3c7025e051249ec3df126124ee1eb84189273123c27884aa926f0f1411d8283059a01341254935878a04c4027814492670f741448931883e125226bc4d7073912462718490925f0f041ed83f2893b13f424e449587820fc2246c48d09fa1252231c4e308c524b61ec827100be095a256c2ef09c2138c2564143878e050a228c45109d211720c4c3f9031124ae098814292530eec1878927880212dc27184f287ef107c1fb4225840a089214cc29907ed249623f826589d2122212fc265074e097a3ebc7d3054e1f5a491c2f705c92486167840e923f0adc0f3834d123b0aac48dc401093a246627e84ec922f0d340f38342922b137c25ac4f10969244e15b835901e6100422c84d109e9244615b81e7055d243e15982ac921b1374485c4fd09f5242615982d504720aaa1f7c3b907dd) (q (ReplayFast.packedGroup 6 0x100c1d6895b00361fc4046800710620fd4131816104aa1f743bd4013839e098a005c3d71231002615482a31231000e001896c800b021c03540038006001440980a91092004c41440058012201c0568067000a1fb2004c0a9014e00643fa8005815e0022001c003002e204c0028027075e0e8c0b38033029a002a019c17b07f215b2013c84900270cf410b400b829e1fba002c01710260ebc1d1800302ce001400087cd105220b440a87f1106e054c108802709aa0ba4129800b03b2004a013c8370f8a0eac1d183f910560cac038876702f205dc15482a308220cec19b8918802f0ebc1d1800302ce101c2028973004e201c40587ff002e1fb2013c003004e00241bb8033039e0ba2019c973075e0e8c0b38407080a08044ab83f902f615b42bb895903ce054c40e402792e60ebc1d18167080e1014414882d102a1fc400bc1530402079c2b74003802e000c0158087075e0e8c013402b80021f4c19e87da800700241bb80af0052073c001402980021f5a013c15f00d5000e0438002802f00144168017106e08440148027105900a6015894f1246004e009882e804f20dc108843d09b6120c4a780af05d220ac12981b100e2073200bc0010f9a021c0048377039e01b2009c0310fc10016002810d02162062002c03510510006002800107f206a40ad801312c2024c0d5846a8003005c00087ff100a00040098027005200141fc8093100606a40a4811b06f20dd2009c013000a0004401810312f1004e002803307f206a40ad81490002202c04987ed002e2014009820d00c100ce0318033000a00044bc406380c6001400087ff020a25e2031c00110161ffc031820f040a02544084063800200141fc802b087a200c26d845312c606a200bc1ab000b00044038093000200140308005002e1fac000880510121ffc019806305d2096c12c87ed101e02b441140638002200c05f88050066019c408845500c5001600b8001100a202c083807d06ee0c6c002892300cd0256491880c802f005c049c001102501c641b831d102900d60888814802f00044038973000220340008017006a01862148808806b25cc01a8377063601c40868001080e10141fc87ff1016080410281e70aee067c23c401792e600d41ba837906ee0c6c038810d0002081c0308067005610e421e84e909b612242418017102101c60008802806b00b401a87e680cf02c44084063805610e4274845d01a625ba030c2e905ca094c1758224803302a4055884e80070ebc1d1815f00e100060008003003200cc01a82210356025200cc0010032024c031846b00c1006600c80d100020b4c03380931246207c41f80d5014e21641088427105d024e00c800100060ce2033c0190002000c10b833908d5018e000800304420066068800105ca0ba4001806300ce085c105809300c220e40848018812706ac001800105d20b94068806300ce085c105838b0031019e1d183f9075a10a442381a902b60a1413140638432034400082e505d60ba41298003080610141fc810f042e082c0d981ab071a018c08980af00ce0df40e280930d4907161be820b04c9019e40b895f0fe600ec0a88066822708642018405071a0eac1d18113107506ce2168018821f043c000407d88061014215401981a200041748003108e02bc12c87f5109a029c03e8018821f0ba400481cf06ed03460008003021e071c06881b300c208820d9c46b000103460e3810f000600041138217042a06cc031848309b610f4015809312460e8c0e283ab0656100c202881f071a0c740684227838a0022110c9231095071e00082e505d60ba41298003044a085c1b78226821f000400183390006043c00082e904a60b9417582070362071c23f84e90912079c1104225840e0dd41bb83790636089219cc923070d06ce10a81c505d2094c19c81b103650ce610a8460844f08541b582258396249411341b392ce072a089c37d06560dbc366410f83562122068c3f906d61e2a031c1090226205a001c001000600b401a8062812b248c41f406392461f9a004c3ab07462592001c4510152000400482e900c6025442980af04b21fdc42d807d000610a442f820b1041000e3fb810d0006207204ac1e90011018e106820710410026228810d01520004015843d09b6110c0048095067a214c05787f705d200ec129825900c601f442d40958012114408680a9005610f426d8443087213a4244845d032e00041748253012a03443f2810f0016214c05787f681a30b94175837506ee06cc068409585d2094c42b809504b200ec031807d10c506ce08b885506ea0de4113410f80020b9417582e904a6114408680a9005610f426d8443087213a424482d30fca02fc0f3800b012a034c1b88379044a08bc06ac7df0ff1025642b80af0ff9002e054810e8013114408680a9005610f426d8483087613ac0bd800105a6035419e87c705d2094c0e384570892002400581b3012a037c15c81950672247206ac451021a02a4015843909d212240bd80010ff6217c1ba80d505ca0de442c82eb044d1fee228810d015200ac21e84db09061fec00044518002114440d820b0422208649188589037114408a80a9000200ac21e84db0906110c41687fb105602bc3f882e90076094c12c806300fa20c23fdc1b108c11f9640d80af0fde0ba401d825304b2018c03e882088c3) (ReplayFast.packedGroup 6 0x228c0a888c6805b040c178401f850e0fca006c0050a6a00b416b81290a4600342ba401d85920802006c09105720d3c0c683b902f2083c10a8221029a157404680dd10f2060c46488a1030203cc00e801f025a04ac0f481eb020e02b4006408d81220ae40c680c102860234090803d033203ac04f414d82de02e42874129800a14d401682d705d604a40c683b9057202441a78179044205fc0a6814f01ae227a175c52d02da02e428342db9216105a16bc0b3016e01de03b85748237046c157c1c7048901de0b68516805b14d40168076844b079c4844077800a01dc28e80b302da142203bc2eb031a0ee41a78523055e11742b882bb02ce071c10580770166143a03bc2bb05e60b5c167856f046e089412281f703de01dc43a42d78576029401e8224855f0b3405280b300a20276287816f0ab900b629a818d07720afc01682af069e15c40bc8153041e1274048897b0ae608ec04e82d7012e0bac05d42d784760a0c43d8021129615ba04ec2bf04ce252c2b7802101390abe29a8129057e06341a780dd01220662016c535000a00b2045c3cb07dd00b615f8275031a0ee41a78179044214e415f82eb077204a404b818d01ba00b40c1814f10e622ac04c888b011602ea100c35d04010a360cf846482fb04740be427d858e09f41b8422d8a6e030c2a24201845a0802144c2ff04a1092e0d48002844b09dc109c237048d084610882130a1a01242894213808601042b142118a0e1484022852883e70b0c1ec805f04da010c12b848d048d0016002806b00e60a342a5419b828e10bc1c0419983062004144417d86be03f20bdc4cf028d05c60a3819f04b1001629d8005033a14e20aac1b10681001622d80050a39042e41a8416805b06340be4005800a14ec0d4802c808f0d3c2a6403586920d3c2ac402d8562102c00a818f077206bc01a808d0182011c01680cb023a051c0cf854505fe036e128805d86661522016c02d018a14d41dc817c808f00b41dc804702fa14d2023c0c5023a0d2c1a485a0805b048409481250126157200ac53902d614da002c06b000a0a2c039400580d602e4039803506e2116c29d806b00ea001428e809100ba15c422e889110f621a40248047005a05c400a817b0865017628e854307a204a404882b9031e001403983710772017406d817f08e611d411084e1049606cc0ec820b02f2055404e853f046e09d415782ad119621a41f782f303e60b6c16b810b005a0dfc10940db800a01cc1b8806b00ea06640cd80db04ea14fa06dc89111a221ec434814d001e00b400a88c50862036c108822511ae083418f88cc88bf0b64156445d8ae209d42ba445b816601aa22cc24f0a010c7618e814487eb0fd4122431787720c5a146c3dd051a24c20bec34f01ba054c237817c88af242413782d5062511561e9841688a713ec26e445185fe0992227c383023310bc27241038416059a06fc3e3076d006608181190032037a226c19700f911260ec8505094606c41b5833f07261052221c0a3081d10f60d3843b826601f221cc90b0829043614f810c885b0bf4128442b846a09a4123442985e2082c282404b8096024a213c04f01250c3e163830e88230f7c20e8086880f0dac20b44038762034a200c24909850fde20e840e87eb071c0b343f387ba12521f8c2d9073f0acc178439d826206221c5c48f096a09641cb8244870f04c40494343869e054c0c3834286fb06fc05542f9884a0be21a2c14703620d121b8c23b01a90ce614780a6866f0f1c207432b87ca01a41458260863b124412342af856a0aba18cc28f05f10c5e4bb83ee862b04c403e4313893e12ac178431185fe0d12187c425081d0abe11b82ae842308441124305860a0eda186c2cd081d0c2e25082aa861304bc0a142a3835a103a14cc27f0476252a144c46f02a50416117838e80230414017801101de1f8a0b2c06d07ca057a0aec15d07520592142c3c1053109961dd830c82830efc0a04247877a091a122c3bd0489096e1dd830e84b30eec184425187760c2a015c3c10055093e27184d6849b138c24c424b89c611a2124c4e3096d056e278815a844f136c25e422589d21212110c47d08ed085e23e8466842b11f422d420f88fa113a105c4b1095d076625884a4839b12c424d41c78962124a0e2c4b1090d06ce258844c83631344262419f89a212e2089c4fd0225061e27e84be830b11ec245417b894e11b20bcc4f90801059e27b840082b713bc200415389da10020a3c4f5080105162798400823713641ce411389a60e7201dc03b12b904461ed8946821f0f744a4410d87820fda084c3c3062503561e2824a81a70f0c18840d187860c6205fc3c3062902be1e1831681570f1412840a9878a0932053c3c5049102561e2824e81270f1c0a2408d878e051a043c3c107e5020e1fc818680fb0fe40c24071878e24aa000c0010f9d019e00087cc80c700043e4406180021f6201ac08300d500ce268845880570a241ee83f0804f10940d7401988be115a00bc1ab0005001e11581fa8007001c001800100321f2a003c0070006000400c87d0800f25b40018007002e006401540178006000400c87cc800f000c000800700321f4a003c003000e005c00cc3af0746035c4ad8160802f05ec00089730faa101c20283f90f9208040f88576800f000c00087cd085220ac1cf83af0746))) (q (ReplayFast.packedGroup 6 0x1e5416f83d504721054280843d0eda048c127830102061e6a246c79d0f82079c15b828102a61ed424e848c8cab0b34101464f89ae034a2aec5770bfa06fc2ae45fd86920d3c388455d8aba06440b5843d0dcd17ce11980a68abb15dc1df85bf02d617cc0a381530362242c21e876d03ce15722f9c43d0aa516fe166836104050a0611d8281014d16861b68331070115de16683c306b6094a242c361090915d61e18361098512ee16c81810e0612ec38c457382d61baa2b8c2b302a6127416c812d072a13cc420456f85ba09bc153456d8e160fce11c82df07e60aaa2aec52b0efd154e15b876c8a5713cc295448d84721232295c36b067e0e4c20b452389420934496443982a60f4c1b682dd087113be0c880c309dd147606186768a270adc159879e8733118c1cc81408a1f0b64275450d85661eea285c2df05b21eda27ec2b70e7513ee15982b90c7913e60b785f289ef0f141ae82cb04a513d648a83ee89e7065c04144ef828a09962318249028213bc13244f186b605321dbc3e1076d13be0da803d012913b6276865b057a19a2276c2c5057e1e7a269c4bf0f7d0a761af829c89830acc15c865e89770d3425d44ad895a022a0a5c26f029512ee25f84c109d50abe1ab815a84af0abc25d414b85aa2424250824d049e052c12b44ab82da179a177c3cb08da0b6413a81d9093e1414255841509a60bba261c3f9124107e611b83bd06020dbc1e984bf03f2130c27f824f08fe105a0fcc301046e0ef40fc844489d70dbc1e9841487eb08dc1fa44e982d61b9a271c1b70715136e11b82ff07960ef423682d9094207641278505024211344a142eb83220baa196c2b5077a11b4196891a88ff065c23f44c788da1c4a175c0c3094507e60908188838b092421640f1836e0b0426184c70492071417580f103f1136615d864a89af0ecc0c4414f829e095a1fac3bd07e913561f081cf04b9134e10c83670711002e091800a818b0ea406241e1836e0d341de8167028a07840e2824903f203ac17544d1828e06c425f44cf82d61b8a262c3bd0186128c0a0839b07da091a258c34b096112fe180836f067d12f61a7834d0da512e60ca866a896f092417544b1869e0d3437f44af895e12c432a82bd0cbd12c615f82c50f1912be16082bb0586195a146c28d0281129e1f08320894b09ac33244a385fe0d2c24dc92704a107ae17f834b03d512660b58618892705ac34b448d85be0aaa245c3d505be2102188c34b0621097e034825e89131d840c08758865b08dc13a846d065a12820f1c33103c5121e1d883a504b912160de814c862709d416c831308d9120e1998382820f00dc0838952865b124409e824682e30bf4196835102e111fe090807c88fb10fc23dc4cb070111e61e9836d082911de3a381810e8911d60c9862288e70dac1b787bc881f0dac207446d846e04b2235c36f12990fde1e083f68863108c218438d86d60e32234c1c709ce022a233c36b129911961dc83bd0e9111561b68454853b047414e44618316064c327445d82d61df222dc26712611146320818f0e6511262008250886b137c1f7443382d605bc2df4431823a06ba215c26f0bf907861a581e0881f0dbc3af41e185fe0d120e8c1d103c1102e13a82690ea10bae1a582ea83030dac0c043f386921122082c42102090ce6163833887bf0d2c228424b87f2092a1eec3b503110e3619982a681eb030c07a437f87aa10521b9c27f014d0ca605383a70929097e145825e864b0d4412c431f876a058a175c1b708a10b861a4834d06961e8216bc3e306060c82087c35104b6043c1c142a78796243420a42a3857609d418b429d88460e320d4c189035109b6136827104e61ec2148c35504b1091615a82370489008e21a802284270ad4109428785fe0d2c128428586060422129c42303d108fe19483a5064908861e5841483e70aec0f9420f87be0312100c36301a107ce11a81f3091a24b20f9c045085507ae0a381b1067d07a61fc840e83c70f341f7419983a2078a0c1c2ff04b106061a482d903020e5c1ca833f098210520c0c2d9069211240964151872e08fc132414d8606034a096c2b305b20aaa095c36501f9007e006817d0a92007c06b800d02fa001429c854706e60da4460815111d5043e12484cc803f00340be810f003e03142a481290a95007e006817d0a92043c00f81298662151a00fc10f0a7600142a585390a8e107c1ee854103520ddc0ce836d050a22cc00f8542821f00340be810f07b61524094854a821f00340be8549001a043c094c3330a8a02b400a410f818a152a081c3db018b107c04340ad86c6031407f408d883e0a5c24a400d801a14ea00fc25305ba0b9c0a788f6801b001429c808d084a02dc006801f01ae02b42a9810f02061252087c51f05220a7402a85510a1608d4021805f03e62224153888c820700141ed855706ee06a41b7819d1166054447340ad81ae001406e81a9033a238c0a888a8801b00342a5408d801a152c20f802b0119027e05182a2811b14e404f80ad011a040c2a985930b1206341a7810f04ee02cc28a410f85760ef40164103883e0b3408780a50166014428a81690ac9023604f841f011a00ac295408d815a107c06b8539000a00ac170808c815b107c04f808707ba0b642c9409f85be14e412980d7000a06a4173819d11620544472408d8122) (q (ReplayFast.packedGroup 6 0xe7412680b305fe10f4037841d032210a409c867505b20fec1ea8239088a16ec3368497125910a616c84290df6079c06488de88530b6406488a711be079c371805f0bad107621e806f05b20a5e33e82970a2509361ce82e3005602cc1fc82cf05de10f4037824c883711640d8424d883604ec126836b0d11093619682d907fa105427f8501087e093413080e90dae1b3c22b85d288370b6421e841b0322032445386750b76017c336441b85b210f406488a7052f16f433c805f0d01023604683a7052d106616782ee80130acc0a9849d02b613fc1ea841912f611fc00440ed877a03b220bc2b30776056c27f83f785b215ca1fac0c1028503b616c82b302b613fc20d40e585fe0e0c07280ed089209821f9c349069e0d2c38a43c987aa0f5c3bb432d87aa0f5c3914297809a0a5c06a42ef86ba0fda130c2ff068107ce493818282ab051c17f8154830312dc0a2411187760baa086c3bb094502561728260810f1c943a585e500be0b7c45b403f84f21722015c02b07ce00fa015c09500561b2420f85748057025436481f3073a107c015808707e5025604a8361037a0b3c1014095812a00fe1ce803e812b07cc04a841f021a00ac1ce8111010e0bba088c2d9087a08dc0c08087022106060c081e70e3e178439c81b112e224b2088c5e90e9e1ca42918110862b046404541f985b208dc15d813104ea07e428089430627065c18a41f9892207e20fdc1b503f507e60fc824685df1cdc0f3847684bb127415641f9807a024a0f9c25d032207cc04a8135007e107c10781f90056043417785d90dca1c1c16c81e70472148c48442ef83ce08dc10782d9030211b4250824d010e1bac2ee892d0e1909760f9813503f20efc1a685fc83e7025409a803f083e15d432a81f9083e15d4107802b04ba064437c86e30df60b640f9810d0bad097620f8575010e0a0410783bf02a6242c08182ef04ba1da416c81b084bb0a041df815312160bbc1b583bf02a6242c16c825d07921052177c50f0f4909761df82d904ba102424a82670059097612e864e83f300fc20f85750baa025417781910dfa1c2420f81e703f224bc38742ef807e107c2ba85d5077e0c4c0ad815309fe061c1778657007e107c2ba82ef06d60efc2ea831302b613fc21e876d07ae13cc20b42ef877e00fc20f85750baa0c4c0a98187010e24bc1774313812a00fc20f85750ca90bbe2ea879d0f7a079c25f4087883a06241d4808684bb06d422d83f483630dac1eb8414807f00fc0d8856a84430c0c25341b189ae00fc04a86830caa06c412e822103ce0c4a110c2750e7e0b641b58429044109761ad84230cfa079c17741b1812a158a01fc4d7007e06c40c8855a83b3073c0f241b1812a195419684cf04ce08dc1df81b102a6242c0b381d909e2025432a81b102a6061c3cf81e7123e134c169825d0a15133e19680950caa0efc0d8816707ea06d40a981871216076426784f188be0624099870303ce11b2267c79f03ce195c26984f10f810cb604a83bf036219943d8403f89ae1c643af803f07fa10f426781e7065900fe3af80950caa00fa0d2c303017d00fe04b8175087a1c0413a8237077e059c0a9816b038e0764485824708be0f2c16c803f1082105408ac1150349129e0e784a684bb073c1f083dd04b91d7e21e855c8ea30d6c142474986b6034238cc7490e32025432d81e7077e15c40c885508e931c6404a83bf0caa1be40c8865b02a6242c1e582d9082a13ac1b5878f0f221d1e1ad80c705091c6604a86ae8cab0ad432a44cf8322133a381c3bf0ede15c41eb82d90246002419d84148e0305ac37fc34d069e1b8a332c5fd0f25196e1a6834f0df1195615982b70f19037e1e1830301bd117e11b845e8bab0d341a786fc89af135c1b081bd018e02ba2bbc16b0d1d15760b5869089fb08dc3d8448982d6175204ac1bf0129115e11c892c86530c041b4834085270f441e78722844b01440494095812a0b341498329014e10242014095859a0dfc04a41118e9e089439f4095822215742bb809500a20fcc244845707b619f222bc2b30e9e1cfc0f3845687e71d2c39d84fd0eae079c1f945fd83ce15c22f1c5bf0bca09cc3a545bf84f609bc2f14095859a0f7404a44898e82079c244457786c2193a2aec35b0c9d144e0f388b68977054c24e8910891b0dac110437384760b341b943db83ce0602194c29306510dfe11d837285030d341a783490e0504460df855d022200d416683f906fe144c0d8c34d069e1c12088c55d03620efc16682d90aee12340c885bf02220dac0c081e70e0a0a0421e86fb0dc60f5411c8123082a13fc2808445049a0c0449687010bae0f6c04641118e061c6c0f3841f022212ea246c57705b20acc1df8153121616fc2b884eb03ce12342b9c36b083713cc20d448d8f4e12343d2455d836215dc2ae8347059a080c1a785fc8abb06c42bb85bf0aba064432a855d032210f42b945fd8bfa19560c081e70ada05bc2eb45fd8e06079c0a684ba8adb0b3402682950155157616c82b3077e054c48582210ae20dac0f386ac8a270d6c32a448d87b60534204808686ff0d6c1fb41b1837e15742bb82cd0b7e06c41ff81910e221c4c37e828103ce15b20d8c5fd077e0b34246836b0a26051c0a981b11216195c3cf82810f2a0b7c1bf465783ce14aa289c36b077e0b3415b85130502) (ReplayFast.packedGroup 6 0x1e8c27f84f703621f0a016c13103c1002e016818902420ed400582cd01d2099c06a80a7007a06d4043814f0aa903a604380e900160b340168189026604841da84e905fe0d2c061822702d6154c1e584f701e20ccc3bf40e9801200b42cf400b810e002c012802d031204cc09080e9027205ac3b882410486053a074c189010e0094016813309d1021e01681148017009401681890266048400584e9010e05ac15a8770810f0bfc1a583bb018606440b582eb02ce051c0a981450ee20fa40e3819f0226118c0a884c48017009417f802d031204cc09883a102420eec36c87250e8a0f4415a823701ca046c07481b700161cea016c189026604841da8225005a021c0a08122829f030c0c8828d07bd050610b89370371048e0438225031204cc09182750aed048e04381cd0449021e0168087044a062409981310cf224dc0bc4087816608940c481330262021c367816d0ba5021e1128189026204cc15983a101ca05e4390872909b6079c0a0406f84ea19fa016c06f03120894099812707760acc17583ed005901be0c4813105b2021c099822505c606041c6823309ee02cc0378296810f0624112813302620e84090800902460b640a7838d010e002c36e414f85b20acc0728087001608ca043c293010e1c8438f81e709b5021e17f83bb010e08dc26d844503ce125c27f814f0e7108ce39480b30295053e0a7893a844f0eec2774225844a00940c48121076a00242ad8217859a0bfc1a583bb042d08960c48131001215aa10bc0c3032209941598144842b0adc25d400786ba06ec00341eb889a122a0f4c1b50be50786112802482730eec09c41cd805a05ac21e866c805b0acc1a582d90776064401641b982de1222072c36b01c9060605985be82f305b42de414b82da17a2043c7430e6e08e4043414180161c7a09cc3ed05d5049e0b5866c824709bc205874280fb089401281f900f903d61a3825307e503b61a580f080fb009421e804b005f1a3c0b685c4804b002401580250f761c5c3d982bb069e0ef40178121026204cc3ae878303220f5c11b8571082603b2017c02b001200943d983bd0e2e0d3c3dd82bb046e00bc3ae8191028a15c4076833b00fa10f43c1402f85b20aec025843d0c26052c3c1402580120094389839d0eb2064417f834b02720eec15a84fd028a01f421e8780804b0e7400481390776009436f82ff005e0e8409986ed046e01f42508501098e0fdc0f3871b00161c12017c009046e0b64017407d82460f5c127402f887a01f4376819702460f5c22c893a804b04e41ce818902660e84090834b005e030c1dd82bb0322051c0cf8179042e05040a8809705fe049c48c83d3004a15c419e80ec805f0aec00483bb0e560bfc1eb823705b2093c250850105560fdc0f3876100161d02012c0c307760aec0c88147033e0f7c0dc8153030e05e410a82eb05fe0d0407a80f306d600bc0128437044e0cd20b4c3e51289052e13b814b09520bc20a5c2d912160c4c49d413980121ada005c423001504b60b5874c81d31dfc0b5875681cb0ccc1ab83bb01ca056c0a984a30996061c1c180e304c1039607284cb096a10fc14480e904c1049e1dd818081e30fbc48a8288811b09e41358606810f079c0a5400b86ba130a004c00b001200ac361405f85b61322005c93305fe0d2c1dd8009087a0b8c005839d00be021c38587750e961e5406183d702460adc0f381451232078411987a9059a0992043c2ff06960eec1ea823905be247c39d876d0246246432a808d02d217e202fc05f0e1606443a5405f887a0bfc1dd823905be03c439d805f03ce0234037808681e308e41ff81910dfa1b9c0f3832d0615017e1ff834b0db21cec3a281e7036e0aac07884a10622092407483de801710f417f83bb00120fe416782ef073a002c09686d88017002421e82cf07f20bbc1ce81cd02ea025c00582b500be1dd43a587a9011a05a4303405f801210f416783f905de0e7417f81cd02ea025c00582b505c60eec01583d504720b7c09380c302720234037805f082a1404196869080bf0dac3bf805f0c1d04e63d781390ee1049e0048115873a1a0a005c2ff06960eec0a9890b00161dd43a587b507ae048c1b581b112320a940f5400b82a6127448583d504720b7c2458919001610541568127024604520e6c2ff07761a0c0c8812d8e161b9c096871082730cb428081b0825b0f5411c82df0499002e39281b10ead002649983f9005610f409c800b073a04b41e483c1083e07341df82d9056600220e6c347098612c2004c3f90ae2056c2fe84ff082a0dac19d80090f2e10643dc412d85b202cc0e6400b827204b4159800a80bf017c06488a680170eec1e0841f00160b340f48347011a10f41fc82ff082e17f42b8800907b210642fb81690ed50f6630481690ef1002e1dd83f906960bfc0ad84ff0016106416c85fd0ae213ac00481030f31002e1dd834b05fe10f420b857100121eac3bc823700150236166808c865b048c1ec824e825b04e4015839d05b20fe4159812d083212c41dd82ff0bfa15c40048738825b10f419683bb07e6056c0a984ff093a10541dd82ff06d61d3c11c800902590936091841a827324cc0158139073a0b64059843d07f207340c886e902d2176a0e6c74d0e4e179c11c892d092e073424f8505025a06c40f3875b08321cf209cc02b05c6)))) (q (q (ReplayFast.packedGroup 6 0xa62ec85ad0092174a006c0cd01fd000e02e802900b20d6c00181a9077205f404f800d01460f244a0804f073e00cc2ab851f0a9e15440398091046e0d3410a4033805205f402c835b013e003400180a312820f240278389073e00f40d483b90a7e0d3c11b8032814700a40be805900ba031c3a8854680bb00a402c835b02fa017404fc39d05d6062202ec00300b206a4014817d013e14d4115853d03ce0d34180805d07720d1429d409f8a6a063404f853a80c708ec1db405980b214d400180290352151402e805906960ee403181350186064406782ff014610f429d812501ba236446182a907d22462051c16b0a71018e189853680bb0ad4159838d00ba001c05a833a80bb0e2c051405180a20f6202cc17d005300a402e403387da0c72014c003023600a401981ed0252079c02c82d5016614c202cc5590b1e0e74031856900b214c401082f0825300cc15b8029006a06a41dc81e70252056c0a984ff030e051c01a852a828f06a4014803500660adc1dc812902a6061c29d811f028e037429a414783ce245c1bd88ec825300a4001809f01fa02cc1cf40fd866a157c0c6854c813f0e741188063816a0022019c0330b0a12140944033805200d408d81a90662027c07e853d0066018c0c483b302b1018e242857a806706a40a680c10772063406e8153028e061c019806306f60d0417d8159837a0aba0a6c1bd04a503f615882ef0145027e0d483310aae01ce242867080530d8c08d8003025200a40a681d503a2027c06b402986c603f40a680ad078601cc014809f86ea0b5a014c3c3015a0d8c07e814d00e6075c0e7823d04060ba4014809f02b2037a101c3e306060dd419140738496035c0e881d7039e01cc04f41d186ea08fa04fc08f013e0162094c1a90252152208dc00307820d841b18203052a06fc0e883d5029a0ecc0c4811b003d0d861e083df0352031c1b0812887bf0f040e08003035215a40df856d0a620b5421e849287830f0400143d9859a02921e0c04f07910e7e1ce839f0a4a0c660c6851e86270c6418983c084630f640c9823087b312e429043d787ae09ac13a859287af1624137858a87ab093c05f42f3843a0bca1d0c23504d6091a1b0c1bf03490b562ac82d5074216120e0c36103810f2649f83188783032c184434581ba0d121d0c02103ce21fa115c22b06210e7e1ce8195031e0c4c2a7438d85720e2415b80070a4d0e261c482c3058a0afc2bf838b803a162a1c4c52905820aec293801d0a5908c60c8851e840706fc201833883a306fc0e08231029a07420e0c2cb0382080a1bfc1bf06fd0d0e163828f06f90cee15b82b30b010cd60c581910a9d006601b80188007000c0d4853702de1422196c34f069a19c2051c2b5056e15fa001c31906120c4c0658319127e028c189830901820e74196801b08460d6c19b800303560002051c0a301760b1c02a432d83520ee42a4853b0a6a0374094818d090a14f40f38913056e0dec1a14319873a0034189c17d015a01762a2805d03510c460de8164861b102407f430b81d6039c44b42f1809221ba16ec365124106a6041854a820703f41b180cd01f103162cb82dd0b39020e10780830206007a041c20f010603140d442ef86c206f410142eb818e0ecc08442db873a0032111c5a50b3a0f6c2c14031806207c411142d58fd21562157c36101a50ab61a682c502b50aae27a8168854b198c15d8668853f065415f815a80cb0d442414039807201920e2c51d0d8504f609e813f038a05120f9c34b03e50a5e13a82790c1d0a4e20384b3050d0a3608b819e85130f141864063831a018a132c38b086909861b1810884bb08ec1f2806904c5094e1b080d081570b2c05540bd877a0b0c0ad4019817a038c00c424f819a031c1b180d2849b0b541cf424382de1b4a120c2c7045e108418c4233846a09ac2348246844f04bc08d420987760c5c1c9849a83c3014449f402586d6009414341c7880e041e0cb81c6816308240588106833f0bfc0cf81e104a1089623e833e82ab0eec0aa421786920d34356420d81f214d20ffc20d12e907f615e815a83d7249c14841e1818203ea0e6c29f1279071e08b81ae837324fc06640878696021a0c1c34b04c1001e165800683030ad426041698696060a0b2c1ff081a07f20aec3bb055d05461bb8388829f114c04540f38b8a05bc33f406785b224ea031c0dd01e50006000806700c505061ad810880cf14d40738066827306440c586f082670474080412d87960c5a091c3bf08c9046e06c8168822b05940ae40f580d20572074c2750ec501ae0358262810f0bfc19f407d82d61b4a025c68f02d619fa016c36b089e022a015c0570149009625a847a801709740a94009801600ac01280090f7600b4098813308ba1d4a016c00b004a00ac00487bb005a1d4c0b5843d0ef900b60058025005600243dd843d00961df40b6860c804b00ac01681330262009400580b301d100b6159843d00fa00ac01680250016021c49b80e8810f01f4015802d078a0b3407a802500160ee408a81eb023602cc043411b8dd206443934115825a1dda016c43d004a002c015802d01e31a4c0b5868481d3021c27c8726810f05ac255402d8056002c012804b005a05b40fc8600805b07e43b940258056002c0048717005a1d740c883bf069e00940c481330f06143416c85fd02b6) (q (ReplayFast.packedGroup 6 0x5b4346408188ce173a03fc1af010201fc43343198b92170c1ed85ce8017063c00542c3867a241a02fc36b00bd07ee16c82df0f6904961618349024905a625a81fb02d10ae615c852e86270ae43114125824a0c5a12cc3cf04de0c5a0f4c2b90c95060e141823b0305048617f84b5088a0a1c09083f482270bfc12c81e902250bee0ce846685eb0d3c1a685d680eb0d9c0db807485e70afc16185fe80c70c0c03142f1831a0a8a177c3cd05450bb61a4836b005a119c24680b10701051e1b4814685830b0c16041f5877e07d2054c275015108160c68204827b0efc09e412587220492112c349044900961a8802483af075c13a826f0cb90b5606080ec856b0ad415c8646838f0dac26584ff038e0e0a14bc27b0bdd080e1018296811300240448733031a1b7211cc69702da173a005c23905be002a160c2c10b65095e12b8629031a18e2037c06f0d05095612a82d484430dd4110417982f218aa175c2eb02d61a22175c4930e5106e60c781b885af064c32642d58f220b1433042b1837e1d22156c5cb02da1a4a152c619032a19b214bc61b032a19ba0e7c1cf031a062c36741cf8dc2064438e406b87c2073c13f823b00d50a46059809c851b0a343b682c10ee10a3615e82bb0ed1093e1278771057e191a136c2b10d560afc30e426380aa024a12fc2790cbd095e0ca818f0da102fe15a80be824f049c33541c5839e07120bcc191032a18da0a5c17902d6052a0bcc72902de17d204ec09d02d605e20e5c2c30395095616182c10cb1093e16184d8840f1b6436880670c5108160ca81910c71080e0c7831883ff098c1a982a48387070c31d82bf0e8907d60c982ac83e31b6c0c681950e62002431f41ef8322062c0c986f3001218c20b1c2970f5e09ec30140898322062c04480090de9003e00782d502c5034613582790b8d02fe35382c50c3d029e05f80d10762029a0f5c68902de173a0f2c16f0cf900fe13a803e83bf1e14137878683bb175413a865a83af129432f41d1869a079c26841cb832601240e841c984f609bc2e340e387ce038c2e54001802e00020e2c01b03c9070e161826c82ff073c172825e814f1034053409186d6051a033c18f033a019c16c809102fe13fa0dec19502b9067e1a5819e8373024415c81b882370dac08d41b982a611bc4b541af90da01ec45f418986ca046a0c2c0e7042505c619983ff036e05841c9839504ae0c92054c2c1036e02a41c9839504ae0a420b0c1af0869055e1b280fe823710bc1a8828d070501d60f3807481cf00f41c340e38d9605bc34240d5846a0742069c18f001502d61ae80b481530d54101409986aa0bf40f5408f86920da41c0408d877605c2044c63303261b72043c18d031e18d2042c3cd07a21a52002c295084e0ecc1d483b5009e24fc49a80a9000a035c00f808f03ae0c9a03cc1ef070101d60b48401010d00e60e28682806f0b640fa4031858a0432011c0e30119003e007801b0062021406c8023012604bc06b403181b2003c01180370062035a01bc00f0046035c0ab8089012500c61f1812f02c1008e0668303049d003e00181dd0062003c4ad88ba801f036418d807503ae02240188039040e256c44788b9115e22b44528877039200dc00780e70132008c240407583be00c403a80d70112006c0dc81bf037a03640e681d7017206ac4ad811b10ee22e40c481f107ae161a03ac95b117d00e64ad88b48063035c04481df03ae07740a480311136241447d807904aa00e4223844b03fe23fa018c0d903be0c6c0188075088e112c06a4075829202240ef80d3003601d4449803904aa2352069c2f5007500c606981490112077c0eb88fd113201e4467803b088e061447c820511f20dd444283790061035610381ca81a70f8c04481df03ae0b5c0698321019610341b283b101aa070a0e5c1cb0392095448142d5810a01b2069c1b905ae0c0c0eb80d2856f063c0c5864285630af4162862284ef09dc32c82bf0f3907d616f874a83df07d40f7833e817b062c316409b813602f2157c6910d3209d434741f3877607ca0bfc471093e05fc1cd890e855308741c242a5869a1e42125c1cf04950a2e1a4834d0e7d004e034801284ef0af4162866684db0aec31e426586a21cfa131c3490f210976228818b03261942129c4610c7a11840c7872e835f0d540d7401387c2004a031c3c500c50006422800084970a0c12e413386be04ca11fc2b508bd08561d3831e84070af40db827504c90136166804d052a0df20f6c2bd05e507561af80cd0265051e1a9814683a30ef418e400b8572024400541af8582138a016c349005906a6061842c83130f84131405f80be0e020c1c2cb014d056613a867282ab0bb423c40f581b203d20a6c195031e1bda077c36b0305037606e80ee80270a2c0094147843a0e0209ac34b02a904961ca82c30639038e136812504f209ec3d4407380e6220c43e80e3110104a620481ae824b09b43db826d04ee1eb2046c08d0c221814134860a811b049404685fe824b09d4215411b874e0ed40b040ef86920ca2055c1bb0155033e1b180ae816b108c19b40a3831a1cba04fc2a505860afc3d8407380e623bc07588dc80e703bc07388da80bb000c43840598b6a16dc13a85b8808b015449f40438bb601061ac85fa80670d542eb4029805200cc31780450c5100ce02080430da9) (ReplayFast.packedGroup 6 0xecc1ba80d7064501e602d801f80e2007a039c6190043030c010887c80bf04cc16d805b8172027202cc35706aa01f4106404d865e04f2011c02306aa0d5c12140438b5e063c2ef404186aa0992019c1930316186a015c36b00f1009e1dc816b053e19aa011c043008200ca008c3cf079a165a004c335004e00240d28285081a06fc059802a801303fc01380b7001206fc1b9804d0392002401380b705620cd4001833b00e5002607f800903560042004c011022e0164013805f066a000c0928281016e002432a807301fa057a008c027016e016404b800307ce016c150802301b223d447488e10022221a02dc027016e016419a800300b6195401f807385020ee4045808912ed016e1ad842302821d241c781db03a6248c24340598166009e01381ab00e5009e02c81bf004e099c053402780060cd402d8059037e0ac401383e70116137c02f8085022e0534100808e810b017c21e80590562009c19a80fb077209b4014405b80b206fc14a80a680b30164142830304c21d4408f812880b3009c02d80af07ce0164257805f066a000c0428163019e10f40a380dd022e057c0c781e281bb04a408040cf895e0ee40ee834508760372057c05f004e016c07a83d6811f10f40474085824a017a02dc05f004e12bc19a8003010a0c0c1428261068e10ec02d4085804e017c09284af066a000c1dc8085022e10f41e583ef09be085c075815a810b009c02f8125095e0cd400183b9025202141e583ef09be0404014c281017a056a013c335015e00a40d580fb066a017c0138029017205440d38197017a0a041dc80bf07d603cc0ad827909fe101c2e74029820a06fc15883390762033c08f8029020b04e4082830304c21d4408f4105820a04e609c80ff86c603fa0afc0f304f204642e7414783fe09e41a485ce82730cd402f802702a202e421e834505020ee405f80dd81e6054c13c818701b9009e19a8027015f0d0c05c8052805306fc19c83b1025202ba013c029066a009c08e81170006021410b80a301d700b412e4085887a017a014c335000600a414d80eb0e9206d404240eb804e017c19a8003022e03ac14083cb087a02f418b412582820ecc1d280d902bd00a619a8003017200a2082c1290509009e01380fb86c603ea013c10500be0cd40018281004e069c05e80a282330dac0bd4089862a0222075c02d04a9023e047805b817a04b2014c05b11e62384443889d01d600a205ec257040a064c05e40a3817e04b204ac23b05060f940348094811f12f40b782f4811300240478088807f00fc079408581e6022c26f848f0489017e02f8085066a051c0518125009a10ca02fc05f07ce051c15780a3866a04e4099814700be1a44175868d0006046202fc139010a0cd400183d102d6051c099828b039e028c17586830cfa19ec10e819d00bd073e0a3816b066a01bc19a814702d604e409983d100060fbc273820b05d61a0c0f6867c8273021419a800307ce051c0f781f1059a0ac409c837f009a09c209cc009039e1bfc09c816f03fa04b415e80b30bd907f605985f0827304e439441f1828e07bc1f382af028e0214004833503de073c14686ff060107be0428147066a000c0b581ef024a00240b584bd07a20ee41f784df06b203f40fe867c83df0cd40a38085001205ac25e83d100060646341867f01fa0a8a0a3c0b7010904e6092813881470d8c1fc80a282730bb438f40a3861a0a22047c08f0316064409c81ef028e1bba047c08f0146051c0f84125859a0dfc02685e281471b4c0c6872c811f028c36c4085811e0894347808f044a0cd400183e7010a0bac04e86190cf2064c024812501720aba176c35902330f2c1f7811901210216112833500061d4430c868d0cf202140c9834d06a50896047833500060f440b6816b0b7a185c33f822505d60d241af82ed04ea0d72176c3ef09ca1374217890b05d90d7e0b5816d0b7a0f440ca82a306bb02e41ac4225811e0cd40b5867f0c2e19f40b685bd00061d44343835d032a19ac21880b9032e0894235435d866a0d341e8800306a70a8c0a883588603000c0964225866a09d434141518ea20d6c211822f02a107d60c9818b0c89023e19a800306a606fc15881a506b20c0411284930d1a186434a81f5043a023a112c22506b10c060b582258cfa1a24343821d06d20c040f3822486b315743414353837e0a3c0534345868209e41a28193032218ba1a2c6d5032a18ea1a0c341032606442d643418ba606542d74335815a0cd206ec5bb0b9a173c06e85c0866b0c2416d420d86aa0d5c37140998b8602642e64073800601cc106410586b60412138c1c90ba21b0413886c8864319d41d08672863b1a9434e86a10d3e0c7434d41e380060c8434e86a30d3e133413a84e103c50cc613a85c484bf02cc11c405980b209ec12f43298c4a188c30f80a90c390c9e0b685aa864b188c0c7869e85df1b3436382ef0d6905ee1dc817a857f1b0c31282bf0d750c86352869f0d46051c34d431f8d1605b42e04099836e02620e4c1c90d7209cc2e442bf857e0962135c59904e61462047c4cb011d05a61c0821902d103a6074876483bf077c13582750f110c7619980a880830d5c020431b857616d217ec2fd04ef0eec24d426987ae16442cf82690b35053613b802d09d9021e043814d0ca50b0e48182c311e5020604085d0835f))) (q (q (ReplayFast.packedGroup 6 0x171411b81208083022c27284250796008c15a80b9069601f418b823900d6010204bc3f10d8d024604584df093e123c048808b09be127c32282d9047e05dc0a74079830a010a025c08b09be127c24781810796012c1ac82eb06a20c5c03c816b0c2e0246109809b047d01e603c8678811f0cc403b408d809609d41ac402589ce082c26f8181004a05740de81788033022c272842f09be10fc1a883cb01da0dac01680ef00320e02042c36b0776043408c81350032066a03ec08b09ba242c1e58407020e00b203ac24f07960f9c157831680e708a40dd816480d70d9408e819e80bf07d402f405985ae1ca2026c2b303d100ae1598312804b1b9c372827507e1008e00183070046007c02c80c1004a00ac018826d0d5600141e586a704ea0fbc26f84b5091e05f4170825105460e5c02680e7048d016600183070046009401584b10062187400283cb0d561a9c15181950ce10096001802b0046007c0608025000a01dc02c817d00e608e202cc023004a0014015826d00b20106152816d064e06542dd4025808200ac136801f018201640ca806b004a02a40be80730d69009600f802b04da0164020819500d60f2c060817d0d221b1c357836b004a0a4c0db821b043e068c0d08953021d01ae33b80a90ce5016600f80c102190106194802b805602e4018c1af0b8500ae0018539004605b4020853902da00ac0188355003e03040db825b096a0f4421280b9038e08e2018c0b90b8900ae29c802302da00ac0188041800a1422018c22f006202e414e80750b8900c610181310172098a015c01f018200ac0028031064d00ae00f80c1017e0432011c07d0006007c0608287096a132c02d80c906b202440be82ea804309bc391401f8012007c010830900461a140c986248047007c00480210612038c020802b05c2008a015c009003e008418480e3008205f4258802380060afc361800307960a8c04a86b08043007c020800901e20ab40388023000600140268009003e03c4001802300820b8404686c2803f008400f8309005619f40c9861c8057016400f800306120084020802b00d6064c09d862700e70874012406b8612185c0c7843d0cf5016600f8309004205f4118402b88ea1a0a00fc021008200240158003003e06bc03e8071009a00142e140438c96063c3b2401f80860b6c038802b00420ff40208009064a02a40398085099a138400f804d000a01ac1e581c907dd0136194818f0639010e020835900560f6c175402b8086008e09982da80430d2c020804d061209b400180230042023c35540218082008c026830904da0d2c010802b000602a402c816f0772056c12c84cb0632025c048824b0d7d025e00180910d690166001812d04b209ec04b85bc80570104010834b04da000c1dc86c702b6054c265818705fe00ac0f9402182fa0134011834b00820c24136800300120164010808f8cfa05bc09685c304ea09bc353824b0d510086026800300120104011830904da0164054834b025a096413d808f012e026412586750042188204cc041004601341848003001209b402c80a9069604b412c827b011e025c33980210651025e33f824b0d01023e2dd81110b79016601c810c809b000c02c8009009a0b6c09982e1011b010416d813304da0ee41e5812d02b60a8c13d84cb00e602142e180050d4d0216154811701f101ce11c80050d6901660208542809b0104021807d04da0bac1ac821d06660d541dc836b0335010e0be800300fa049c29b816b00e5008e020800900460164184817d05c209b400180e10086013400182590772056c1e5812d0546021404486bd012a1aca044c4ff099605542d0408580061afc04a82ee809b0ee4096815b04f6132c27f804d0b9d010e13686830c461aac36280430d8d01f633e816b0d19013602685cc80b300240208023003e09b407083b9000601640b5868d0d2a0d540ad84cb09fe013403e405986b209b41dc867d06aa056c265805900fb075417540598cfa08742d086868047008c020800907720164184800304da01f4258812d010a09d413789270112025433a81a90d79022635981a90ce502161dc8927011101f6136800300fa02141f5808d087a000c042826f0006023c04a8680811f01f40c8408d80720bf43aa408580fa04b202cc04105b609b402c800307720514124808502d61a540d4866c810b0ee433e81d10d0d008e020800907720214184800304da008c09681450492022413d85bd0b7606a42e64089807210b4362408585b6027202fc71d031e18da026c36d0b42115423c80b102f5010e1dc815b0996059c0d985a1011a01340fb80a0808302e40048089000610941dc83cb008205bc17085c30b56173c0c982c502b6071a020c05f06120f2c044800901c6000c21283b90082021404785e90bc216bc16281c702b610f4021408f80820f2c04b86890cfa022c26f84e5087e10bc17f802b0555021602f83090012038c0448041000602142de80f304f21a2433e81710145022602f81330612002400180e30046022404782e90481025e1398680811f0f2c0798097011e028a04bc0d101e50226001808501e60f2c071802301120d14047c34102c20792044c0f3014609e413382c1045e07141dc8098810b0a3c163805306e101f61ab83550da5017e05c805e80f3064c24c405f80f2017c04e81430752) (ReplayFast.packedGroup 6 0x2e21e803900060704059833b042e002c1dc8541079e0b7c0248317054e0dac12e400b8afa15ac2cd800b0a65002601280d9001201a405c821505ca0caa004c0250072008c0be8411018e004400e8008802300e40be80c70562104421e80b300210026004854a802309a407e80030302152c00883ef025a137c01380468047009405c8025007210f4107802b0166000c13481810046085c1888219005e150416f82a7095a11ca017c3490b51008e00180230a82004418b82530066103c2b740238046169a015c2e700060704059833b042e088c015829500460ee42a0804912020a9c19e88f08047008c2b5859b0b5200bc2cf402580720f0c0128303041e00ec097893f0082129c0318375008a0d6c2118442808300e4012820f007602b4242832d025e037c00d843d000601b402080b7008a0a3c03f851b07720152020c23d041e010401d40258072010c00d8025016e011414782c7037e0dfc0cc4025808600e405680d9025e04541bb8197041e10f4012804b009a14d41e580030a76150c29f834f05e101362d3857d0ab6167c2c883d3031a0d3c1b783bd0576042a025c27f0a96000c284854304f60b0a012c0d9025e04540cb820f0036000c0a4806d0176078413482a1004a053c4a6836f0189010e107803b8a6e14240b7854a807300342a2403783020f2c1f784e10772080c01a8144805700ac285803703f60ee40198349007600e201fc3f11272084a01cc0390d7100ee12c86bf0d7a0ee4096815b0111009e247834f004d00be1df843880170efc005400d841e00342a5402585c6142c43588bd11a601ec0b984410075008e15b87350326194a00fc23503950036183800d0046032c29a802f061208b402b8025016e007c108801d00ba225408f830a804b000c0178023009a003429a8357060e08b402b803f087a014407e8025041100be006830701960c24021800d00460eec017843d016e0d5c029827d00b1010e183800d01960c24183800d0196008c001802f009610f41ab822d01fa010c029801f009e0822021c023087a003407e8307005e08b41ab8003009604b4021892880b301540b785210abe002c2b240558a2a1444005850680a30b3c052404f84ce02aa025c04b02de0acc28b404b8566159a011c0b9060e00340658003087a0c2402580b3030214d41ab80fd025a008c037404b81660254183800d01960c24015853506ae10f4001854101fa0eec096804984de00e62bc800b0a5900be335816f0b75009e01383208047008c09f810c804f19cc024861480470c1c07e80230072030c0ac40238776008a006c003060e00341e3812f06120304013804b003601840be80b7008a0c3c14780f70252065c01783e504760c1426a82f703b100be1e5802f01d9012e05c8027801a24fc1e38003004e006c030804b00aa013409581ad05b901362a1853f015214f2025c00d004e01060f080ba804f00341848041127e013c4a080c1004d01060bf8226804f000c21e802680630b4419b400d801a02dc018400d82fa010408181eb022e000c006836506760dac17f835100ca05ec26584b5087e036c19f813b03ce1582006c3070019010e0da83730391010605980318062055c00f4031860e0332017c3cb052609aa013c181004e0f2c076402783be075c0c7810c804b070c0b782f3063616da00cc007003202cc00180b70049006600c8021000e014416780b3016a02dc03b802f00060ebc1e5827505aa050a00cc007016e001c00c833304bd006600c800701660096010800700a200c403b80a9005d0066010800700a202cc03b801904f6023a00cc007016608e41a88333059e0062011c145073209da010c291000d0066045807d06d6137c2728409085e05a2003c003004600940138007000a0a640e48007004a00141a580230532009c16583cb07ce03b4060807102860c7c1d7806b033a02d40b68080800f0094011802104ce001c1ee894a800f00640b5802709f60d2c012802307760a6401b800700860dac07281b1040e06242814021803205ac01384fb069600941e58023011604b407682ab0082139c06081b50416008427b814b0eae060c126874e8043097409980bc80330d2c01380250046013402d817509ee006402582990042017c13780590c91017e013804d0c9601660c98084804300843924019804a008c02d84f702ea009c026834b025a006402c405b804e01341a58023004a0b2c1e583bb00be05140a983170492099c02d83bb021a04dc089406b80ee013430c818f062e096414b405b8e4a096414c872280971dfc13782990ef1010e32081b90e65010617d8018804f00940398022804b0104012808d004e010c13a861f00ce0e7434e404386960eec31181b9073a1a7a013c041004a02341a5802704ea191c03a818f073a03a2013c041004a0d2c0468075073a010a012c04103020f2c011808b09ca139c1058025069603b418b80c100e2080c1b2806b0236025a012c02502d6022c27284df0082008c1ac804b0c2e0d2c0358026804b01040c083cb004a0d2c18b868f0116137c247807903f20242012c08b09ca0104011804b00d60092020c3bb008202640b6805b01720c9c1a581b9073a170204cc26700460b241dd805b045202e417c868f05a60d2c13c839d0b6217ac11b80d280830f2c1dd808b09be01040b6805b0172)) (q (ReplayFast.packedGroup 3 0x400982268003000c000800300120c241d183af001e024a005c00300360002004c00300720eac2028109018e005c4224003804a02e4012800302fe000c004893f007a009400281cd128204bc006800b047a037a001c009127e00f40128005039a25041ce800d044e002c056800308460d6c1158030800709a40018035006e09a42cd8591013e021c06a400b800616542c685a3057208ca004c0390012002c00882208017009401c8009002202e4005401182fa1d1a005c0250166009401c8009041e002c1348123087a000c0c080110116137c2428217005204b4081825d022e00b2008c56b0b3614cc017801f0b21) (ReplayFast.packedGroup 2 0x830a96001c00082db000e000405680050005001e0008014800b02e400380050011001e00480b3000e002c35886c304ea003401e803e801b02cc0038625070e019c350400b800e1a4a001c0010032000a004c001004203c2001c2ad0003000c1d680090016)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15558 : (runProg 6 (evenMask 217) (s15558,get4 s15558 0) p15558).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3902 := (m.poolC true [19] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h69 h80 h84 h94 h96 h100 h109 h116 h117 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u16 := (R u80 Z758 80)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R u69 (R Z3902 u20 20) 69) u84 84)
  have u45 := (R (R (R u69 (R Z4160 u20 20) 69) u84 84) u109 109)
  have u53 := (R (R (R u69 (R Z4176 u20 20) 69) u84 84) u117 117)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s15558 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z6245 u77 77) u85 85),(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1974 u70 70) u101 101),(R (R u62 (R Z3194 u61 61) 62) u64 64),Z4862⟩,⟨⟨(R u28 Z566 28),(R (R (R Z6980 u70 70) u85 85) u116 116),(R u28 Z566 28),(R u28 Z566 28)⟩,Z2271,Z3644,(R (R Z5079 u20 20) u84 84)⟩,⟨⟨(R (R Z1128 u70 70) u94 94),(R Z7837 u101 101),(R (R Z1128 u70 70) u94 94),(R (R Z1128 u70 70) u94 94)⟩,(R u57 (R u53 Z2518 53) 57),Z3883,Z5263⟩,⟨(R Z1471 u61 61),(R Z2899 u64 64),(R u69 Z4528 69),Z5492⟩⟩,⟨⟨⟨Z267,Z6436,Z267,Z267⟩,(R Z2052 u36 36),(R u126 Z3304 126),(R (R Z4912 u20 20) u84 84)⟩,⟨⟨(R Z678 u16 16),(R (R Z7176 u77 77) u85 85),(R Z678 u16 16),(R Z678 u16 16)⟩,Z2291,Z3737,(R (R Z5109 u20 20) u84 84)⟩,⟨Z1235,(R Z2660 u116 116),(R u69 Z4060 69),Z5317⟩,⟨(R u63 Z1571 63),(R u121 Z2953 121),(R u69 Z4684 69),Z5740⟩⟩,⟨⟨⟨Z452,Z6520,Z452,Z452⟩,Z2147,Z3422,Z4949⟩,⟨⟨Z864,(R Z7292 u116 116),Z864,Z864⟩,(R u62 Z2365 62),Z3803,(R (R Z5163 u20 20) u84 84)⟩,⟨Z1313,(R (R u53 Z2741 53) u61 61),(R (R u69 (R Z4156 u20 20) 69) u84 84),Z5371⟩,⟨Z1755,(R u126 (R u121 Z2992 121) 126),(R (R Z4754 u20 20) u84 84),Z5850⟩⟩,⟨⟨⟨(R Z514 u3 3),Z6680,(R Z514 u3 3),(R Z514 u3 3)⟩,Z2238,Z3550,Z5018⟩,⟨⟨Z1076,(R Z7562 u116 116),Z1076,Z1076⟩,(R (R (R Z2449 u79 79) u103 103) u109 109),Z3860,Z5208⟩,⟨(R Z1390 u92 92),(R u126 Z2815 126),(R u69 Z4272 69),Z5415⟩,⟨(R (R u100 Z1865 100) u116 116),(R u121 Z3058 121),Z4788,(R (R Z6056 u70 70) u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z6268 u77 77),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1986 7),(R u126 Z3201 126),Z4873⟩,⟨⟨(R u80 Z583 80),(R Z7037 u77 77),(R u80 Z583 80),(R u80 Z583 80)⟩,(R u100 Z2276 100),Z3689,(R (R Z5085 u20 20) u84 84)⟩,⟨(R u7 Z1139 7),Z2581,(R (R u69 (R Z3980 u20 20) 69) u84 84),Z5270⟩,⟨(R (R (R Z1498 u77 77) u85 85) u94 94),(R Z2925 u116 116),(R u69 Z4556 69),Z5552⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z6460 u85 85),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u100 Z2067 100),Z3319,Z4921⟩,⟨⟨(R u7 Z719 7),(R Z7229 u85 85),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u45 Z2313 45),Z3758,(R (R Z5139 u20 20) u84 84)⟩,⟨(R u57 Z1248 57),(R Z2664 u116 116),(R u69 Z4084 69),Z5324⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),(R u121 Z2957 121),(R u69 Z4724 69),Z5754⟩⟩,⟨⟨⟨Z459,(R Z6580 u101 101),Z459,Z459⟩,Z2183,Z3443,Z4957⟩,⟨⟨(R (R Z912 u81 81) u84 84),(R (R (R Z7337 u77 77) u85 85) u101 101),(R (R Z912 u81 81) u84 84),(R (R Z912 u81 81) u84 84)⟩,(R u126 Z2388 126),Z3826,(R (R Z5176 u20 20) u84 84)⟩,⟨Z1341,(R u62 (R u53 Z2774 53) 62),(R (R u69 (R Z4180 u20 20) 69) u84 84),Z5380⟩,⟨(R (R Z1788 u3 3) u36 36),Z3018,(R (R Z4761 u20 20) u84 84),(R Z5956 u70 70)⟩⟩,⟨⟨⟨Z529,(R Z6775 u77 77),Z529,Z529⟩,Z2243,Z3575,Z5040⟩,⟨⟨Z1081,(R Z7628 u116 116),Z1081,Z1081⟩,(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),Z3866,Z5216⟩,⟨(R u28 Z1397 28),(R u53 Z2826 53),(R u69 Z4304 69),Z5454⟩,⟨(R u53 (R u45 Z1885 45) 53),(R u28 Z3080 28),Z4796,(R Z6092 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z6284 u77 77),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u7 Z1993 7),(R u63 Z3229 63),Z4887⟩,⟨⟨(R u45 Z609 45),(R Z7064 u77 77),(R u45 Z609 45),(R u45 Z609 45)⟩,Z2280,Z3710,(R (R Z5095 u20 20) u84 84)⟩,⟨(R u7 Z1146 7),(R Z2607 u116 116),(R u69 Z3996 69),Z5295⟩,⟨(R u62 Z1518 62),(R u57 Z2933 57),(R u69 Z4584 69),Z5714⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z6480 u85 85),(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z2080 u72 72) u103 103),Z3351,Z4932⟩,⟨⟨(R u7 Z725 7),Z7262,(R u7 Z725 7),(R u7 Z725 7)⟩,Z2348,Z3763,(R (R Z5151 u20 20) u84 84)⟩,⟨(R u121 Z1268 121),Z2671,(R u69 Z4112 69),Z5335⟩,⟨(R u1 Z1672 1),(R u121 Z2961 121),Z4736,Z5772⟩⟩,⟨⟨⟨Z485,Z6600,Z485,Z485⟩,Z2188,Z3498,Z4976⟩,⟨⟨(R (R Z938 u3 3) u20 20),(R (R Z7384 u77 77) u101 101),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,(R Z2396 u109 109),Z3830,Z5194⟩,⟨(R u28 Z1349 28),(R u62 Z2783 62),(R u69 Z4216 69),Z5388⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),(R u57 Z3022 57),(R (R Z4766 u20 20) u84 84),Z5996⟩⟩,⟨⟨⟨(R (R Z544 u67 67) u79 79),(R (R Z6899 u70 70) u116 116),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,Z2249,Z3591,(R (R Z5062 u20 20) u84 84)⟩,⟨⟨Z1093,(R Z7682 u85 85),Z1093,Z1093⟩,(R (R Z2477 u16 16) u64 64),Z3875,Z5228⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R (R Z2872 u103 103) u117 117) u127 127),(R u69 Z4332 69),Z5466⟩,⟨Z1928,(R Z3118 u116 116),Z4806,(R Z6188 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z166 u3 3) u20 20) u36 36),Z6416,(R (R (R Z166 u3 3) u20 20) u36 36),(R (R (R Z166 u3 3) u20 20) u36 36)⟩,Z2030,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z4906 u20 20) u84 84)⟩,⟨⟨Z657,(R Z7156 u116 116),Z657,Z657⟩,(R u100 Z2285 100),Z3719,(R (R Z5100 u20 20) u84 84)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z2612 u116 116),(R u69 Z4040 69),Z5304⟩,⟨Z1564,(R u57 Z2946 57),(R u69 Z4612 69),Z5720⟩⟩,⟨⟨⟨(R u1 Z389 1),Z6500,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 (R u45 Z2095 45) 57),Z3382,Z4938⟩,⟨⟨(R u96 (R u80 Z803 80) 96),(R (R Z7281 u101 101) u116 116),(R u96 (R u80 Z803 80) 96),(R u96 (R u80 Z803 80) 96)⟩,(R u62 (R u45 Z2358 45) 62),Z3780,(R (R Z5158 u20 20) u84 84)⟩,⟨Z1293,(R u53 Z2723 53),(R (R u69 (R Z4132 u20 20) 69) u84 84),Z5364⟩,⟨Z1732,(R u62 (R u57 Z2966 57) 62),Z4749,Z5804⟩⟩,⟨⟨⟨(R (R Z491 u66 66) u73 73),(R Z6656 u101 101),(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,Z2220,Z3531,Z5009⟩,⟨⟨(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87),(R (R Z7506 u85 85) u101 101),(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87),(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87)⟩,(R u63 (R u45 Z2404 45) 63),Z3840,Z5201⟩,⟨Z1381,(R u62 Z2792 62),(R u69 Z4244 69),Z5401⟩,⟨(R u100 Z1851 100),(R u57 Z3034 57),Z4774,(R Z6024 u116 116)⟩⟩,⟨⟨⟨Z550,(R (R (R Z6920 u70 70) u77 77) u85 85),Z550,Z550⟩,Z2258,Z3611,(R (R Z5073 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1123 u70 70) u85 85) u94 94),(R (R Z7821 u101 101) u116 116),(R (R (R Z1123 u70 70) u85 85) u94 94),(R (R (R Z1123 u70 70) u85 85) u94 94)⟩,Z2501,Z3879,Z5258⟩,⟨Z1459,Z2878,(R u69 Z4396 69),Z5478⟩,⟨Z1949,(R u126 (R u121 Z3157 121) 126),Z4852,Z6216⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z6248 u77 77) u85 85),(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z1975 u70 70) u101 101),(R u126 Z3195 126),Z4865⟩,⟨⟨(R u80 Z573 80),(R (R Z6990 u70 70) u116 116),(R u80 Z573 80),(R u80 Z573 80)⟩,Z2272,Z3645,(R (R Z5081 u20 20) u84 84)⟩,⟨⟨(R u7 Z1132 7),(R (R Z7838 u101 101) u116 116),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u121 Z2535 121),Z3884,Z5265⟩,⟨(R Z1472 u61 61),(R Z2900 u64 64),(R u69 Z4536 69),Z5497⟩⟩,⟨⟨⟨(R Z268 u5 5),Z6440,(R Z268 u5 5),(R Z268 u5 5)⟩,(R Z2053 u36 36),(R u126 (R u96 Z3305 96) 126),(R (R Z4914 u20 20) u84 84)⟩,⟨⟨(R u80 Z691 80),(R Z7185 u77 77),(R u80 Z691 80),(R u80 Z691 80)⟩,(R u45 Z2304 45),Z3738,(R (R Z5110 u20 20) u84 84)⟩,⟨(R u57 Z1239 57),(R Z2661 u116 116),(R u69 Z4064 69),Z5318⟩,⟨(R u63 Z1572 63),(R u121 Z2954 121),(R u69 Z4688 69),Z5741⟩⟩,⟨⟨⟨Z453,Z6524,Z453,Z453⟩,Z2149,Z3425,Z4950⟩,⟨⟨Z882,(R (R Z7308 u77 77) u85 85),Z882,Z882⟩,(R u62 Z2367 62),Z3805,(R (R Z5172 u20 20) u84 84)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R u53 Z2743 53) u61 61),(R (R u69 (R Z4164 u20 20) 69) u84 84),Z5373⟩,⟨(R (R Z1763 u66 66) u97 97),(R u126 (R u121 Z2996 121) 126),(R (R Z4757 u20 20) u84 84),Z5860⟩⟩,⟨⟨⟨(R Z515 u3 3),Z6700,(R Z515 u3 3),(R Z515 u3 3)⟩,Z2239,Z3566,Z5019⟩,⟨⟨Z1077,(R Z7569 u85 85),Z1077,Z1077⟩,(R (R (R Z2450 u79 79) u109 109) u127 127),Z3861,Z5211⟩,⟨(R Z1391 u92 92),(R u126 Z2816 126),(R u69 Z4276 69),Z5421⟩,⟨(R (R u100 Z1868 100) u116 116),(R u121 Z3059 121),Z4790,(R Z6060 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z6272 u77 77) u101 101),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1987 7),(R u126 Z3202 126),Z4874⟩,⟨⟨(R u80 Z585 80),(R Z7041 u85 85),(R u80 Z585 80),(R u80 Z585 80)⟩,(R u100 Z2277 100),Z3696,(R (R Z5088 u20 20) u84 84)⟩,⟨(R u7 Z1141 7),Z2582,(R u69 Z3984 69),Z5278⟩,⟨(R u62 Z1507 62),(R Z2926 u116 116),(R u69 Z4564 69),Z5578⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z6468 u85 85),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u100 Z2068 100),Z3322,Z4922⟩,⟨⟨(R u7 Z720 7),(R Z7234 u85 85),(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R u45 Z2316 45) u61 61),Z3759,(R (R Z5141 u20 20) u84 84)⟩,⟨(R u57 Z1253 57),Z2665,(R u69 Z4088 69),Z5325⟩,⟨(R u96 (R u80 Z1640 80) 96),(R u121 Z2958 121),(R (R Z4733 u20 20) u84 84),Z5758⟩⟩,⟨⟨⟨Z478,Z6584,Z478,Z478⟩,Z2185,Z3447,Z4959⟩,⟨⟨(R (R (R Z913 u66 66) u81 81) u84 84),(R (R Z7339 u77 77) u85 85),(R (R (R Z913 u66 66) u81 81) u84 84),(R (R (R Z913 u66 66) u81 81) u84 84)⟩,(R u126 Z2391 126),Z3827,(R (R Z5181 u20 20) u84 84)⟩,⟨(R u28 Z1344 28),(R u62 (R u53 Z2777 53) 62),(R (R u69 (R Z4184 u20 20) 69) u84 84),Z5383⟩,⟨(R (R Z1790 u3 3) u36 36),(R u63 (R u57 Z3019 57) 63),(R (R Z4762 u20 20) u84 84),(R Z5968 u77 77)⟩⟩,⟨⟨⟨(R (R (R Z540 u67 67) u73 73) u79 79),Z6878,(R (R (R Z540 u67 67) u73 73) u79 79),(R (R (R Z540 u67 67) u73 73) u79 79)⟩,Z2245,Z3581,(R (R Z5057 u20 20) u84 84)⟩,⟨⟨Z1082,(R Z7632 u116 116),Z1082,Z1082⟩,Z2454,Z3868,Z5219⟩,⟨(R u28 Z1398 28),(R u63 (R u53 Z2827 53) 63),(R u69 Z4308 69),Z5455⟩,⟨(R u53 (R u45 Z1888 45) 53),(R u28 Z3081 28),Z4799,(R Z6100 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u3 3) u20 20),(R Z6292 u77 77),(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R u7 Z1995 7),(R u63 Z3231 63),Z4892⟩,⟨⟨(R u45 Z615 45),(R (R Z7066 u77 77) u116 116),(R u45 Z615 45),(R u45 Z615 45)⟩,(R u100 Z2282 100),Z3713,(R (R Z5096 u20 20) u84 84)⟩,⟨(R u7 Z1148 7),(R Z2608 u116 116),(R u69 Z4012 69),Z5296⟩,⟨(R u62 Z1519 62),(R u57 Z2939 57),(R u69 Z4596 69),Z5715⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z6484 u85 85),(R u7 Z340 7),(R u7 Z340 7)⟩,Z2083,Z3357,Z4934⟩,⟨⟨(R u96 (R u80 Z796 80) 96),Z7264,(R u96 (R u80 Z796 80) 96),(R u96 (R u80 Z796 80) 96)⟩,(R u62 (R u45 Z2351 45) 62),Z3775,(R (R Z5152 u20 20) u84 84)⟩,⟨(R u121 Z1274 121),Z2677,(R u69 Z4116 69),Z5337⟩,⟨(R u1 Z1674 1),(R u121 Z2962 121),Z4740,Z5777⟩⟩,⟨⟨⟨(R (R Z487 u66 66) u73 73),(R Z6632 u101 101),(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,Z2189,Z3501,Z4977⟩,⟨⟨(R (R Z940 u3 3) u20 20),(R Z7392 u77 77),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,Z2401,Z3833,Z5197⟩,⟨Z1358,(R u62 Z2786 62),(R u69 Z4220 69),Z5397⟩,⟨(R u100 Z1845 100),(R u63 (R u57 Z3029 57) 63),Z4768,(R Z6008 u101 101)⟩⟩,⟨⟨⟨(R (R (R Z545 u67 67) u73 73) u79 79),(R (R Z6905 u70 70) u85 85),(R (R (R Z545 u67 67) u73 73) u79 79),(R (R (R Z545 u67 67) u73 73) u79 79)⟩,Z2252,Z3593,(R (R Z5063 u20 20) u84 84)⟩,⟨⟨Z1098,(R (R Z7683 u85 85) u116 116),Z1098,Z1098⟩,(R (R Z2480 u16 16) u64 64),Z3876,Z5230⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R (R Z2874 u87 87) u103 103) u117 117),(R u69 Z4336 69),Z5467⟩,⟨Z1934,(R (R Z3119 u92 92) u116 116),Z4807,Z6192⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),Z6424,(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84)⟩,Z2033,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z4907 u20 20) u84 84)⟩,⟨⟨Z658,(R Z7165 u116 116),Z658,Z658⟩,(R u100 Z2286 100),Z3722,(R (R Z5104 u20 20) u84 84)⟩,⟨(R (R Z1207 u20 20) u32 32),Z2613,(R u69 Z4044 69),Z5310⟩,⟨Z1565,(R u57 Z2947 57),(R u69 Z4616 69),Z5733⟩⟩,⟨⟨⟨(R u1 Z398 1),Z6508,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u121 Z2112 121),Z3384,Z4942⟩,⟨⟨(R u80 (R (R Z806 u72 72) u79 79) 80),(R Z7285 u116 116),(R u80 (R (R Z806 u72 72) u79 79) 80),(R u80 (R (R Z806 u72 72) u79 79) 80)⟩,(R u62 Z2360 62),Z3782,(R (R Z5159 u20 20) u84 84)⟩,⟨(R u28 Z1299 28),(R u53 Z2731 53),(R (R u69 (R Z4136 u20 20) 69) u84 84),Z5366⟩,⟨(R u100 Z1749 100),(R u62 (R u57 Z2970 57) 62),(R (R Z4751 u20 20) u84 84),Z5841⟩⟩,⟨⟨⟨(R Z492 u66 66),(R Z6660 u101 101),(R Z492 u66 66),(R Z492 u66 66)⟩,Z2233,Z3534,Z5010⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u87 87),(R (R Z7510 u85 85) u116 116),(R (R (R Z969 u67 67) u81 81) u87 87),(R (R (R Z969 u67 67) u81 81) u87 87)⟩,(R u45 Z2405 45),Z3854,Z5203⟩,⟨Z1384,(R u126 Z2809 126),(R u69 Z4248 69),Z5405⟩,⟨(R u100 Z1855 100),(R u121 Z3046 121),Z4778,Z6028⟩⟩,⟨⟨⟨(R u28 Z554 28),(R (R Z6928 u70 70) u77 77),(R u28 Z554 28),(R u28 Z554 28)⟩,Z2261,Z3613,(R (R Z5074 u20 20) u84 84)⟩,⟨⟨(R (R Z1124 u85 85) u94 94),(R Z7825 u116 116),(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,Z2507,Z3880,Z5259⟩,⟨Z1461,Z2885,(R u69 Z4404 69),Z5479⟩,⟨(R Z1971 u101 101),(R u62 Z3190 62),Z4853,Z6224⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6252 u77 77),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u7 Z1981 7),(R u126 Z3197 126),Z4866⟩,⟨⟨Z574,(R (R Z7020 u70 70) u116 116),Z574,Z574⟩,(R u100 Z2273 100),Z3651,(R (R Z5082 u20 20) u84 84)⟩,⟨⟨(R u7 Z1135 7),(R Z7844 u116 116),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R (R Z2556 u81 81) u97 97) u117 117),Z3885,Z5266⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z2904 u64 64),(R u69 Z4544 69),Z5542⟩⟩,⟨⟨⟨(R Z269 u5 5),Z6448,(R Z269 u5 5),(R Z269 u5 5)⟩,Z2054,(R u126 (R u96 Z3306 96) 126),(R (R Z4915 u20 20) u84 84)⟩,⟨⟨(R (R (R Z703 u70 70) u77 77) u94 94),(R (R Z7186 u77 77) u116 116),(R (R (R Z703 u70 70) u77 77) u94 94),(R (R (R Z703 u70 70) u77 77) u94 94)⟩,(R u45 Z2306 45),Z3739,(R (R Z5112 u20 20) u84 84)⟩,⟨(R u57 Z1242 57),(R Z2662 u116 116),(R u69 Z4068 69),Z5320⟩,⟨(R Z1574 u32 32),(R u121 Z2955 121),(R u69 Z4700 69),Z5744⟩⟩,⟨⟨⟨Z456,Z6532,Z456,Z456⟩,Z2157,Z3428,Z4952⟩,⟨⟨Z908,(R Z7328 u77 77),Z908,Z908⟩,(R u62 Z2368 62),Z3806,(R (R Z5173 u20 20) u84 84)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R u53 Z2744 53) u61 61),(R (R u69 (R Z4168 u20 20) 69) u84 84),Z5375⟩,⟨Z1765,(R u126 (R u121 Z2997 121) 126),(R (R Z4758 u20 20) u84 84),(R Z5906 u85 85)⟩⟩,⟨⟨⟨(R Z517 u3 3),Z6708,(R Z517 u3 3),(R Z517 u3 3)⟩,Z2240,Z3568,Z5022⟩,⟨⟨Z1078,Z7602,Z1078,Z1078⟩,(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),Z3862,Z5212⟩,⟨(R Z1392 u92 92),(R u126 Z2818 126),(R u69 Z4280 69),Z5424⟩,⟨(R (R u100 Z1869 100) u116 116),(R u121 Z3060 121),Z4792,(R (R Z6080 u70 70) u101 101)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z6276 u77 77),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R u7 Z1990 7),(R u126 Z3207 126),Z4883⟩,⟨⟨(R u80 Z590 80),(R Z7047 u101 101),(R u80 Z590 80),(R u80 Z590 80)⟩,Z2278,Z3707,(R (R Z5091 u20 20) u84 84)⟩,⟨(R u7 Z1143 7),Z2585,(R u69 Z3988 69),Z5282⟩,⟨(R u62 Z1509 62),Z2928,(R u69 Z4568 69),Z5710⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z6472 u85 85) u101 101),(R u7 Z335 7),(R u7 Z335 7)⟩,Z2070,Z3326,Z4923⟩,⟨⟨(R u7 Z722 7),(R (R Z7236 u85 85) u116 116),(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R u45 Z2318 45) u61 61),Z3760,(R (R Z5145 u20 20) u84 84)⟩,⟨(R u57 Z1254 57),Z2667,(R u69 Z4096 69),Z5329⟩,⟨(R u96 (R u80 Z1652 80) 96),(R u121 Z2959 121),Z4734,Z5759⟩⟩,⟨⟨⟨Z479,Z6588,Z479,Z479⟩,Z2186,Z3456,Z4963⟩,⟨⟨(R (R (R Z914 u66 66) u81 81) u84 84),(R Z7379 u77 77),(R (R (R Z914 u66 66) u81 81) u84 84),(R (R (R Z914 u66 66) u81 81) u84 84)⟩,(R u126 Z2393 126),Z3828,(R (R Z5184 u20 20) u84 84)⟩,⟨(R u28 Z1346 28),(R u62 (R u53 Z2780 53) 62),(R u69 Z4192 69),Z5384⟩,⟨(R Z1791 u3 3),(R u57 Z3020 57),(R (R Z4763 u20 20) u84 84),(R Z5984 u85 85)⟩⟩,⟨⟨⟨(R (R (R Z541 u67 67) u73 73) u79 79),(R Z6879 u116 116),(R (R (R Z541 u67 67) u73 73) u79 79),(R (R (R Z541 u67 67) u73 73) u79 79)⟩,Z2246,Z3586,(R (R Z5058 u20 20) u84 84)⟩,⟨⟨Z1087,(R (R Z7637 u85 85) u101 101),Z1087,Z1087⟩,Z2459,Z3873,Z5220⟩,⟨(R u28 Z1404 28),(R u63 Z2830 63),(R u69 Z4316 69),Z5457⟩,⟨Z1924,(R u28 Z3091 28),Z4802,(R Z6172 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u3 3) u36 36),(R Z6404 u85 85),(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,(R u7 Z1996 7),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z4904 u20 20) u84 84)⟩,⟨⟨(R Z620 u5 5),(R Z7083 u85 85),(R Z620 u5 5),(R Z620 u5 5)⟩,(R u100 Z2283 100),Z3716,(R (R Z5097 u20 20) u84 84)⟩,⟨(R u7 Z1149 7),(R Z2610 u116 116),(R u69 Z4016 69),Z5300⟩,⟨(R u62 Z1520 62),(R u57 Z2940 57),(R u69 Z4600 69),Z5718⟩⟩,⟨⟨⟨(R u7 Z341 7),(R (R Z6488 u85 85) u116 116),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u57 Z2086 57),Z3373,Z4935⟩,⟨⟨(R u80 Z797 80),(R Z7276 u116 116),(R u80 Z797 80),(R u80 Z797 80)⟩,(R u62 (R u45 Z2354 45) 62),Z3776,(R (R Z5154 u20 20) u84 84)⟩,⟨Z1288,(R (R Z2691 u20 20) u36 36),(R (R u69 (R Z4124 u20 20) 69) u84 84),Z5338⟩,⟨Z1712,(R u121 Z2963 121),Z4741,Z5799⟩⟩,⟨⟨⟨(R (R Z488 u66 66) u73 73),Z6636,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,Z2198,Z3505,Z5002⟩,⟨⟨(R (R Z942 u3 3) u20 20),(R (R Z7393 u77 77) u116 116),(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,(R u45 Z2402 45),Z3835,Z5198⟩,⟨Z1367,(R u62 Z2789 62),(R u69 Z4228 69),Z5398⟩,⟨(R u100 Z1846 100),(R u63 (R u57 Z3030 57) 63),Z4769,Z6012⟩⟩,⟨⟨⟨Z546,(R (R Z6911 u70 70) u101 101),Z546,Z546⟩,Z2254,Z3595,(R (R Z5064 u20 20) u84 84)⟩,⟨⟨Z1101,(R Z7728 u116 116),Z1101,Z1101⟩,(R u80 Z2487 80),Z3877,Z5232⟩,⟨Z1447,(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R u69 Z4344 69),Z5474⟩,⟨Z1936,(R Z3120 u92 92),Z4810,Z6200⟩⟩⟩,⟨⟨⟨⟨Z261,(R Z6428 u101 101),Z261,Z261⟩,Z2044,(R u126 Z3301 126),(R (R Z4910 u20 20) u84 84)⟩,⟨⟨(R Z676 u16 16),(R Z7168 u116 116),(R Z676 u16 16),(R Z676 u16 16)⟩,Z2287,Z3733,(R (R Z5105 u20 20) u84 84)⟩,⟨(R u96 Z1223 96),Z2632,(R (R u69 (R Z4052 u20 20) 69) u84 84),Z5313⟩,⟨(R u63 Z1566 63),(R (R u57 Z2948 57) u61 61),(R u69 Z4656 69),Z5735⟩⟩,⟨⟨⟨Z440,(R Z6512 u101 101),Z440,Z440⟩,(R (R (R Z2131 u73 73) u97 97) u109 109),Z3385,Z4945⟩,⟨⟨(R u1 Z817 1),Z7287,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u62 Z2362 62),Z3795,(R (R Z5160 u20 20) u84 84)⟩,⟨(R u28 Z1300 28),(R u53 Z2735 53),(R (R u69 (R Z4148 u20 20) 69) u84 84),Z5367⟩,⟨(R u100 Z1750 100),(R u62 (R u57 Z2971 57) 62),(R (R Z4752 u20 20) u84 84),Z5844⟩⟩,⟨⟨⟨Z493,(R Z6664 u101 101),Z493,Z493⟩,Z2236,Z3545,Z5012⟩,⟨⟨(R u53 Z1032 53),(R Z7520 u116 116),(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u63 Z2407 63),Z3858,Z5205⟩,⟨(R Z1388 u92 92),(R u126 Z2812 126),(R u69 Z4256 69),Z5406⟩,⟨(R u100 Z1857 100),(R u121 Z3047 121),Z4781,(R Z6036 u70 70)⟩⟩,⟨⟨⟨Z555,(R (R Z6957 u70 70) u116 116),Z555,Z555⟩,Z2269,Z3620,(R (R Z5077 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1126 u70 70) u85 85) u94 94),(R Z7828 u116 116),(R (R (R Z1126 u70 70) u85 85) u94 94),(R (R (R Z1126 u70 70) u85 85) u94 94)⟩,(R u57 Z2509 57),Z3881,Z5261⟩,⟨(R Z1469 u61 61),Z2888,(R u69 Z4416 69),Z5488⟩,⟨(R (R Z1972 u70 70) u101 101),(R u62 Z3192 62),Z4859,Z6232⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z6260 u77 77),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1984 7),(R u126 Z3198 126),Z4869⟩,⟨⟨(R u80 Z577 80),(R (R Z7032 u70 70) u116 116),(R u80 Z577 80),(R u80 Z577 80)⟩,Z2274,Z3677,(R (R Z5083 u20 20) u84 84)⟩,⟨⟨(R u7 Z1137 7),(R Z7851 u116 116),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2560,(R u69 Z3976 69),Z5268⟩,⟨(R (R (R Z1497 u77 77) u85 85) u94 94),Z2914,(R u69 Z4548 69),Z5544⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z6452 u85 85),(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z2055 u36 36),Z3318,(R (R Z4918 u20 20) u84 84)⟩,⟨⟨(R u7 Z716 7),Z7212,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u45 Z2310 45),Z3756,(R (R Z5138 u20 20) u84 84)⟩,⟨(R u57 Z1245 57),(R Z2663 u116 116),(R u69 Z4080 69),Z5321⟩,⟨(R u96 Z1580 96),(R u121 Z2956 121),(R u69 Z4704 69),Z5750⟩⟩,⟨⟨⟨Z458,Z6576,Z458,Z458⟩,Z2159,Z3430,Z4956⟩,⟨⟨(R (R (R Z911 u66 66) u81 81) u84 84),(R Z7329 u77 77),(R (R (R Z911 u66 66) u81 81) u84 84),(R (R (R Z911 u66 66) u81 81) u84 84)⟩,(R u126 Z2386 126),Z3808,(R (R Z5175 u20 20) u84 84)⟩,⟨(R (R Z1340 u92 92) u94 94),Z2772,(R (R u69 (R Z4172 u20 20) 69) u84 84),Z5379⟩,⟨(R (R Z1787 u3 3) u36 36),(R u126 (R u121 Z2998 121) 126),(R (R Z4759 u20 20) u84 84),(R Z5930 u101 101)⟩⟩,⟨⟨⟨(R Z519 u3 3),(R Z6762 u116 116),(R Z519 u3 3),(R Z519 u3 3)⟩,Z2242,Z3570,Z5039⟩,⟨⟨Z1079,Z7604,Z1079,Z1079⟩,(R (R (R Z2452 u79 79) u103 103) u127 127),Z3863,Z5215⟩,⟨Z1393,Z2825,(R u69 Z4288 69),Z5426⟩,⟨(R u53 (R u45 Z1879 45) 53),Z3071,Z4793,(R Z6084 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z6280 u77 77),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u7 Z1992 7),(R u126 (R Z3210 u94 94) 126),Z4886⟩,⟨⟨(R Z596 u92 92),(R Z7051 u116 116),(R Z596 u92 92),(R Z596 u92 92)⟩,(R u100 Z2279 100),Z3708,(R (R Z5092 u20 20) u84 84)⟩,⟨(R u7 Z1145 7),Z2586,(R u69 Z3992 69),Z5293⟩,⟨(R u62 Z1510 62),(R Z2930 u116 116),(R u69 Z4580 69),Z5712⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z6476 u85 85),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u100 Z2073 100),Z3335,Z4927⟩,⟨⟨(R u7 Z723 7),(R Z7246 u116 116),(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R u45 Z2320 45) u61 61),Z3762,(R (R Z5150 u20 20) u84 84)⟩,⟨(R u121 Z1265 121),Z2668,(R u69 Z4100 69),Z5333⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u121 Z2960 121),Z4735,Z5771⟩⟩,⟨⟨⟨Z482,Z6592,Z482,Z482⟩,Z2187,Z3458,Z4972⟩,⟨⟨(R (R Z915 u66 66) u81 81),(R (R Z7381 u77 77) u116 116),(R (R Z915 u66 66) u81 81),(R (R Z915 u66 66) u81 81)⟩,(R u126 Z2394 126),Z3829,Z5193⟩,⟨(R u28 Z1347 28),(R u62 (R u53 Z2781 53) 62),(R u69 Z4200 69),Z5387⟩,⟨(R u100 Z1799 100),(R u57 Z3021 57),(R (R Z4765 u20 20) u84 84),Z5988⟩⟩,⟨⟨⟨(R (R Z543 u67 67) u73 73),(R (R Z6895 u70 70) u101 101),(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,Z2248,Z3589,(R (R Z5059 u20 20) u84 84)⟩,⟨⟨Z1088,(R (R Z7641 u85 85) u116 116),Z1088,Z1088⟩,(R Z2475 u64 64),Z3874,Z5224⟩,⟨(R u28 Z1410 28),(R u63 (R u53 Z2836 53) 63),(R u69 Z4328 69),Z5462⟩,⟨Z1925,(R Z3092 u64 64),Z4804,Z6184⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),Z6408,(R (R (R Z164 u3 3) u20 20) u36 36),(R (R (R Z164 u3 3) u20 20) u36 36)⟩,(R u7 Z1997 7),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z4905 u20 20) u84 84)⟩,⟨⟨Z652,Z7084,Z652,Z652⟩,Z2284,Z3718,(R (R Z5099 u20 20) u84 84)⟩,⟨Z1182,Z2611,(R u69 Z4024 69),Z5301⟩,⟨Z1553,(R u57 Z2945 57),(R u69 Z4604 69),Z5719⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z6492 u85 85),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u57 (R u45 Z2089 45) 57),Z3375,Z4937⟩,⟨⟨(R u96 (R u80 Z800 80) 96),(R Z7280 u101 101),(R u96 (R u80 Z800 80) 96),(R u96 (R u80 Z800 80) 96)⟩,(R u62 (R u45 Z2356 45) 62),Z3778,(R (R Z5155 u20 20) u84 84)⟩,⟨(R u28 Z1290 28),(R u53 Z2722 53),(R (R u69 (R Z4128 u20 20) 69) u84 84),Z5363⟩,⟨Z1729,(R u121 Z2964 121),Z4744,Z5800⟩⟩,⟨⟨⟨(R (R Z490 u66 66) u73 73),Z6652,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,Z2212,Z3519,Z5005⟩,⟨⟨(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87),(R Z7394 u77 77),(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87),(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87)⟩,(R u45 Z2403 45),Z3837,Z5199⟩,⟨Z1378,(R u62 Z2790 62),(R u69 Z4236 69),Z5400⟩,⟨(R u100 Z1848 100),(R u63 (R u57 Z3031 57) 63),Z4773,Z6020⟩⟩,⟨⟨⟨(R u28 Z549 28),(R (R Z6915 u70 70) u116 116),(R u28 Z549 28),(R u28 Z549 28)⟩,Z2255,Z3596,(R (R Z5066 u20 20) u84 84)⟩,⟨⟨Z1115,Z7795,Z1115,Z1115⟩,(R u80 Z2489 80),Z3878,Z5233⟩,⟨Z1450,(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R u69 Z4380 69),Z5475⟩,⟨Z1937,(R (R Z3123 u92 92) u116 116),Z4850,(R Z6212 u101 101)⟩⟩⟩,⟨⟨⟨⟨Z264,Z6432,Z264,Z264⟩,Z2046,(R u126 (R u96 Z3303 96) 126),(R (R Z4911 u20 20) u84 84)⟩,⟨⟨Z677,(R Z7175 u77 77),Z677,Z677⟩,(R u100 Z2288 100),Z3735,(R (R Z5108 u20 20) u84 84)⟩,⟨(R (R (R Z1231 u72 72) u84 84) u87 87),Z2658,(R u69 Z4056 69),Z5316⟩,⟨(R u63 Z1569 63),(R u121 Z2950 121),(R u69 Z4668 69),Z5736⟩⟩,⟨⟨⟨Z450,Z6516,Z450,Z450⟩,Z2145,Z3388,Z4947⟩,⟨⟨(R u1 Z823 1),(R Z7288 u116 116),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u62 Z2364 62),Z3801,(R (R Z5162 u20 20) u84 84)⟩,⟨(R u28 Z1302 28),(R (R u53 Z2740 53) u61 61),(R (R u69 (R Z4152 u20 20) 69) u84 84),Z5370⟩,⟨(R u100 Z1752 100),(R u62 (R u57 Z2972 57) 62),(R (R Z4753 u20 20) u84 84),Z5845⟩⟩,⟨⟨⟨Z503,(R Z6672 u101 101),Z503,Z503⟩,Z2237,Z3546,Z5014⟩,⟨⟨(R Z1044 u5 5),(R Z7554 u101 101),(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R u63 (R u45 Z2413 45) 63),Z3859,Z5206⟩,⟨(R Z1389 u92 92),(R u126 Z2813 126),(R u69 Z4260 69),Z5409⟩,⟨(R u100 Z1859 100),(R u121 Z3048 121),Z4785,(R Z6048 u70 70)⟩⟩,⟨⟨⟨(R u28 Z556 28),(R (R (R Z6976 u70 70) u85 85) u101 101),(R u28 Z556 28),(R u28 Z556 28)⟩,(R u100 Z2270 100),Z3642,(R (R Z5078 u20 20) u84 84)⟩,⟨⟨(R (R (R Z1127 u70 70) u85 85) u94 94),(R (R Z7835 u101 101) u116 116),(R (R (R Z1127 u70 70) u85 85) u94 94),(R (R (R Z1127 u70 70) u85 85) u94 94)⟩,(R u57 (R u53 Z2512 53) 57),Z3882,Z5262⟩,⟨(R Z1470 u61 61),Z2890,(R u69 Z4516 69),Z5491⟩,⟨(R (R Z1973 u70 70) u101 101),(R u62 Z3193 62),Z4861,(R Z6244 u77 77)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15558 ok15558)
