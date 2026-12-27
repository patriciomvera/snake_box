import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1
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
private def s34716 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035937874518523976) (lf 1044943972583931974) (lf 90117)) (node (lf 8338730055520019054755) (lf 14228750376) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1477237857751474184) (lf 119860189904968) (lf 1477237857751474184) (lf 1477237857751474184)) (node (lf 3383707) (lf 999900282278887444) (lf 3383707) (lf 3383707))) (node (node (lf 112161729937549) (lf 1026904284635496472) (lf 112161729937549) (lf 112161729937549)) (node (lf 129204361715875) (lf 116561924161580) (lf 129204361715875) (lf 129204361715875)) (node (lf 5436465225) (lf 5534689829625983565832) (lf 5436465225) (lf 5436465225)) (node (lf 3391797) (lf 7453277323980437848090) (lf 3391797) (lf 3391797))) (node (node (lf 85772108734610) (lf 1053936881274535980) (lf 85772108734610) (lf 85772108734610)) (node (lf 12282388627) (lf 125358956118068) (lf 12282388627) (lf 12282388627)) (node (lf 7181492323) (lf 936849886690279432) (lf 7181492323) (lf 7181492323)) (node (lf 3408249) (lf 936849888569327652) (lf 3408249) (lf 3408249))) (node (node (lf 120407194820755) (lf 1035953269090599012) (lf 120407194820755) (lf 120407194820755)) (node (lf 96111964126363120197550110) (lf 900822185827434554) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1630363545429098538) (lf 6494001588452941152268) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 94561490010123) (lf 936849889374634032) (lf 94561490010123) (lf 94561490010123)))) (node (node (node (lf 1597603) (lf 14228185208) (lf 1597603) (lf 1597603)) (node (lf 125355869642914) (lf 14630715432) (lf 125355869642914) (lf 125355869642914)) (node (lf 15638012041) (lf 13691191382) (lf 15638012041) (lf 15638012041)) (node (lf 3260687) (lf 7010456384819777716246) (lf 3260687) (lf 3260687))) (node (node (lf 1433759) (lf 8486340027006813945880) (lf 1433759) (lf 1433759)) (node (lf 1351104630041640972) (lf 119858311135276) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14295916691) (lf 7305586267904576503816) (lf 14295916691) (lf 14295916691)) (node (lf 3440961) (lf 6494001599448057430048) (lf 3440961) (lf 3440961))) (node (node (lf 100615582834835) (lf 119858982518838) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015777091751) (lf 837769594302578742) (lf 105015777091751) (lf 105015777091751)) (node (lf 15638241507) (lf 8191291192222633558024) (lf 15638241507) (lf 15638241507)) (node (lf 100064618266635) (lf 1044925280886259748) (lf 100064618266635) (lf 100064618266635))) (node (node (lf 2214846491) (lf 100059182432296) (lf 2214846491) (lf 2214846491)) (node (lf 1630403) (lf 1053958873520357434) (lf 1630403) (lf 1630403)) (node (lf 15638077617) (lf 855785093665898508) (lf 15638077617) (lf 15638077617)) (node (lf 109960223064116) (lf 8560289146082511536176) (lf 109960223064116) (lf 109960223064116)))) (node (node (node (lf 1630343) (lf 126452897874022) (lf 1630343) (lf 1630343)) (node (lf 127005338427555) (lf 1053936877918650412) (lf 127005338427555) (lf 127005338427555)) (node (lf 129206509461699) (lf 1035953272848695396) (lf 129206509461699) (lf 129206509461699)) (node (lf 3244315) (lf 8191102048734865047574) (lf 3244315) (lf 3244315))) (node (node (lf 10805715085) (lf 119856968679448) (lf 10805715085) (lf 10805715085)) (node (lf 4228243499) (lf 1035930175722176564) (lf 4228243499) (lf 4228243499)) (node (lf 119311240331416) (lf 7674566185375712411656) (lf 119311240331416) (lf 119311240331416)) (node (lf 3244369) (lf 1044936279357980704) (lf 3244369) (lf 3244369))) (node (node (lf 101715631349911) (lf 14631010368) (lf 101715631349911) (lf 101715631349911)) (node (lf 9076626847213796245654) (lf 116561924243510) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 128108608643239) (lf 7010429357724455305228) (lf 128108608643239) (lf 128108608643239)) (node (lf 94568470077484) (lf 101166210727974) (lf 94568470077484) (lf 94568470077484))) (node (node (lf 14966579355) (lf 119858981683240) (lf 14966579355) (lf 14966579355)) (node (lf 15369609417) (lf 1035937872303685696) (lf 15369609417) (lf 15369609417)) (node (lf 2023543) (lf 1044953870201847820) (lf 2023543) (lf 2023543)) (node (lf 100063611633675) (lf 999910180299456586) (lf 100063611633675) (lf 100063611633675)))) (node (node (node (lf 900803498022609030) (lf 83566373699608) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 57727112224777) (lf 8633913990591875072044) (lf 57727112224777) (lf 57727112224777)) (node (lf 6376005711) (lf 1053968771272491110) (lf 6376005711) (lf 6376005711)) (node (lf 3522857) (lf 8191246163922941165590) (lf 3522857) (lf 3522857))) (node (node (lf 10134659219) (lf 14228357160) (lf 10134659219) (lf 10134659219)) (node (lf 35737416572945) (lf 1026930672914726964) (lf 35737416572945) (lf 35737416572945)) (node (lf 6376054815) (lf 972868788104249352) (lf 6376054815) (lf 6376054815)) (node (lf 3228009) (lf 828753601907441700) (lf 3228009) (lf 3228009))) (node (node (lf 7969714099905612644488) (lf 126457528680550) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105015911211163) (lf 1035947773277290550) (lf 105015911211163) (lf 105015911211163)) (node (lf 66527500755017) (lf 7453178237092054122508) (lf 66527500755017) (lf 66527500755017)) (node (lf 10469965835) (lf 855785095679164458) (lf 10469965835) (lf 10469965835))) (node (node (lf 88521156264080) (lf 13690732584) (lf 88521156264080) (lf 88521156264080)) (node (lf 98531217821735768159698950) (lf 128649974693952) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 210014640652382) (lf 828753600833699860) (lf 210014640652382) (lf 210014640652382)) (node (lf 13691314240) (lf 972891881472655422) (lf 13691314240) (lf 13691314240))))) (node (node (node (node (lf 155659) (lf 14228750347) (lf 8560289160376162697290) (lf 155659)) (node (lf 55528894275619) (lf 128656551526440) (lf 55528894275619) (lf 55528894275619)) (node (lf 13490512009) (lf 1053962172994764872) (lf 13490512009) (lf 13490512009)) (node (lf 3260681) (lf 7674737328758622568468) (lf 3260681) (lf 3260681))) (node (node (lf 253963) (lf 819738699360550936) (lf 253963) (lf 253963)) (node (lf 1053937981860438178) (lf 1035940076024807468) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 14027448525) (lf 828743704423596040) (lf 14027448525) (lf 14027448525)) (node (lf 3359031) (lf 999900282681540634) (lf 3359031) (lf 3359031))) (node (node (lf 1237015) (lf 10469507124) (lf 1237015) (lf 1237015)) (node (lf 29140480991253) (lf 1035953265466703924) (lf 29140480991253) (lf 29140480991253)) (node (lf 15369789603) (lf 101164197462024) (lf 15369789603) (lf 15369789603)) (node (lf 3506553) (lf 101166076510244) (lf 3506553) (lf 3506553))) (node (node (lf 981871590655615122) (lf 126454307160166) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105015844192430) (lf 8633977048683239768122) (lf 105015844192430) (lf 105015844192430)) (node (lf 129207851638955) (lf 8560036924712169029644) (lf 129207851638955) (lf 129207851638955)) (node (lf 112161729118219) (lf 101166881816624) (lf 112161729118219) (lf 112161729118219)))) (node (node (node (lf 2483101701) (lf 125358956118027) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 1053968763756265512) (lf 1368103) (lf 1368103)) (node (lf 128107668906121) (lf 14631403640) (lf 128107668906121) (lf 128107668906121)) (node (lf 3195157) (lf 7305631311597431685142) (lf 3195157) (lf 3195157))) (node (node (lf 1187857) (lf 119856968499224) (lf 1187857) (lf 1187857)) (node (lf 95119232770189) (lf 1053936878858616876) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564368595) (lf 8559964864919107715080) (lf 14564368595) (lf 14564368595)) (node (lf 3211591) (lf 8191102054232423186464) (lf 3211591) (lf 3211591))) (node (node (lf 711652314142883974) (lf 100066028093494) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 135802102669479) (lf 100061330014262) (lf 135802102669479) (lf 135802102669479)) (node (lf 1892455) (lf 118756383506440) (lf 1892455) (lf 1892455)) (node (lf 83571943833624) (lf 7305703377987562766374) (lf 83571943833624) (lf 83571943833624))) (node (node (lf 2080595991) (lf 13690634280) (lf 2080595991) (lf 2080595991)) (node (lf 13624729795) (lf 102262635151418) (lf 13624729795) (lf 13624729795)) (node (lf 974899) (lf 999900281742016524) (lf 974899) (lf 974899)) (node (lf 14630158347) (lf 909831590682116158) (lf 14630158347) (lf 14630158347)))) (node (node (node (lf 40134926016521) (lf 774704908015599640) (lf 40134926016521) (lf 40134926016521)) (node (lf 1035923583015338118) (lf 954863188103839788) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1053955576194228418) (lf 128657088512106) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 3244321) (lf 972874286601994262) (lf 3244321) (lf 3244321))) (node (node (lf 11879456905) (lf 1026940572009267224) (lf 11879456905) (lf 11879456905)) (node (lf 7449600047) (lf 13690732596) (lf 7449600047) (lf 7449600047)) (node (lf 119311240331416) (lf 720650714552205320) (lf 119311240331416) (lf 119311240331416)) (node (lf 3424599) (lf 7674737335355692335136) (lf 3424599) (lf 3424599))) (node (node (lf 119309428007063) (lf 10469965888) (lf 119309428007063) (lf 119309428007063)) (node (lf 1515702) (lf 1035940076695896118) (lf 1515702) (lf 1515702)) (node (lf 127008828350631) (lf 972858892767887372) (lf 127008828350631) (lf 127008828350631)) (node (lf 102265051471930) (lf 972886382303821862) (lf 102265051471930) (lf 102265051471930))) (node (node (lf 8191210140627843104918) (lf 100063611633704) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125358017413314) (lf 13690912832) (lf 125358017413314) (lf 125358017413314)) (node (lf 8121147447) (lf 7674521155976508391444) (lf 8121147447) (lf 8121147447)) (node (lf 112162668757003) (lf 114361558220880) (lf 112162668757003) (lf 112162668757003)))) (node (node (node (lf 614411) (lf 1026904284635398168) (lf 614411) (lf 614411)) (node (lf 1400875) (lf 116559775793196) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 5460866824533992112136) (lf 7449731147) (lf 7449731147)) (node (lf 3260715) (lf 8560226081394077073430) (lf 3260715) (lf 3260715))) (node (node (lf 10403111059) (lf 126454307012648) (lf 10403111059) (lf 10403111059)) (node (lf 11215908654132681310224) (lf 14631403572) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14967062734) (lf 828755799051681800) (lf 14967062734) (lf 14967062734)) (node (lf 3457387) (lf 747687705479266340) (lf 3457387) (lf 3457387))) (node (node (lf 7969822190145161560200) (lf 14631469212) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 104466155389082) (lf 8634103147273783115830) (lf 104466155389082) (lf 104466155389082)) (node (lf 66527500738601) (lf 6272613637970259607564) (lf 66527500738601) (lf 66527500738601)) (node (lf 4295294987) (lf 972881984525680682) (lf 4295294987) (lf 4295294987))) (node (node (lf 2886000675) (lf 125351036977192) (lf 2886000675) (lf 2886000675)) (node (lf 927851487757353094) (lf 128657491050560) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 3162371) (lf 8560036929110215540756) (lf 3162371) (lf 3162371)) (node (lf 14630256651) (lf 118760007385150) (lf 14630256651) (lf 14630256651))))) (node (node (node (node (lf 548883) (lf 125358016593931) (lf 8560289163674697580624) (lf 548883)) (node (lf 55528894308389) (lf 126458065109032) (lf 55528894308389) (lf 55528894308389)) (node (lf 128107668906183) (lf 1035937873511891016) (lf 128107668906183) (lf 128107668906183)) (node (lf 3195149) (lf 8560199058696801173524) (lf 3195149) (lf 3195149))) (node (node (lf 81605370723245044590002182) (lf 8486322012608304431128) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1417261) (lf 1026937274816561196) (lf 1417261) (lf 1417261)) (node (lf 14027432081) (lf 972858892499451912) (lf 14027432081) (lf 14027432081)) (node (lf 3359035) (lf 8191264180520473935898) (lf 3359035) (lf 3359035))) (node (node (lf 47832447000599) (lf 14631010356) (lf 47832447000599) (lf 47832447000599)) (node (lf 1499191) (lf 7379535399074901999670) (lf 1499191) (lf 1499191)) (node (lf 15772442819) (lf 7674737322161552801800) (lf 15772442819) (lf 15772442819)) (node (lf 3416479) (lf 8560181053094384680996) (lf 3416479) (lf 3416479))) (node (node (lf 86322065875085) (lf 94562295316520) (lf 86322065875085) (lf 86322065875085)) (node (lf 860289795624386718) (lf 119860459159610) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 129207784521898) (lf 7674611223571009454092) (lf 129207784521898) (lf 129207784521898)) (node (lf 1026915279751708679) (lf 972886382974910512) (lf 1026915279751708679) (lf 1026915279751708679)))) (node (node (node (lf 1105927) (lf 128657491050507) (lf 1105927) (lf 1105927)) (node (lf 30239724199971) (lf 837764092583641132) (lf 30239724199971) (lf 30239724199971)) (node (lf 12175328513094792527882) (lf 14631469142) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 3162391) (lf 8560009908611962896406) (lf 3162391) (lf 3162391))) (node (node (lf 5435957261) (lf 981894680130682904) (lf 5435957261) (lf 5435957261)) (node (lf 95119165653132) (lf 119858981683252) (lf 95119165653132) (lf 95119165653132)) (node (lf 118761551708308) (lf 972862191034384392) (lf 118761551708308) (lf 118761551708308)) (node (lf 3342663) (lf 7674638256163890004000) (lf 3342663) (lf 3342663))) (node (node (lf 1253401) (lf 116560716070970) (lf 1253401) (lf 1253401)) (node (lf 100617327796375) (lf 1053942375476887606) (lf 100617327796375) (lf 100617327796375)) (node (lf 61029808365607) (lf 5534689831825006821388) (lf 61029808365607) (lf 61029808365607)) (node (lf 900803497418096664) (lf 792724801264680998) (lf 900803497418096664) (lf 900803497418096664))) (node (node (lf 6375596055) (lf 126450682724392) (lf 6375596055) (lf 6375596055)) (node (lf 15235375299) (lf 119859250659386) (lf 15235375299) (lf 15235375299)) (node (lf 1666396739890462770) (lf 972886380558991372) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 837769595309211702) (lf 1044939579503476798) (lf 837769595309211702) (lf 837769595309211702)))) (node (node (node (lf 79791760605864921497911300) (lf 85772108038168) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 837764092986343468) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027432139) (lf 14630715478) (lf 14027432139) (lf 14027432139)) (node (lf 3162407) (lf 118759605059606) (lf 3162407) (lf 3162407))) (node (node (lf 14027202705) (lf 1026904285978066968) (lf 14027202705) (lf 14027202705)) (node (lf 11745452199) (lf 125351036977204) (lf 11745452199) (lf 11745452199)) (node (lf 120410684874907) (lf 7674584199774221926408) (lf 120410684874907) (lf 120410684874907)) (node (lf 3514795) (lf 7674755349754201849888) (lf 3514795) (lf 3514795))) (node (node (lf 101715094446217) (lf 1026930676673052744) (lf 101715094446217) (lf 101715094446217)) (node (lf 1531963) (lf 1026937275487649846) (lf 1531963) (lf 1531963)) (node (lf 1044962122311188646) (lf 6272568601973985820684) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 10470088790) (lf 999917875672891430) (lf 10470088790) (lf 10470088790))) (node (node (lf 4362346513) (lf 116560715268136) (lf 4362346513) (lf 4362346513)) (node (lf 47833655337027) (lf 128656551526464) (lf 47833655337027) (lf 47833655337027)) (node (lf 7986798647) (lf 828750302298767380) (lf 7986798647) (lf 7986798647)) (node (lf 1026922976333217803) (lf 1044957171689521246) (lf 1026922976333217803) (lf 1026922976333217803)))) (node (node (node (lf 9887652990688889487364) (lf 6862963498122637312024) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 90068884532267569981440010) (lf 1035922479140831276) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448523) (lf 6493884492663606050824) (lf 14027448523) (lf 14027448523)) (node (lf 3440941) (lf 8560289131788860375062) (lf 3440941) (lf 3440941))) (node (node (lf 14161240211) (lf 819749700650844204) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 125358553464884) (lf 1466419) (lf 1466419)) (node (lf 14966964382) (lf 7305703361494888349704) (lf 14966964382) (lf 14966964382)) (node (lf 3309935) (lf 828759099465662500) (lf 3309935) (lf 3309935))) (node (node (lf 10404224882845061103626) (lf 14228357240) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 35738356244535) (lf 116560715317306) (lf 35738356244535) (lf 35738356244535)) (node (lf 13282196222757367775272) (lf 7674566187574735667212) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 14227406859) (lf 7674755355251759988778) (lf 14227406859) (lf 14227406859))) (node (node (lf 11476967587) (lf 112163608395816) (lf 11476967587) (lf 11476967587)) (node (lf 1035941177349128326) (lf 125352379449408) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 3227907) (lf 828759098391920660) (lf 3227907) (lf 3227907)) (node (lf 128649974513675) (lf 972891882009526342) (lf 128649974513675) (lf 128649974513675))))) (node (node (node (node (lf 1335431) (lf 14228185174) (lf 122060287098974) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 126450683002920) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638077641) (lf 14228750456) (lf 15638077641) (lf 15638077641)) (node (lf 3326221) (lf 999917874464931860) (lf 3326221) (lf 3326221))) (node (node (lf 1695889) (lf 954865385784950808) (lf 1695889) (lf 1695889)) (node (lf 26941055082509) (lf 94566053756972) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839151171) (lf 5903633718300100444168) (lf 5839151171) (lf 5839151171)) (node (lf 3244351) (lf 6493992592248802672672) (lf 3244351) (lf 3244351))) (node (node (lf 84023517438318590189256710) (lf 837769596718497846) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11437512780695877238806) (lf 981886985562439734) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1603338648727339044) (lf 7674755336560062316552) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3441023) (lf 1044953871812460580) (lf 3441023) (lf 3441023))) (node (node (lf 87971467575436) (lf 1026915279751708712) (lf 87971467575436) (lf 87971467575436)) (node (lf 175926222913568) (lf 112162669264954) (lf 175926222913568) (lf 175926222913568)) (node (lf 7449960527) (lf 7305703363693911605260) (lf 7449960527) (lf 7449960527)) (node (lf 102263641554996) (lf 8560226095687728234544) (lf 102263641554996) (lf 102263641554996)))) (node (node (node (lf 581639) (lf 1035953265466703883) (lf 581639) (lf 581639)) (node (lf 88859811084653856798556166) (lf 116559775694892) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410282221763) (lf 125358957035620) (lf 120410282221763) (lf 120410282221763)) (node (lf 3293463) (lf 828753600967917590) (lf 3293463) (lf 3293463))) (node (node (lf 3288604689) (lf 119860458881048) (lf 3288604689) (lf 3288604689)) (node (lf 3288719399) (lf 112162668757044) (lf 3288719399) (lf 3288719399)) (node (lf 12618104422856248672326) (lf 6493974564656153624584) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3293515) (lf 909828290536620064) (lf 3293515) (lf 3293515))) (node (node (lf 18143619751945) (lf 109961632350272) (lf 18143619751945) (lf 18143619751945)) (node (lf 135801968320663) (lf 981894682143948854) (lf 135801968320663) (lf 135801968320663)) (node (lf 108203214782563847118798918) (lf 6124985642184786214924) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 119856969080856) (lf 936849888703545382) (lf 119856969080856) (lf 119856969080856))) (node (node (lf 12819112095) (lf 100059853537320) (lf 12819112095) (lf 12819112095)) (node (lf 14295867587) (lf 1035930176930496570) (lf 14295867587) (lf 14295867587)) (node (lf 1859795) (lf 8560199054298754662412) (lf 1859795) (lf 1859795)) (node (lf 116560447463478) (lf 999907981276201030) (lf 116560447463478) (lf 116560447463478)))) (node (node (node (lf 83572548509830) (lf 1026906487148806168) (lf 83572548509830) (lf 83572548509830)) (node (lf 57727649128487) (lf 837764094462738476) (lf 57727649128487) (lf 57727649128487)) (node (lf 114362968260748) (lf 128650914381910) (lf 114362968260748) (lf 114362968260748)) (node (lf 3309863) (lf 972881983183503382) (lf 3309863) (lf 3309863))) (node (node (lf 1812111379) (lf 102265050841128) (lf 1812111379) (lf 1812111379)) (node (lf 1450033) (lf 112163608395828) (lf 1450033) (lf 1450033)) (node (lf 120410617757850) (lf 7010510420318724866056) (lf 120410617757850) (lf 120410617757850)) (node (lf 3457381) (lf 1044953871544025120) (lf 3457381) (lf 3457381))) (node (node (lf 119307817394313) (lf 14228750492) (lf 119307817394313) (lf 119307817394313)) (node (lf 1414164371814563866) (lf 1026920777310191670) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1908841) (lf 6125012663782550487052) (lf 1908841) (lf 1908841)) (node (lf 126454307012619) (lf 999890384124100646) (lf 126454307012619) (lf 126454307012619))) (node (node (lf 725166411895472272) (lf 1035930175722176552) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 56630687899719) (lf 128657088397376) (lf 56630687899719) (lf 56630687899719)) (node (lf 206716307161192) (lf 8560009907512451268628) (lf 206716307161192) (lf 206716307161192)) (node (lf 1053944574500093963) (lf 8560181067388035842110) (lf 1053944574500093963) (lf 1053944574500093963)))) (node (node (node (lf 112711552868493) (lf 83567179104280) (lf 112711552868493) (lf 112711552868493)) (node (lf 102815948431523) (lf 981894681472860204) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966972619) (lf 7674476113383164837896) (lf 14966972619) (lf 14966972619)) (node (lf 3244337) (lf 828753601236353050) (lf 3244337) (lf 3244337))) (node (node (lf 86321931657363) (lf 112161730035756) (lf 86321931657363) (lf 86321931657363)) (node (lf 3959873587) (lf 14630436916) (lf 3959873587) (lf 3959873587)) (node (lf 193520355377184) (lf 8191147077034557440008) (lf 193520355377184) (lf 193520355377184)) (node (lf 3391859) (lf 972874287541518372) (lf 3391859) (lf 3391859))) (node (node (lf 102814874558611) (lf 125358956576868) (lf 102814874558611) (lf 102814874558611)) (node (lf 4362592303) (lf 1035930175722225722) (lf 4362592303) (lf 4362592303)) (node (lf 128108541542600) (lf 828752500785184780) (lf 128108541542600) (lf 128108541542600)) (node (lf 125351036780555) (lf 8560289142783976652842) (lf 125351036780555) (lf 125351036780555))) (node (node (lf 12013854883) (lf 1026930672914726952) (lf 12013854883) (lf 12013854883)) (node (lf 57729259986953) (lf 1026932878649098312) (lf 57729259986953) (lf 57729259986953)) (node (lf 3318163) (lf 855785094202769428) (lf 3318163) (lf 3318163)) (node (lf 116561655423048) (lf 1044953874094161990) (lf 116561655423048) (lf 116561655423048)))))) (node (node (node (node (node (lf 155653) (lf 1035937872303685643) (lf 8560226109981379395658) (lf 155653)) (node (lf 1351717) (lf 14631403560) (lf 1351717) (lf 1351717)) (node (lf 14027399367) (lf 1026930672914841672) (lf 14027399367) (lf 14027399367)) (node (lf 3178761) (lf 1044936278552674324) (lf 3178761) (lf 3178761))) (node (node (lf 253969) (lf 1035911484024455192) (lf 253969) (lf 253969)) (node (lf 129205167055019) (lf 112161729462316) (lf 129205167055019) (lf 129205167055019)) (node (lf 5436416017) (lf 5903624711100845686792) (lf 5436416017) (lf 5436416017)) (node (lf 3424565) (lf 855785094605422618) (lf 3424565) (lf 3424565))) (node (node (lf 116558434312338) (lf 94568469954604) (lf 116558434312338) (lf 116558434312338)) (node (lf 12550824099) (lf 126458467762228) (lf 12550824099) (lf 12550824099)) (node (lf 15504023779) (lf 118759604944904) (lf 15504023779) (lf 15504023779)) (node (lf 3424633) (lf 118759605174308) (lf 3424633) (lf 3424633))) (node (node (lf 120409073901723) (lf 1053967667600113764) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911309487) (lf 981894682412384314) (lf 105015911309487) (lf 105015911309487)) (node (lf 1630363545428901930) (lf 828753600296828940) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 94562295316491) (lf 118759605272624) (lf 94562295316491) (lf 94562295316491)))) (node (node (node (lf 106663500726406) (lf 14630838358) (lf 106663500726406) (lf 106663500726406)) (node (lf 15302172834) (lf 1035953265466703912) (lf 15302172834) (lf 15302172834)) (node (lf 128107668971721) (lf 125358956970084) (lf 128107668971721) (lf 128107668971721)) (node (lf 3293455) (lf 7453178242589612261398) (lf 3293455) (lf 3293455))) (node (node (lf 1695903) (lf 8633913979596758794264) (lf 1695903) (lf 1695903)) (node (lf 1351106279510409228) (lf 8486529189186280128556) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14698569923) (lf 7674521149379438624776) (lf 14698569923) (lf 14698569923)) (node (lf 3522881) (lf 828753601639006240) (lf 3522881) (lf 3522881))) (node (node (lf 100615985504407) (lf 1026920781068402742) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015777091735) (lf 900819985864589366) (lf 105015777091735) (lf 105015777091735)) (node (lf 15369789605) (lf 8560226073697495678984) (lf 15369789605) (lf 15369789605)) (node (lf 13691314187) (lf 828755801064947750) (lf 13691314187) (lf 13691314187))) (node (node (lf 2214846487) (lf 102258474123304) (lf 2214846487) (lf 2214846487)) (node (lf 1663171) (lf 116560715776058) (lf 1663171) (lf 1663171)) (node (lf 1712305) (lf 891813890684928012) (lf 1712305) (lf 1712305)) (node (lf 14227505163) (lf 999895881682239536) (lf 14227505163) (lf 14227505163)))) (node (node (node (lf 1122313) (lf 126451891093515) (lf 1122313) (lf 1122313)) (node (lf 127005875298467) (lf 94566053478444) (lf 127005875298467) (lf 127005875298467)) (node (lf 129207314800843) (lf 1053967671358210148) (lf 129207314800843) (lf 129207314800843)) (node (lf 3277083) (lf 8560036930209727168534) (lf 3277083) (lf 3277083))) (node (node (lf 11879456909) (lf 1026904284635775000) (lf 11879456909) (lf 11879456909)) (node (lf 7449468971) (lf 1053944574500094004) (lf 7449468971) (lf 7449468971)) (node (lf 14564360344) (lf 972865489569316872) (lf 14564360344) (lf 14564360344)) (node (lf 3342673) (lf 101165808074784) (lf 3342673) (lf 3342673))) (node (node (lf 119307817394327) (lf 125354795368512) (lf 119307817394327) (lf 119307817394327)) (node (lf 9076653869361651826838) (lf 112162400550966) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135805324288199) (lf 7305577262904345001996) (lf 135805324288199) (lf 135805324288199)) (node (lf 10470088756) (lf 972881984257245222) (lf 10470088756) (lf 10470088756))) (node (node (lf 12819095703) (lf 1026920777309929512) (lf 12819095703) (lf 12819095703)) (node (lf 15369674953) (lf 1053952271081603136) (lf 15369674953) (lf 15369674953)) (node (lf 991351) (lf 118756651941900) (lf 991351) (lf 991351)) (node (lf 102258876825611) (lf 1044946176573243466) (lf 102258876825611) (lf 102258876825611)))) (node (node (node (lf 106507) (lf 819738698689347608) (lf 106507) (lf 106507)) (node (lf 57727649128457) (lf 837764096744439852) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449747535) (lf 126458467909734) (lf 7449747535) (lf 7449747535)) (node (lf 3162411) (lf 8560181045397803286550) (lf 3162411) (lf 3162411))) (node (node (lf 10403094675) (lf 10469687336) (lf 10403094675) (lf 10403094675)) (node (lf 91880723694654925561987088) (lf 109959216431156) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 778271) (lf 8191102041038283653128) (lf 778271) (lf 778271)) (node (lf 3342697) (lf 7305658340891777351716) (lf 3342697) (lf 3342697))) (node (node (lf 7969822190145161576596) (lf 128656551936106) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 102816351084699) (lf 1053962171786805302) (lf 102816351084699) (lf 102816351084699)) (node (lf 66527500754985) (lf 693631315811188748) (lf 66527500754985) (lf 66527500754985)) (node (lf 94560953106443) (lf 118759605223466) (lf 94560953106443) (lf 94560953106443))) (node (node (lf 1335331) (lf 14227603496) (lf 1335331) (lf 1335331)) (node (lf 127007083520195) (lf 8053768256) (lf 127007083520195) (lf 127007083520195)) (node (lf 210014640652350) (lf 7305658332095684329492) (lf 210014640652350) (lf 210014640652350)) (node (lf 14228185152) (lf 8560226103384309628990) (lf 14228185152) (lf 14228185152))))) (node (node (node (node (lf 286731) (lf 13691314262) (lf 999917878491463760) (lf 286731)) (node (lf 29140078370853) (lf 13691191336) (lf 29140078370853) (lf 29140078370853)) (node (lf 119311039013063) (lf 119860190183496) (lf 119311039013063) (lf 119311039013063)) (node (lf 3293449) (lf 972886381095862292) (lf 3293449) (lf 3293449))) (node (node (lf 385055) (lf 918834389742698520) (lf 385055) (lf 385055)) (node (lf 1053944579064430763) (lf 112161729740844) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 14027448521) (lf 7305577260705321746440) (lf 14027448521) (lf 14027448521)) (node (lf 3408183) (lf 1044936278955327514) (lf 3408183) (lf 3408183))) (node (node (lf 30238247673875) (lf 109961632350260) (lf 30238247673875) (lf 30238247673875)) (node (lf 169328347856932) (lf 125352379449396) (lf 169328347856932) (lf 169328347856932)) (node (lf 15772475619) (lf 972881982243979272) (lf 15772475619) (lf 15772475619)) (node (lf 3539321) (lf 972881984123027492) (lf 3539321) (lf 3539321))) (node (node (lf 981886983952621714) (lf 128653330415722) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 105015844192414) (lf 900822188109135930) (lf 105015844192414) (lf 105015844192414)) (node (lf 15772434634) (lf 828755799320117260) (lf 15772434634) (lf 15772434634)) (node (lf 116559775629323) (lf 972881984928333872) (lf 116559775629323) (lf 116559775629323)))) (node (node (node (lf 1409392645) (lf 126458468032614) (lf 1409392645) (lf 1409392645)) (node (lf 30239321546787) (lf 126451891093544) (lf 30239321546787) (lf 30239321546787)) (node (lf 8560262142083443769480) (lf 1035953272311824484) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 3227925) (lf 7674566193072293806102) (lf 3227925) (lf 3227925))) (node (node (lf 1140957193) (lf 1026904284635594776) (lf 1140957193) (lf 1140957193)) (node (lf 97318390243469) (lf 100059853537332) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311307530389) (lf 5903651732698609958920) (lf 119311307530389) (lf 119311307530389)) (node (lf 3227975) (lf 8560036935707285307424) (lf 3227975) (lf 3227975))) (node (node (lf 819738705199775878) (lf 102265050890298) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 135802102669463) (lf 119858981765174) (lf 135802102669463) (lf 135802102669463)) (node (lf 61029942616135) (lf 8560289124092278980616) (lf 61029942616135) (lf 61029942616135)) (node (lf 83566373568523) (lf 7674638259462424887334) (lf 83566373568523) (lf 83566373568523))) (node (node (lf 4228112411) (lf 14227505192) (lf 4228112411) (lf 4228112411)) (node (lf 14161600707) (lf 1026940574290968634) (lf 14161600707) (lf 14161600707)) (node (lf 811091) (lf 1044936278015803404) (lf 811091) (lf 811091)) (node (lf 125351036878859) (lf 936853188446388286) (lf 125351036878859) (lf 125351036878859)))) (node (node (node (lf 40134926082057) (lf 85772107939864) (lf 40134926082057) (lf 40134926082057)) (node (lf 1035927981061849222) (lf 981884785868062764) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1053962173398221003) (lf 125358956118102) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 3195173) (lf 855785094336987158) (lf 3195173) (lf 3195173))) (node (node (lf 14026940553) (lf 1035947771264024600) (lf 14026940553) (lf 14026940553)) (node (lf 11879702699) (lf 14227603508) (lf 11879702699) (lf 11879702699)) (node (lf 122610245066955) (lf 6493992579054663139336) (lf 122610245066955) (lf 122610245066955)) (node (lf 3490135) (lf 972886381901168672) (lf 3490135) (lf 3490135))) (node (node (lf 88520954912905) (lf 112163609083976) (lf 88520954912905) (lf 88520954912905)) (node (lf 12416630936) (lf 1053954475205410870) (lf 12416630936) (lf 12416630936)) (node (lf 135805189808295) (lf 8191020978444014092300) (lf 135805189808295) (lf 135805189808295)) (node (lf 10469507083) (lf 8191246172719034187814) (lf 10469507083) (lf 10469507083))) (node (node (lf 1318945) (lf 102258876825640) (lf 1318945) (lf 1318945)) (node (lf 125358554284226) (lf 14631403584) (lf 125358554284226) (lf 125358554284226)) (node (lf 974951) (lf 972859992816402452) (lf 974951) (lf 974951)) (node (lf 116560715268107) (lf 122060287705182) (lf 116560715268107) (lf 116560715268107)))) (node (node (node (lf 1155085) (lf 1035911484024356888) (lf 1155085) (lf 1155085)) (node (lf 58827831877675) (lf 94563771875372) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989319) (lf 5903588682303826657288) (lf 6375989319) (lf 6375989319)) (node (lf 3309867) (lf 999917874599149590) (lf 3309867) (lf 3309867))) (node (node (lf 12013723795) (lf 128653330300968) (lf 12013723795) (lf 12013723795)) (node (lf 11879702701) (lf 13691191348) (lf 11879702701) (lf 11879702701)) (node (lf 122610177917086) (lf 7453250292487068925960) (lf 122610177917086) (lf 122610177917086)) (node (lf 3162479) (lf 828755800930730020) (lf 3162479) (lf 3162479))) (node (node (lf 1269787) (lf 125358553923684) (lf 1269787) (lf 1269787)) (node (lf 102816283967642) (lf 1026920778652483638) (lf 102816283967642) (lf 102816283967642)) (node (lf 57731139051561) (lf 6493974566855176880140) (lf 57731139051561) (lf 57731139051561)) (node (lf 109960223064104) (lf 8191210146121038413866) (lf 109960223064104) (lf 109960223064104))) (node (node (lf 3422871587) (lf 126450682822696) (lf 3422871587) (lf 3422871587)) (node (lf 8486430125394151096454) (lf 14630715456) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 3187075) (lf 7453250299084138692628) (lf 3187075) (lf 3187075)) (node (lf 125351036977163) (lf 999903578263633982) (lf 125351036977163) (lf 125351036977163))))) (node (node (node (node (lf 548899) (lf 126457528238091) (lf 999913473868283984) (lf 548899)) (node (lf 29140078338053) (lf 128657088397352) (lf 29140078338053) (lf 29140078338053)) (node (lf 119310502125705) (lf 14631469260) (lf 119310502125705) (lf 119310502125705)) (node (lf 3244301) (lf 972891878654083092) (lf 3244301) (lf 3244301))) (node (node (lf 1187975) (lf 819738703118647320) (lf 1187975) (lf 1187975)) (node (lf 26941055131685) (lf 1053958872580833324) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027399313) (lf 8191020976244990836744) (lf 14027399313) (lf 14027399313)) (node (lf 3391803) (lf 999917874867585050) (lf 3391803) (lf 3391803))) (node (node (lf 47830836371475) (lf 125354795368500) (lf 47830836371475) (lf 47830836371475)) (node (lf 34638307581975) (lf 918836590779252790) (lf 34638307581975) (lf 34638307581975)) (node (lf 15772442787) (lf 972886380290555912) (lf 15772442787) (lf 15772442787)) (node (lf 3359103) (lf 972891879727824932) (lf 3359103) (lf 3359103))) (node (node (lf 88521223348365) (lf 900814488306286632) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738356162593) (lf 1026932877709574202) (lf 35738356162593) (lf 35738356162593)) (node (lf 129207784521898) (lf 972870987395973132) (lf 129207784521898) (lf 129207784521898)) (node (lf 94566053412871) (lf 8191246178216592326704) (lf 94566053412871) (lf 94566053412871)))) (node (node (node (lf 73735) (lf 14630838392) (lf 73735) (lf 73735)) (node (lf 56628540137507) (lf 94562295382060) (lf 56628540137507) (lf 56628540137507)) (node (lf 113813212455107) (lf 125358553464918) (lf 113813212455107) (lf 113813212455107)) (node (lf 3211543) (lf 828752501456273430) (lf 3211543) (lf 3211543))) (node (node (lf 2214731785) (lf 8412616101106624823320) (lf 2214731785) (lf 2214731785)) (node (lf 96768634421388) (lf 1026920777309929524) (lf 96768634421388) (lf 96768634421388)) (node (lf 47834326425623) (lf 8191047997842755108872) (lf 47834326425623) (lf 47834326425623)) (node (lf 3457353) (lf 8560081971703559094304) (lf 3457353) (lf 3457353))) (node (node (lf 18143619768341) (lf 119859250954298) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015642742935) (lf 100063611715638) (lf 105015642742935) (lf 105015642742935)) (node (lf 56631493189671) (lf 5682263784414951669772) (lf 56631493189671) (lf 56631493189671)) (node (lf 116558434197528) (lf 855785095410728998) (lf 116558434197528) (lf 116558434197528))) (node (node (lf 6375858207) (lf 128649974415400) (lf 6375858207) (lf 6375858207)) (node (lf 13758963907) (lf 8486529196882861523002) (lf 13758963907) (lf 13758963907)) (node (lf 2023651) (lf 8191246158425383026700) (lf 2023651) (lf 2023651)) (node (lf 837769590141796363) (lf 104465953570878) (lf 837769590141796363) (lf 837769590141796363)))) (node (node (node (lf 79791760605869319544422404) (lf 900805697582202904) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 22542605918217) (lf 7379535393577343860780) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724082829) (lf 1035953265466703958) (lf 114912724082829) (lf 114912724082829)) (node (lf 3211559) (lf 999900282413105174) (lf 3211559) (lf 3211559))) (node (node (lf 7674638256168252833928) (lf 94568469332008) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819226795) (lf 126450682822708) (lf 12819226795) (lf 12819226795)) (node (lf 122060489244874) (lf 738665113061720072) (lf 122060489244874) (lf 122060489244874)) (node (lf 3539297) (lf 972891879459389472) (lf 3539297) (lf 3539297))) (node (node (lf 119307280490633) (lf 1035937875927810120) (lf 119307280490633) (lf 119307280490633)) (node (lf 34638576050203) (lf 1053958873251921974) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076843046387410583718) (lf 7305586270103599759372) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 125354795655268) (lf 1044953871946678310) (lf 125354795655268) (lf 125354795655268))) (node (node (lf 10625612834976808763408) (lf 102260353220648) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 56629748359235) (lf 13691191360) (lf 56629748359235) (lf 56629748359235)) (node (lf 7986667575) (lf 7305631310497920057364) (lf 7986667575) (lf 7986667575)) (node (lf 1035930177937129530) (lf 122058139615326) (lf 1035930177937129530) (lf 1035930177937129530)))) (node (node (node (lf 1206988890464952330) (lf 8412490000317058220056) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 96218878664867) (lf 1053936877918748716) (lf 96218878664867) (lf 96218878664867)) (node (lf 14027448519) (lf 828739306377019400) (lf 14027448519) (lf 14027448519)) (node (lf 3457325) (lf 1044917584304865302) (lf 3457325) (lf 3457325))) (node (node (lf 7748434236364146507923) (lf 837764099160358956) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 126458065109044) (lf 3691421747) (lf 3691421747)) (node (lf 778321) (lf 7453277314084833198088) (lf 778321) (lf 778321)) (node (lf 3342703) (lf 7010555471708161441828) (lf 3342703) (lf 3342703))) (node (node (lf 87421711769747) (lf 14631010390) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738356244511) (lf 102260353269818) (lf 35738356244511) (lf 35738356244511)) (node (lf 15638257893) (lf 8560009903114404757516) (lf 15638257893) (lf 15638257893)) (node (lf 9060401192) (lf 8560199070791429079082) (lf 9060401192) (lf 9060401192))) (node (node (lf 12013838499) (lf 116561654906920) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 1053968763756265536) (lf 1646665) (lf 1646665)) (node (lf 3252619) (lf 7305703368091958116372) (lf 3252619) (lf 3252619)) (node (lf 9060679744) (lf 8191291226307494019142) (lf 9060679744) (lf 9060679744))))) (node (node (node (node (lf 1597575) (lf 14631469067) (lf 127557845237864) (lf 1597575)) (node (lf 88255274414891845003001860) (lf 8053768232) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14027399305) (lf 14631403606) (lf 14027399305) (lf 14027399305)) (node (lf 3162383) (lf 1044953870738718740) (lf 3162383) (lf 3162383))) (node (node (lf 1302663) (lf 837753099346460696) (lf 1302663) (lf 1302663)) (node (lf 11068262641749675245580) (lf 1026940573351444524) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5839151123) (lf 6124994647185017716744) (lf 5839151123) (lf 5839151123)) (node (lf 3350935) (lf 828752502127362080) (lf 3350935) (lf 3350935))) (node (node (lf 84023517546408279848181766) (lf 100066027634742) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015777091763) (lf 8412553067204515938358) (lf 105015777091763) (lf 105015777091763)) (node (lf 1603338648727339044) (lf 972888579313844232) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3473791) (lf 118758262554660) (lf 3473791) (lf 3473791))) (node (node (lf 86321998758028) (lf 1035922479140667432) (lf 86321998758028) (lf 86321998758028)) (node (lf 1597507) (lf 119860996030522) (lf 1597507) (lf 1597507)) (node (lf 13503516619794991923246) (lf 972874285930905612) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 102258474123275) (lf 999917876343980080) (lf 102258474123275) (lf 102258474123275)))) (node (node (node (lf 1122439) (lf 1053967664244621323) (lf 1122439) (lf 1122439)) (node (lf 88859811120685952419553286) (lf 119858310578220) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 129206375243971) (lf 126458468663398) (lf 129206375243971) (lf 129206375243971)) (node (lf 3326231) (lf 7305658333195195957270) (lf 3326231) (lf 3326231))) (node (node (lf 5436088337) (lf 1026932875427872792) (lf 5436088337) (lf 5436088337)) (node (lf 4228259887) (lf 116560715268148) (lf 4228259887) (lf 4228259887)) (node (lf 12618104422856248672278) (lf 828750301493461000) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3342667) (lf 936849888300892192) (lf 3342667) (lf 3342667))) (node (node (lf 88520954929301) (lf 13691486272) (lf 88520954929301) (lf 88520954929301)) (node (lf 7010591510958326464662) (lf 8412616117599299239990) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 108203214782563847118798886) (lf 6272559594774731063308) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 83571944390680) (lf 118759605190694) (lf 83571944390680) (lf 83571944390680))) (node (node (lf 14966595743) (lf 900819985864507432) (lf 14966595743) (lf 14966595743)) (node (lf 15369609411) (lf 1053944575440011322) (lf 15369609411) (lf 15369609411)) (node (lf 1859763) (lf 8191291194421656813580) (lf 1859763) (lf 1859763)) (node (lf 100064618528822) (lf 1044943977549987910) (lf 100064618528822) (lf 100064618528822)))) (node (node (node (lf 900803498022609030) (lf 1035913686403563544) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 57727112241161) (lf 981886984891351084) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 1035953273251348580) (lf 1695823) (lf 1695823)) (node (lf 3326247) (lf 8191210135125922136086) (lf 3326247) (lf 3326247))) (node (node (lf 1812127763) (lf 10469507112) (lf 1812127763) (lf 1812127763)) (node (lf 35737416622125) (lf 116561654906932) (lf 35737416622125) (lf 35737416622125)) (node (lf 999919527894007962) (lf 7305658325498614562824) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3539301) (lf 118757994119200) (lf 3539301) (lf 3539301))) (node (node (lf 119309428072601) (lf 13691486294) (lf 119309428072601) (lf 119309428072601)) (node (lf 1414162721943142426) (lf 1053942375477067830) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66527500755045) (lf 6272586616372495335436) (lf 66527500755045) (lf 66527500755045)) (node (lf 128653330538602) (lf 1044926380397887526) (lf 128653330538602) (lf 128653330538602))) (node (node (lf 88521290514584) (lf 1053944574500093992) (lf 88521290514584) (lf 88521290514584)) (node (lf 98530627489893313900199942) (lf 14228062272) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 206716307161192) (lf 828752501322055700) (lf 206716307161192) (lf 206716307161192)) (node (lf 102263642062906) (lf 972888582937722942) (lf 102263642062906) (lf 102263642062906)))) (node (node (node (lf 112711552966797) (lf 112160387006488) (lf 112711552966797) (lf 112711552966797)) (node (lf 129204227498147) (lf 8412616112101741101100) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966972615) (lf 972854494452875272) (lf 14966972615) (lf 14966972615)) (node (lf 3309873) (lf 7453250302382673575962) (lf 3309873) (lf 3309873))) (node (node (lf 117108257235091) (lf 116559776546860) (lf 117108257235091) (lf 117108257235091)) (node (lf 3959840787) (lf 125351037157428) (lf 3959840787) (lf 3959840787)) (node (lf 1859683) (lf 855785093397463048) (lf 1859683) (lf 1859683)) (node (lf 3424627) (lf 8191147092427720228900) (lf 3424627) (lf 3424627))) (node (node (lf 120407060603027) (lf 126458468204646) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362592287) (lf 1053944574500143162) (lf 4362592287) (lf 4362592287)) (node (lf 1925227) (lf 7010501415318493364236) (lf 1925227) (lf 1925227)) (node (lf 126452897726504) (lf 855785096081817648) (lf 126452897726504) (lf 126452897726504))) (node (node (lf 15235080355) (lf 1035937872303685672) (lf 15235080355) (lf 15235080355)) (node (lf 57729796874249) (lf 112163608789064) (lf 57729796874249) (lf 57729796874249)) (node (lf 3350935) (lf 891813891221798932) (lf 3350935) (lf 3350935)) (node (lf 109960223178824) (lf 118760544256070) (lf 109960223178824) (lf 109960223178824)))))) (node (node (node (node (node (lf 286725) (lf 1053952273028038728) (lf 999917878088810570) (lf 286725)) (node (lf 29139809902627) (lf 125358016593960) (lf 29139809902627) (lf 29139809902627)) (node (lf 14564270279) (lf 109959216545864) (lf 14564270279) (lf 14564270279)) (node (lf 3211529) (lf 101165002768404) (lf 3211529) (lf 3211529))) (node (node (lf 385041) (lf 83570937200664) (lf 385041) (lf 385041)) (node (lf 129205167022243) (lf 119860459044908) (lf 129205167022243) (lf 129205167022243)) (node (lf 1513254010252492816) (lf 6124985639985762959368) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3473717) (lf 909828290133966874) (lf 3473717) (lf 3473717))) (node (node (lf 116558702747794) (lf 100066027552820) (lf 116558702747794) (lf 116558702747794)) (node (lf 12550824083) (lf 128657491050548) (lf 12550824083) (lf 12550824083)) (node (lf 15772459235) (lf 999900281473581064) (lf 15772459235) (lf 15772459235)) (node (lf 3449251) (lf 999900283352629284) (lf 3449251) (lf 3449251))) (node (node (lf 120409073868947) (lf 125354795532388) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911309471) (lf 8412616119798322495546) (lf 105015911309471) (lf 105015911309471)) (node (lf 1630361895557480490) (lf 7305658327697637818380) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 900814488306286599) (lf 999900284157935664) (lf 900814488306286599) (lf 900814488306286599)))) (node (node (node (lf 872488965) (lf 9060679766) (lf 872488965) (lf 872488965)) (node (lf 125355869642914) (lf 1053967664244621352) (lf 125355869642914) (lf 125355869642914)) (node (lf 119311039013001) (lf 126458468597862) (lf 119311039013001) (lf 119311039013001)) (node (lf 3326223) (lf 8191048005539336503318) (lf 3326223) (lf 3326223))) (node (node (lf 1695919) (lf 837753101628162072) (lf 1695919) (lf 1695919)) (node (lf 97318390292645) (lf 8634112148975479734316) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569875) (lf 972859992011096072) (lf 14698569875) (lf 14698569875)) (node (lf 3547567) (lf 7305658338692754096160) (lf 3547567) (lf 3547567))) (node (node (lf 100615985488019) (lf 1035927980323160118) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802505339063) (lf 112162400370742) (lf 135802505339063) (lf 135802505339063)) (node (lf 15638241445) (lf 999917873659625480) (lf 15638241445) (lf 15638241445)) (node (lf 9060401163) (lf 828759099599880230) (lf 9060401163) (lf 9060401163))) (node (node (lf 4228128799) (lf 4295393320) (lf 4228128799) (lf 4228128799)) (node (lf 1728707) (lf 119859250380858) (lf 1728707) (lf 1728707)) (node (lf 15570960560) (lf 909828289194442764) (lf 15570960560) (lf 15570960560)) (node (lf 9060401204) (lf 1044931877956026416) (lf 9060401204) (lf 9060401204)))) (node (node (node (lf 40133852209157) (lf 128650914381835) (lf 40133852209157) (lf 40133852209157)) (node (lf 127005875364007) (lf 6863008545114027376684) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314768067) (lf 125358553628772) (lf 129207314768067) (lf 129207314768067)) (node (lf 3326235) (lf 7453250300183650320406) (lf 3326235) (lf 3326235))) (node (node (lf 14026940557) (lf 1035911484024733720) (lf 14026940557) (lf 14026940557)) (node (lf 4228243495) (lf 102262634922036) (lf 4228243495) (lf 4228243495)) (node (lf 119311240331416) (lf 8191075019440519381000) (lf 119311240331416) (lf 119311240331416)) (node (lf 3359063) (lf 972881983854592032) (lf 3359063) (lf 3359063))) (node (node (lf 101715094462601) (lf 126454307012672) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653868811560468630) (lf 119860459126838) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135805324288167) (lf 7453151215494289850380) (lf 135805324288167) (lf 135805324288167)) (node (lf 10469408779) (lf 8560145025396877279270) (lf 10469408779) (lf 10469408779))) (node (node (lf 14966579351) (lf 1035927976698888232) (lf 14966579351) (lf 14966579351)) (node (lf 15369674957) (lf 109959216431168) (lf 15369674957) (lf 15369674957)) (node (lf 8121147495) (lf 8560289126291302236172) (lf 8121147495) (lf 8121147495)) (node (lf 900822189115768890) (lf 118761215950928) (lf 900822189115768890) (lf 900822189115768890)))) (node (node (node (lf 221195) (lf 837753097467265048) (lf 221195) (lf 221195)) (node (lf 10920940892388331929636) (lf 900814488306450476) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 5302214727) (lf 128657491165290) (lf 5302214727) (lf 5302214727)) (node (lf 3195179) (lf 7674755344256643710998) (lf 3195179) (lf 3195179))) (node (node (lf 12013707411) (lf 14631010344) (lf 12013707411) (lf 12013707411)) (node (lf 11215841098488869093392) (lf 14228750388) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6376054863) (lf 8560036922513145774088) (lf 6376054863) (lf 6376054863)) (node (lf 3391851) (lf 7674593222366639472676) (lf 3391851) (lf 3391851))) (node (node (lf 7969822186296669536392) (lf 13691486328) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 104466155454634) (lf 119858982223926) (lf 104466155454634) (lf 104466155454634)) (node (lf 57731273269289) (lf 6051252709085342334988) (lf 57731273269289) (lf 57731273269289)) (node (lf 100059182333963) (lf 999900283755282474) (lf 100059182333963) (lf 100059182333963))) (node (node (lf 2617548835) (lf 5771886632) (lf 2617548835) (lf 2617548835)) (node (lf 127007486189767) (lf 125358956118080) (lf 127007486189767) (lf 127007486189767)) (node (lf 210014640521278) (lf 7674593213570546450452) (lf 210014640521278) (lf 210014640521278)) (node (lf 9060401216) (lf 999917877283504190) (lf 9060401216) (lf 9060401216))))) (node (node (node (node (lf 548875) (lf 14631403655) (lf 1044953874765250640) (lf 548875)) (node (lf 55528357437477) (lf 14631469096) (lf 55528357437477) (lf 55528357437477)) (node (lf 128107132035271) (lf 8486529204579442917448) (lf 128107132035271) (lf 128107132035271)) (node (lf 3326217) (lf 8191246162823429537812) (lf 3326217) (lf 3326217))) (node (node (lf 647199) (lf 981884784525885464) (lf 647199) (lf 647199)) (node (lf 1053944578930204834) (lf 116559775973420) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14027432137) (lf 7453151213295266594824) (lf 14027432137) (lf 14027432137)) (node (lf 3424567) (lf 972881983451938842) (lf 3424567) (lf 3424567))) (node (node (lf 30238650343447) (lf 13691486260) (lf 30238650343447) (lf 30238650343447)) (node (lf 169328347856916) (lf 126451891093556) (lf 169328347856916) (lf 169328347856916)) (node (lf 15504007363) (lf 8191210127429340741640) (lf 15504007363) (lf 15504007363)) (node (lf 3187075) (lf 972886382169604132) (lf 3187075) (lf 3187075))) (node (node (lf 88521223397525) (lf 819749693805658152) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015844126878) (lf 116561924276282) (lf 105015844126878) (lf 105015844126878)) (node (lf 15772434602) (lf 7305676342096147333132) (lf 15772434602) (lf 15772434602)) (node (lf 119858310512647) (lf 8560145030894435418160) (lf 119858310512647) (lf 119858310512647)))) (node (node (node (lf 2483134469) (lf 126458467762187) (lf 2483134469) (lf 2483134469)) (node (lf 30239724216359) (lf 128650914381864) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663051) (lf 126457528385638) (lf 1663051) (lf 1663051)) (node (lf 3277077) (lf 972865490508840982) (lf 3277077) (lf 3277077))) (node (node (lf 2214731789) (lf 1035911484024553496) (lf 2214731789) (lf 2214731789)) (node (lf 96768634470564) (lf 112162400288820) (lf 96768634470564) (lf 96768634470564)) (node (lf 14295916693) (lf 7453178234893030866952) (lf 14295916693) (lf 14295916693)) (node (lf 3260743) (lf 7453250305681208459296) (lf 3260743) (lf 3260743))) (node (node (lf 819742003801809030) (lf 900822190525055034) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 105015642841255) (lf 1026920777310011446) (lf 105015642841255) (lf 105015642841255)) (node (lf 61029942616103) (lf 999873891449683976) (lf 61029942616103) (lf 61029942616103)) (node (lf 837753102634795032) (lf 972874287675736102) (lf 837753102634795032) (lf 837753102634795032))) (node (node (lf 6375596059) (lf 14630158376) (lf 6375596059) (lf 6375596059)) (node (lf 15235342531) (lf 1035947773545726010) (lf 15235342531) (lf 15235342531)) (node (lf 811059) (lf 101164465897484) (lf 811059) (lf 811059)) (node (lf 9060679732) (lf 118760007991358) (lf 9060679732) (lf 9060679732)))) (node (node (node (lf 79790579942186610048679940) (lf 819740904289386520) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1035927981531652230) (lf 8412535047308448284716) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1053962173263995074) (lf 126458467762262) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 3227941) (lf 891813891356016662) (lf 3227941) (lf 3227941))) (node (node (lf 11879587985) (lf 119856968957976) (lf 11879587985) (lf 11879587985)) (node (lf 11879702695) (lf 5771886644) (lf 11879702695) (lf 11879702695)) (node (lf 122610245066907) (lf 828752500516749320) (lf 122610245066907) (lf 122610245066907)) (node (lf 3318163) (lf 8191246169420499304480) (lf 3318163) (lf 3318163))) (node (node (lf 101715631349909) (lf 109961632464968) (lf 101715631349909) (lf 101715631349909)) (node (lf 12416630936) (lf 112162400829494) (lf 12416630936) (lf 12416630936)) (node (lf 1108013067185963206) (lf 8559955859918876213260) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 109961632866376) (lf 972891879862042662) (lf 109961632866376) (lf 109961632866376))) (node (node (lf 4362346527) (lf 900822184887795752) (lf 4362346527) (lf 4362346527)) (node (lf 125358554316994) (lf 125358016593984) (lf 125358554316994) (lf 125358554316994)) (node (lf 974935) (lf 8559964871516177481748) (lf 974935) (lf 974935)) (node (lf 102263641784378) (lf 127557845844072) (lf 102263641784378) (lf 102263641784378)))) (node (node (node (lf 9887652990688889487364) (lf 83570937102360) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 90067113590792198824411146) (lf 119858310676524) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 6124949611188743929864) (lf 7449731143) (lf 7449731143)) (node (lf 3326251) (lf 1044953870872936470) (lf 3326251) (lf 3326251))) (node (node (lf 14161207443) (lf 10469965864) (lf 14161207443) (lf 14161207443)) (node (lf 11879686289) (lf 14227783732) (lf 11879686289) (lf 11879686289)) (node (lf 14967062686) (lf 8191120055436793167880) (lf 14967062686) (lf 14967062686)) (node (lf 3244399) (lf 7453250307880231714852) (lf 3244399) (lf 3244399))) (node (node (lf 10404224882845061103626) (lf 126458065551462) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 855786745484361882) (lf 900822184887844922) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66527500509225) (lf 7305631306099873546252) (lf 66527500509225) (lf 66527500509225)) (node (lf 13691314216) (lf 8560145027595900534826) (lf 13691314216) (lf 13691314216))) (node (node (lf 6644097059) (lf 128649974513704) (lf 6644097059) (lf 6644097059)) (node (lf 1035937878814244998) (lf 1035953265466703936) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 3195139) (lf 8191120062033862934548) (lf 3195139) (lf 3195139)) (node (lf 126452897726528) (lf 1044939574537420862) (lf 126452897726528) (lf 126452897726528))))) (node (node (node (node (lf 77978150488493595035746308) (lf 128656551526411) (lf 1044949470142070864) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 14228062248) (lf 55528894341157) (lf 55528894341157)) (node (lf 128106595147913) (lf 125358554316900) (lf 128106595147913) (lf 128106595147913)) (node (lf 3260685) (lf 8560226080294565445652) (lf 3260685) (lf 3260685))) (node (node (lf 1302673) (lf 837753097870065688) (lf 1302673) (lf 1302673)) (node (lf 26941055131661) (lf 116559776251948) (lf 26941055131661) (lf 26941055131661)) (node (lf 941365585509941392) (lf 8559955857719852957704) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3440955) (lf 118757591466010) (lf 3440955) (lf 3440955))) (node (node (lf 47832447049751) (lf 128653330300980) (lf 47832447049751) (lf 47832447049751)) (node (lf 11437512784544503578662) (lf 954865387798216758) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1876069) (lf 8191246156226359771144) (lf 1876069) (lf 1876069)) (node (lf 3383707) (lf 8560226089090658467876) (lf 3383707) (lf 3383707))) (node (node (lf 720662262378037388) (lf 112161729118248) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 175926223028272) (lf 1035940076964331578) (lf 175926223028272) (lf 175926223028272)) (node (lf 7449960551) (lf 8191120057635816423436) (lf 7449960551) (lf 7449960551)) (node (lf 94566053412875) (lf 8560181059691454447664) (lf 94566053412875) (lf 94566053412875)))) (node (node (node (lf 188423) (lf 14630715403) (lf 188423) (lf 188423)) (node (lf 56628540203047) (lf 900814488306352172) (lf 56628540203047) (lf 56628540203047)) (node (lf 120410416455883) (lf 128657088397398) (lf 120410416455883) (lf 120410416455883)) (node (lf 3227927) (lf 7674584207470803320854) (lf 3227927) (lf 3227927))) (node (node (lf 3288473609) (lf 900803496411463704) (lf 3288473609) (lf 3288473609)) (node (lf 1433647) (lf 1053942375476805684) (lf 1433647) (lf 1433647)) (node (lf 52232641372183) (lf 6051252706886319079432) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162443) (lf 855785095008075808) (lf 3162443) (lf 3162443))) (node (node (lf 13745439023113) (lf 1026922980091658298) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802505322663) (lf 954873084379725878) (lf 135802505322663) (lf 135802505322663)) (node (lf 61029808136231) (lf 5903624713299868942348) (lf 61029808136231) (lf 61029808136231)) (node (lf 83571944112152) (lf 891813892429758502) (lf 83571944112152) (lf 83571944112152))) (node (node (lf 10805829787) (lf 8053489704) (lf 10805829787) (lf 10805829787)) (node (lf 14295834819) (lf 8634103149472806371386) (lf 14295834819) (lf 14295834819)) (node (lf 2023635) (lf 8560181039900245147660) (lf 2023635) (lf 2023635)) (node (lf 100064618348598) (lf 936857586492899398) (lf 100064618348598) (lf 100064618348598)))) (node (node (node (lf 79791760605869320014209030) (lf 112160656261144) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727112241189) (lf 918836590108164140) (lf 57727112241189) (lf 57727112241189)) (node (lf 13758980237) (lf 125352379449430) (lf 13758980237) (lf 13758980237)) (node (lf 3227943) (lf 1044936278686892054) (lf 3227943) (lf 3227943))) (node (node (lf 1204243) (lf 10469408808) (lf 1204243) (lf 1204243)) (node (lf 12819226791) (lf 128649974513716) (lf 12819226791) (lf 12819226791)) (node (lf 122060489244826) (lf 6494001586253917896712) (lf 122060489244826) (lf 122060489244826)) (node (lf 3391845) (lf 8560226086891635212320) (lf 3391845) (lf 3391845))) (node (node (lf 119309428007061) (lf 1053952274437324872) (lf 119309428007061) (lf 119309428007061)) (node (lf 1414164371814629418) (lf 116560447340598) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1108013067185733798) (lf 7674521151578461880332) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 125354795368459) (lf 118758396772390) (lf 125354795368459) (lf 125354795368459))) (node (node (lf 88521357631641) (lf 119859250151464) (lf 88521357631641) (lf 88521357631641)) (node (lf 47834058006599) (lf 14631469120) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781943) (lf 972865490374623252) (lf 16577781943) (lf 16577781943)) (node (lf 1035930175722176523) (lf 127555697754216) (lf 1035930175722176523) (lf 1035930175722176523)))) (node (node (node (lf 95118293082253) (lf 774702706844860440) (lf 95118293082253) (lf 95118293082253)) (node (lf 102816082665643) (lf 94566053576748) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966989007) (lf 7305541231908302716936) (lf 14966989007) (lf 14966989007)) (node (lf 3178801) (lf 7453205266386399789082) (lf 3178801) (lf 3178801))) (node (node (lf 1220629) (lf 94568469495852) (lf 1220629) (lf 1220629)) (node (lf 3959857203) (lf 128657088397364) (lf 3959857203) (lf 3959857203)) (node (lf 778273) (lf 7674638242969750470664) (lf 778273) (lf 778273)) (node (lf 3482023) (lf 7305703376888051138596) (lf 3482023) (lf 3482023))) (node (node (lf 102815008792731) (lf 125354795368534) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362592315) (lf 119859250200634) (lf 4362592315) (lf 4362592315)) (node (lf 15638257865) (lf 6272631652368769122316) (lf 15638257865) (lf 15638257865)) (node (lf 14630838312) (lf 999917875941326890) (lf 14630838312) (lf 14630838312))) (node (node (lf 15235063971) (lf 109956934729768) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874311) (lf 126451891093568) (lf 57729796874311) (lf 57729796874311)) (node (lf 3260675) (lf 7674638249566820237332) (lf 3260675) (lf 3260675)) (node (lf 8053587979) (lf 8560226107782356140102) (lf 8053587979) (lf 8053587979))))) (node (node (node (node (lf 1335443) (lf 126458065379430) (lf 1044957166723465310) (lf 1335443)) (node (lf 125905692565667) (lf 125358956118056) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638143177) (lf 126457528238166) (lf 15638143177) (lf 15638143177)) (node (lf 3211535) (lf 8560289130689348747284) (lf 3211535) (lf 3211535))) (node (node (lf 1433735) (lf 981886983549173784) (lf 1433735) (lf 1433735)) (node (lf 1351106279510458404) (lf 1035947772606201900) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14698586323) (lf 6493929528659879837704) (lf 14698586323) (lf 14698586323)) (node (lf 3375425) (lf 7674584212968361459744) (lf 3375425) (lf 3375425))) (node (node (lf 84023517546408279781031942) (lf 112162401124406) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107957927) (lf 8486340043499488362550) (lf 101717107957927) (lf 101717107957927)) (node (lf 195719848542244) (lf 8191264170624869285896) (lf 195719848542244) (lf 195719848542244)) (node (lf 3539327) (lf 8560289139485441769508) (lf 3539327) (lf 3539327))) (node (node (lf 87971467526284) (lf 1053936877918584872) (lf 87971467526284) (lf 87971467526284)) (node (lf 5033746499) (lf 1026937275756085306) (lf 5033746499) (lf 5033746499)) (node (lf 1908945) (lf 8191147079233580695564) (lf 1908945) (lf 1908945)) (node (lf 9060220980) (lf 1044953872617766960) (lf 9060220980) (lf 9060220980)))) (node (node (node (lf 1237127) (lf 125352379449355) (lf 1237127) (lf 1237127)) (node (lf 88859811120685952352403462) (lf 1026915279751774252) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129207314784459) (lf 128657491918954) (lf 129207314784459) (lf 129207314784459)) (node (lf 3162395) (lf 7674593214670058078230) (lf 3162395) (lf 3162395))) (node (node (lf 5436219409) (lf 1035940074682630168) (lf 5436219409) (lf 5436219409)) (node (lf 7449485359) (lf 119859250151476) (lf 7449485359) (lf 7449485359)) (node (lf 119311307448473) (lf 7305631303900850290696) (lf 119311307448473) (lf 119311307448473)) (node (lf 3178833) (lf 118759605141536) (lf 3178833) (lf 3178833))) (node (node (lf 101715094462613) (lf 14228357184) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651925158) (lf 8486403093894271664182) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 108203214755541699262988326) (lf 6493920523659648335884) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 83570936971275) (lf 999900283486847014) (lf 83570936971275) (lf 83570936971275))) (node (node (lf 10671579287) (lf 112162400288808) (lf 10671579287) (lf 10671579287)) (node (lf 15369674947) (lf 109956934729792) (lf 15369674947) (lf 15369674947)) (node (lf 1728691) (lf 8560226075896518934540) (lf 1728691) (lf 1728691)) (node (lf 100061329932299) (lf 108864000081990) (lf 100061329932299) (lf 100061329932299)))) (node (node (node (lf 109960827576454) (lf 85772108496920) (lf 109960827576454) (lf 109960827576454)) (node (lf 26940786647049) (lf 8412553061706957799468) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436465227) (lf 1053967671760863332) (lf 5436465227) (lf 5436465227)) (node (lf 3375401) (lf 7674737329858134196246) (lf 3375401) (lf 3375401))) (node (node (lf 3422740499) (lf 109961632350248) (lf 3422740499) (lf 3422740499)) (node (lf 35737416605737) (lf 109956934729780) (lf 35737416605737) (lf 35737416605737)) (node (lf 1826911) (lf 7453232278088559411208) (lf 1826911) (lf 1826911)) (node (lf 3424615) (lf 8560289137286418513952) (lf 3424615) (lf 3424615))) (node (node (lf 119309428007049) (lf 14631403676) (lf 119309428007049) (lf 119309428007049)) (node (lf 105015911276715) (lf 100063611895862) (lf 105015911276715) (lf 105015911276715)) (node (lf 57731273498697) (lf 828747003226963980) (lf 57731273498697) (lf 57731273498697)) (node (lf 128653330300939) (lf 828759099868315690) (lf 128653330300939) (lf 128653330300939))) (node (node (lf 88521290514576) (lf 102262634922024) (lf 88521290514576) (lf 88521290514576)) (node (lf 98531217785703672605851654) (lf 14630436928) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 25233924214) (lf 7674584206371291693076) (lf 25233924214) (lf 25233924214)) (node (lf 102262634921995) (lf 8191264200311683235902) (lf 102262634921995) (lf 102262634921995)))) (node (node (node (lf 94568470151309) (lf 116558433517592) (lf 94568470151309) (lf 94568470151309)) (node (lf 129205167038635) (lf 8486403088396713525292) (lf 129205167038635) (lf 129205167038635)) (node (lf 999913480378728646) (lf 8190984947447971807240) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 3326257) (lf 8191120065332397817882) (lf 3326257) (lf 3326257))) (node (node (lf 117108525670547) (lf 119858311430188) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550856883) (lf 128649974693940) (lf 12550856883) (lf 12550856883)) (node (lf 6913040483) (lf 891813890416492552) (lf 6913040483) (lf 6913040483)) (node (lf 3252619) (lf 855785095276511268) (lf 3252619) (lf 3252619))) (node (node (lf 120409073885339) (lf 128657491460202) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228341815) (lf 102262634971194) (lf 4228341815) (lf 4228341815)) (node (lf 61030076604459) (lf 7674584201973245181964) (lf 61030076604459) (lf 61030076604459)) (node (lf 9060679720) (lf 891813893100847152) (lf 9060679720) (lf 9060679720))) (node (node (lf 12013887651) (lf 1053952271081603112) (lf 12013887651) (lf 12013887651)) (node (lf 1477237857751474246) (lf 1035944475950366792) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 3449251) (lf 936849887495585812) (lf 3449251) (lf 3449251)) (node (lf 119860190306376) (lf 8560289158177139441734) (lf 119860190306376) (lf 119860190306376)))))) (node (node (node (node (node (lf 548869) (lf 109960223457352) (lf 1044953874362597450) (lf 548869)) (node (lf 29140078338083) (lf 126457528238120) (lf 29140078338083) (lf 29140078338083)) (node (lf 15638012103) (lf 1026940575230492744) (lf 15638012103) (lf 15638012103)) (node (lf 3227913) (lf 972881983049285652) (lf 3227913) (lf 3227913))) (node (node (lf 647185) (lf 6863008534118911098904) (lf 647185) (lf 647185)) (node (lf 837765199746654370) (lf 1026932876770050092) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 114912858317001) (lf 6493920521460625080328) (lf 114912858317001) (lf 114912858317001)) (node (lf 3522869) (lf 118759605092378) (lf 3522869) (lf 3522869))) (node (node (lf 116558702772373) (lf 102265050841140) (lf 116558702772373) (lf 116558702772373)) (node (lf 837769598262853778) (lf 14630715444) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 15369789635) (lf 1044936277747367944) (lf 15369789635) (lf 15369789635)) (node (lf 3473785) (lf 1044936279626416164) (lf 3473785) (lf 3473785))) (node (node (lf 837756402579759250) (lf 1053968767111741542) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 860289795624386718) (lf 8486403096093294919738) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 13355938164155175485482) (lf 7674593209172499939340) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 900814492534374444) (lf 1044936280431722544) (lf 900814492534374444) (lf 900814492534374444)))) (node (node (node (lf 1409359877) (lf 125358956404836) (lf 1409359877) (lf 1409359877)) (node (lf 15302230181) (lf 125352379449384) (lf 15302230181) (lf 15302230181)) (node (lf 128107132035209) (lf 128657491853418) (lf 128107132035209) (lf 128107132035209)) (node (lf 3178773) (lf 828750302432985110) (lf 3178773) (lf 3178773))) (node (node (lf 927837191354318982) (lf 112160387104792) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 97318390292621) (lf 1035922480349102124) (lf 97318390292621) (lf 97318390292621)) (node (lf 981901281160872082) (lf 8191029983444245594120) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3162439) (lf 7674593220167616217120) (lf 3162439) (lf 3162439))) (node (node (lf 6715326495144419672198) (lf 1053942378832674870) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107859607) (lf 116560446881846) (lf 101717107859607) (lf 101717107859607)) (node (lf 127558718603428) (lf 1044953869933412360) (lf 127558718603428) (lf 127558718603428)) (node (lf 85772108619800) (lf 7010555472807673069606) (lf 85772108619800) (lf 85772108619800))) (node (node (lf 6375612447) (lf 109955995041832) (lf 6375612447) (lf 6375612447)) (node (lf 1859779) (lf 1026922976333447226) (lf 1859779) (lf 1859779)) (node (lf 974947) (lf 118759604977676) (lf 974947) (lf 974947)) (node (lf 14630838324) (lf 891817192172601406) (lf 14630838324) (lf 14630838324)))) (node (node (node (lf 22541666230281) (lf 85772107841560) (lf 22541666230281) (lf 22541666230281)) (node (lf 819750800901554310) (lf 819749694476828716) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 981897982156300482) (lf 126458065256550) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 3178785) (lf 7674638250666331865110) (lf 3178785) (lf 3178785))) (node (node (lf 10805715081) (lf 83570937479192) (lf 10805715081) (lf 10805715081)) (node (lf 7449468967) (lf 109955995140148) (lf 7449468967) (lf 7449468967)) (node (lf 14564262040) (lf 8560009900915381501960) (lf 14564262040) (lf 14564262040)) (node (lf 3408215) (lf 8560145022098342395936) (lf 3408215) (lf 3408215))) (node (node (lf 119307280507017) (lf 128653330300992) (lf 119307280507017) (lf 119307280507017)) (node (lf 12416630936) (lf 1026932877441138742) (lf 12416630936) (lf 12416630936)) (node (lf 128108608413863) (lf 7674512144379207122956) (lf 128108608413863) (lf 128108608413863)) (node (lf 100066028216374) (lf 7674737338654227218470) (lf 100066028216374) (lf 100066028216374))) (node (node (lf 14966841503) (lf 1053942375476805672) (lf 14966841503) (lf 14966841503)) (node (lf 116561924391106) (lf 14228750400) (lf 116561924391106) (lf 116561924391106)) (node (lf 8121147479) (lf 828744804740546580) (lf 8121147479) (lf 8121147479)) (node (lf 112162669387834) (lf 1044949475108126800) (lf 112162669387834) (lf 112162669387834)))) (node (node (node (lf 352267) (lf 116558433419288) (lf 352267) (lf 352267)) (node (lf 10920940892388331913224) (lf 112161729282092) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 6375989323) (lf 1035953266674679908) (lf 6375989323) (lf 6375989323)) (node (lf 3244331) (lf 972891878788300822) (lf 3244331) (lf 3244331))) (node (node (lf 14161191059) (lf 125354795368488) (lf 14161191059) (lf 14161191059)) (node (lf 11215908654132681342992) (lf 13690912820) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6376054815) (lf 747672312316477448) (lf 6376054815) (lf 6376054815)) (node (lf 3441003) (lf 972868789983297572) (lf 3441003) (lf 3441003))) (node (node (lf 7969822190145161576584) (lf 14228357206) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 104466155454618) (lf 8486529194683838267446) (lf 104466155454618) (lf 104466155454618)) (node (lf 66527500738633) (lf 6125039685380314759180) (lf 66527500738633) (lf 66527500738633)) (node (lf 102258474024971) (lf 1044936280029069354) (lf 102258474024971) (lf 102258474024971))) (node (node (lf 2885984291) (lf 14630256680) (lf 2885984291) (lf 2885984291)) (node (lf 127007486173379) (lf 126458467762240) (lf 127007486173379) (lf 127007486173379)) (node (lf 210014103650366) (lf 8191102047635353419796) (lf 210014103650366) (lf 210014103650366)) (node (lf 14630838336) (lf 1044953873557291070) (lf 14630838336) (lf 14630838336))))) (node (node (node (node (lf 286739) (lf 14631403531) (lf 118761215344720) (lf 286739)) (node (lf 29139809902597) (lf 125358553464872) (lf 29139809902597) (lf 29139809902597)) (node (lf 114912455614601) (lf 1026930674257133640) (lf 114912455614601) (lf 114912455614601)) (node (lf 3178765) (lf 7674755343157132083220) (lf 3178765) (lf 3178765))) (node (node (lf 647215) (lf 8412535036313332006936) (lf 647215) (lf 647215)) (node (lf 1053944579064422562) (lf 119860995915820) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 114912724066449) (lf 7674512142180183867400) (lf 114912724066449) (lf 114912724066449)) (node (lf 3522871) (lf 8191210137324945391642) (lf 3522871) (lf 3522871))) (node (node (lf 47830836387863) (lf 14228357172) (lf 47830836387863) (lf 47830836387863)) (node (lf 169328347742228) (lf 128650914381876) (lf 169328347742228) (lf 169328347742228)) (node (lf 15504007331) (lf 8560145008904202862600) (lf 15504007331) (lf 15504007331)) (node (lf 3219847) (lf 8191246171619522560036) (lf 3219847) (lf 3219847))) (node (node (lf 88521223397517) (lf 837764092583575592) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015575691422) (lf 112162668986426) (lf 105015575691422) (lf 105015575691422)) (node (lf 15772237994) (lf 7453250294686092181516) (lf 15772237994) (lf 15772237994)) (node (lf 119858311258156) (lf 7674737344151785357360) (lf 119858311258156) (lf 119858311258156)))) (node (node (node (lf 2483200005) (lf 128657491288170) (lf 2483200005) (lf 2483200005)) (node (lf 56628540153895) (lf 819749693805723692) (lf 56628540153895) (lf 56628540153895)) (node (lf 1486230763019452426) (lf 128656551641194) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 3293461) (lf 8191075027137100775446) (lf 3293461) (lf 3293461))) (node (node (lf 3288473613) (lf 83570937298968) (lf 3288473613) (lf 3288473613)) (node (lf 96768634470540) (lf 116560446799924) (lf 96768634470540) (lf 96768634470540)) (node (lf 14564368533) (lf 7674539163777948139528) (lf 14564368533) (lf 14564368533)) (node (lf 3293511) (lf 7305703374689027883040) (lf 3293511) (lf 3293511))) (node (node (lf 819742003734659206) (lf 112162669559866) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015642841239) (lf 1035927976698970166) (lf 105015642841239) (lf 105015642841239)) (node (lf 57731273252903) (lf 1044909887723470856) (lf 57731273252903) (lf 57731273252903)) (node (lf 83571943931928) (lf 8191147093527231856678) (lf 83571943931928) (lf 83571943931928))) (node (node (lf 4228112407) (lf 125351036878888) (lf 4228112407) (lf 4228112407)) (node (lf 14161633475) (lf 1053962172055240762) (lf 14161633475) (lf 14161633475)) (node (lf 679987) (lf 7453376395475658784780) (lf 679987) (lf 679987)) (node (lf 8053489675) (lf 999903583229689918) (lf 8053489675) (lf 8053489675)))) (node (node (node (lf 79791760533807327459983364) (lf 837755302798901272) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486322024707295297670) (lf 8633895976193365557292) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053962173398212802) (lf 128657491050582) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 3309861) (lf 936849887629803542) (lf 3309861) (lf 3309861))) (node (node (lf 14027071633) (lf 8486529178191163850776) (lf 14027071633) (lf 14027071633)) (node (lf 12819243183) (lf 14630256692) (lf 12819243183) (lf 12819243183)) (node (lf 122610245001371) (lf 7305649318299359805448) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490145) (lf 8560181050895361425440) (lf 3490145) (lf 3490145))) (node (node (lf 119307817394325) (lf 119860190478408) (lf 119307817394325) (lf 119307817394325)) (node (lf 1515672) (lf 119860995997750) (lf 1515672) (lf 1515672)) (node (lf 1108013067185963174) (lf 666609718046916620) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 14228357255) (lf 8560226090190170095654) (lf 14228357255) (lf 14228357255))) (node (node (lf 4362346521) (lf 112162668757032) (lf 4362346521) (lf 4362346521)) (node (lf 1630279) (lf 126457528238144) (lf 1630279) (lf 1630279)) (node (lf 974903) (lf 7453178241490100633620) (lf 974903) (lf 974903)) (node (lf 119859250782266) (lf 14497022062) (lf 119859250782266) (lf 119859250782266)))) (node (node (node (lf 1206973497100812292) (lf 774702702281457688) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 90068884478223274941366282) (lf 1026915279751872556) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449862223) (lf 6272523563778688778248) (lf 7449862223) (lf 7449862223)) (node (lf 3391789) (lf 118757323030550) (lf 3391789) (lf 3391789))) (node (node (lf 12013756563) (lf 94568469397548) (lf 12013756563) (lf 12013756563)) (node (lf 97318457409680) (lf 14631469108) (lf 97318457409680) (lf 97318457409680)) (node (lf 122610177917086) (lf 828759097586614280) (lf 122610177917086) (lf 122610177917086)) (node (lf 3285391) (lf 972870989006585892) (lf 3285391) (lf 3285391))) (node (node (lf 1270031589404983306) (lf 128657088807018) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 1564735) (lf 112162668806202) (lf 1564735) (lf 1564735)) (node (lf 13282128667113555558440) (lf 7453205258689818394636) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 14228185128) (lf 7453376411968333201450) (lf 14228185128) (lf 14228185128))) (node (node (lf 11208532131) (lf 8053588008) (lf 11208532131) (lf 11208532131)) (node (lf 1035941177416278150) (lf 1053967664244621376) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 3219847) (lf 8560054943508725055508) (lf 3219847) (lf 3219847)) (node (lf 128651921014848) (lf 972888583474593862) (lf 128651921014848) (lf 128651921014848))))) (node (node (node (node (lf 1204359) (lf 13691191307) (lf 1044957173837004894) (lf 1204359)) (node (lf 55528894275589) (lf 125351037157416) (lf 55528894275589) (lf 55528894275589)) (node (lf 14564335817) (lf 126458065944678) (lf 14564335817) (lf 14564335817)) (node (lf 3293453) (lf 936830093736149012) (lf 3293453) (lf 3293453))) (node (node (lf 1433745) (lf 918836588765986840) (lf 1433745) (lf 1433745)) (node (lf 24741897609229) (lf 119858310856748) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 666607519023661064) (lf 1728595) (lf 1728595)) (node (lf 3522875) (lf 6125057710773940551712) (lf 3522875) (lf 3522875))) (node (node (lf 84022336846697872777953286) (lf 10469965876) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11437512784544503578646) (lf 837769592020877366) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 195720049893474) (lf 8560181037701221892104) (lf 195720049893474) (lf 195720049893474)) (node (lf 3408255) (lf 999917875538673700) (lf 3408255) (lf 3408255))) (node (node (lf 87971467575444) (lf 119858310512680) (lf 87971467575444) (lf 87971467575444)) (node (lf 175926223028256) (lf 1053954475473846330) (lf 175926223028256) (lf 175926223028256)) (node (lf 61030076833839) (lf 7010555458514021908492) (lf 61030076833839) (lf 61030076833839)) (node (lf 100064618266676) (lf 972891880533131312) (lf 100064618266676) (lf 100064618266676)))) (node (node (node (lf 319495) (lf 1035953267681312868) (lf 319495) (lf 319495)) (node (lf 88858040197222780681601030) (lf 112161729183788) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129206509478091) (lf 14228062294) (lf 129206509478091) (lf 129206509478091)) (node (lf 3277079) (lf 972867689532129302) (lf 3277079) (lf 3277079))) (node (node (lf 5435957257) (lf 112160387285016) (lf 5435957257) (lf 5435957257)) (node (lf 3288719403) (lf 900822184887795764) (lf 3288719403) (lf 3288719403)) (node (lf 65426780905495) (lf 6125039683181291503624) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195211) (lf 891813892027105312) (lf 3195211) (lf 3195211))) (node (node (lf 18143619768329) (lf 102265051349050) (lf 18143619768329) (lf 18143619768329)) (node (lf 135802505322647) (lf 900819986804178998) (lf 135802505322647) (lf 135802505322647)) (node (lf 65427854647335) (lf 6051198665889813790732) (lf 65427854647335) (lf 65427854647335)) (node (lf 83568655269899) (lf 909828290939273254) (lf 83568655269899) (lf 83568655269899))) (node (node (lf 10805829783) (lf 837769590141796392) (lf 10805829783) (lf 10805829783)) (node (lf 15369576643) (lf 1026922977675739194) (lf 15369576643) (lf 15369576643)) (node (lf 2023603) (lf 891789699415851020) (lf 2023603) (lf 2023603)) (node (lf 900819990092513334) (lf 118760544862278) (lf 900819990092513334) (lf 900819990092513334)))) (node (node (node (lf 110511187435657) (lf 119857237655576) (lf 110511187435657) (lf 110511187435657)) (node (lf 26940786663433) (lf 954865387127128108) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027432077) (lf 126451891093590) (lf 14027432077) (lf 14027432077)) (node (lf 3260711) (lf 101165136986134) (lf 3260711) (lf 3260711))) (node (node (lf 1543675923) (lf 100066027552808) (lf 1543675923) (lf 1543675923)) (node (lf 855780697969082534) (lf 8053588020) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 122060489179290) (lf 828753600028393480) (lf 122060489179290) (lf 122060489179290)) (node (lf 3424613) (lf 999917875270238240) (lf 3424613) (lf 3424613))) (node (node (lf 101715631349897) (lf 109961632743496) (lf 101715631349897) (lf 101715631349897)) (node (lf 1414164371814629402) (lf 119858981945398) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1108012517094375590) (lf 972859992279531532) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 126454307283046) (lf 8560289140584953397286) (lf 126454307283046) (lf 126454307283046))) (node (node (lf 88521223381137) (lf 1026922976333217832) (lf 88521223381137) (lf 88521223381137)) (node (lf 56630151028807) (lf 125358553464896) (lf 56630151028807) (lf 56630151028807)) (node (lf 16577773750) (lf 8191075026037589147668) (lf 16577773750) (lf 16577773750)) (node (lf 1053944576446644282) (lf 972886383914434622) (lf 1053944576446644282) (lf 1053944576446644282)))) (node (node (node (lf 112710479126669) (lf 837753097467363352) (lf 112710479126669) (lf 112710479126669)) (node (lf 129204361732267) (lf 918844286689673260) (lf 129204361732267) (lf 129204361732267)) (node (lf 13893198023) (lf 7453115184498247565320) (lf 13893198023) (lf 13893198023)) (node (lf 3211569) (lf 7453223280784909303834) (lf 3211569) (lf 3211569))) (node (node (lf 1243006692703223812) (lf 900814493943660588) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 3557187603) (lf 14228062260) (lf 3557187603) (lf 3557187603)) (node (lf 6376005665) (lf 972874285662470152) (lf 6376005665) (lf 6376005665)) (node (lf 3359091) (lf 7674638258362913259556) (lf 3359091) (lf 3359091))) (node (node (lf 120407194837147) (lf 10469965910) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362592311) (lf 1026922976333267002) (lf 4362592311) (lf 4362592311)) (node (lf 15638241481) (lf 6493992581253686394892) (lf 15638241481) (lf 15638241481)) (node (lf 125353386082344) (lf 1044953872215113770) (lf 125353386082344) (lf 125353386082344))) (node (node (lf 11476983971) (lf 119860189790248) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453641) (lf 128650914381888) (lf 44535120453641) (lf 44535120453641)) (node (lf 3293443) (lf 8560081965106489327636) (lf 3293443) (lf 3293443)) (node (lf 112163608911944) (lf 999917877820375110) (lf 112163608911944) (lf 112163608911944))))) (node (node (node (node (lf 1597587) (lf 126458065109003) (lf 1597587) (lf 1597587)) (node (lf 11544076450) (lf 126458467762216) (lf 11544076450) (lf 11544076450)) (node (lf 14564270217) (lf 128656551526486) (lf 14564270217) (lf 14564270217)) (node (lf 3244303) (lf 1044916484793237524) (lf 3244303) (lf 3244303))) (node (node (lf 1695879) (lf 8412553050711841521688) (lf 1695879) (lf 1695879)) (node (lf 1351106279510458380) (lf 1053962171115716652) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14295916739) (lf 828744803935240200) (lf 14295916739) (lf 14295916739)) (node (lf 3408193) (lf 8191093047033168429088) (lf 3408193) (lf 3408193))) (node (node (lf 87421443301523) (lf 116560447635510) (lf 87421443301523) (lf 87421443301523)) (node (lf 101717107957911) (lf 8633913996089433210934) (lf 101717107957911) (lf 101717107957911)) (node (lf 195720049893412) (lf 972891877848776712) (lf 195720049893412) (lf 195720049893412)) (node (lf 9060024331) (lf 999889284612472868) (lf 9060024331) (lf 9060024331))) (node (node (lf 1302559) (lf 94566053412904) (lf 1302559) (lf 1302559)) (node (lf 5570617411) (lf 1035944475010842682) (lf 5570617411) (lf 5570617411)) (node (lf 1908913) (lf 8560081960708442816524) (lf 1908913) (lf 1908913)) (node (lf 4295393291) (lf 118759067861040) (lf 4295393291) (lf 4295393291)))) (node (node (node (lf 1368199) (lf 1053968763756265483) (lf 1368199) (lf 1368199)) (node (lf 100617059360931) (lf 1035922479140732972) (lf 100617059360931) (lf 100617059360931)) (node (lf 120410416439491) (lf 14631469176) (lf 120410416439491) (lf 120410416439491)) (node (lf 3195163) (lf 972868789043773462) (lf 3195163) (lf 3195163))) (node (node (lf 9731940489) (lf 112160387563544) (lf 9731940489) (lf 9731940489)) (node (lf 3154468903) (lf 1026922976333217844) (lf 3154468903) (lf 3154468903)) (node (lf 14564360392) (lf 7453205256490795139080) (lf 14564360392) (lf 14564360392)) (node (lf 3211601) (lf 999900283084193824) (lf 3211601) (lf 3211601))) (node (node (lf 119307280507029) (lf 10469687360) (lf 119307280507029) (lf 119307280507029)) (node (lf 9076653869361651925142) (lf 900819989085880374) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 128108608643271) (lf 828743704692031500) (lf 128108608643271) (lf 128108608643271)) (node (lf 10470088744) (lf 1044936279760633894) (lf 10470088744) (lf 10470088744))) (node (node (lf 12819095707) (lf 116560446799912) (lf 12819095707) (lf 12819095707)) (node (lf 14295867593) (lf 1026930672914726976) (lf 14295867593) (lf 14295867593)) (node (lf 135255098540210) (lf 999917873928060940) (lf 135255098540210) (lf 135255098540210)) (node (lf 1026920777309929483) (lf 118760813297738) (lf 1026920777309929483) (lf 1026920777309929483)))) (node (node (node (lf 109961364447366) (lf 774702701744554008) (lf 109961364447366) (lf 109961364447366)) (node (lf 57727649128485) (lf 8486340038001930223660) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436465223) (lf 125358956281956) (lf 5436465223) (lf 5436465223)) (node (lf 3457321) (lf 972886381230080022) (lf 3457321) (lf 3457321))) (node (node (lf 5570224147) (lf 13691486248) (lf 5570224147) (lf 5570224147)) (node (lf 26941055115281) (lf 119860189790260) (lf 26941055115281) (lf 26941055115281)) (node (lf 778327) (lf 7674593206973476683784) (lf 778327) (lf 778327)) (node (lf 3457383) (lf 1044923081863004192) (lf 3457383) (lf 3457383))) (node (node (lf 6789122479188201341064) (lf 125358017052772) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105015911276699) (lf 1026940574022533174) (lf 105015911276699) (lf 105015911276699)) (node (lf 57731273498665) (lf 7305604284502109274124) (lf 57731273498665) (lf 57731273498665)) (node (lf 10470088824) (lf 972874287944171562) (lf 10470088824) (lf 10470088824))) (node (node (lf 88521290481808) (lf 109955995140136) (lf 88521290481808) (lf 88521290481808)) (node (lf 98531217821735768226848774) (lf 125351037157440) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7449862207) (lf 6494001592850987663380) (lf 7449862207) (lf 7449862207)) (node (lf 109960223064128) (lf 8560199081786545356862) (lf 109960223064128) (lf 109960223064128)))) (node (node (node (lf 112160656195725) (lf 119856968400920) (lf 112160656195725) (lf 112160656195725)) (node (lf 102816082649251) (lf 900814491527741484) (lf 102816082649251) (lf 102816082649251)) (node (lf 1712209) (lf 8559919828922833928200) (lf 1712209) (lf 1712209)) (node (lf 3375413) (lf 8560054946807259938842) (lf 3375413) (lf 3375413))) (node (node (lf 117108525703317) (lf 1026915283510263852) (lf 117108525703317) (lf 117108525703317)) (node (lf 12282388643) (lf 8053768244) (lf 12282388643) (lf 12282388643)) (node (lf 7181475939) (lf 909828288926007304) (lf 7181475939) (lf 7181475939)) (node (lf 3375481) (lf 891813892295540772) (lf 3375481) (lf 3375481))) (node (node (lf 102815008776339) (lf 14631010424) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228341791) (lf 954873084648161338) (lf 4228341791) (lf 4228341791)) (node (lf 1630363545429098570) (lf 972867688861040652) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 8053391371) (lf 909828291610361904) (lf 8053391371) (lf 8053391371))) (node (node (lf 15235113123) (lf 109959216431144) (lf 15235113123) (lf 15235113123)) (node (lf 1477237857281687560) (lf 116561655300168) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 3547567) (lf 118759605043220) (lf 3547567) (lf 3547567)) (node (lf 1026930675263766600) (lf 999907976310145094) (lf 1026930675263766600) (lf 1026930675263766600)))))))
set_option maxRecDepth 524288 in
private def p34716 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18d48ae8116a3130a44172509b8d4e180a30dc0912136186a2fcc03300d217e48b451878c7e1aa28c2d0670aad103601f840d0a8e0fba8c1c39d22bd460626f8c4ea1c3438404850b5857e42d28bfc6a90d6f1c3c35b517d8596029a8bdc0330122186c386860300a200148a9517985da029a874c09121d204628bbc0c322e545d65cb8595172945ce01f82cd014d45be0d5806522dd45c618990c4a2df036c1899108a2cf459c227516d804a01c28b4c45d00660e748b4516b806645a61fb83dca2b302d4235852f22b145968b28090a2cf006c05350bfa17e02428b2c61f0c0e0142312c6250121130625784c0827f12bc09f84c8a2c700cc09b8118a2c315cc111515f8afa10c28aec311048d456e30386c0a2b3098c1fc85f3806617ca8abc61b012145561a98a50a2a742e411c46f98e221be42d846178c2e19628a8c375136d453e0198253005201328a6c4570929452e09b80b304ae0ae486250f387260ba2862c03321e61b3432c8237001e001486250f38066182c31c90f2a1c3438411d514981b606a40338353062605b489b90eb0c81432600a8091219217b2095c03d0255451e0f882ae8d631a6c35845fb8bf602428a2c2a9228707c410f461d8c3a02428a0c35321970244865816ca27f44941cc464981860bba0e9c64903a543660f790d8a27b05341a7513b806602ac036804f2273181c309513781b6045a136c35304d9423e01f908ea26b0b3c1c6513380ce09b2898c2dd073144be1ba8394a25b1c5c349c7110d2544ae3778668a2531b0c34d861887d3010423983a107d119ae33586178d9a185a893c0c305560bba892c7030d4117de36685f6a2470b34123465f8dea197a02cc09501360162856c03d01c204aa847c2cd2159176e2e185da8d23423c34847038e0a1c0a311c62301214486099830ca23f0bd4186511d872a18063008690a237173426f85e4a2330bd41855117837e0e4288ac55b2071444e17c837d06ad437e06090de8e271c5438990a0a22302fc03e510f83de087a883c2f5220d1996137809121921992331c70d0cc544360f485350479195637e86548c931924303c6fd0c0d43f601b825721f9442e09b81d2a21300d404890e90239441e185908506ad441638a8690a207033c0ef510181460e42878c30b213e176a308d0f10c2143fe33290f1a1e20b9287ec027009943de3878610a16742cc17250e78e1e1992870d0e70ca9194601b90f68bf7186c386860e8bf31ac404885fb0c4917ae32886590bd617e430186af21c11aae30f80908be7024430d861f0bd617cc30186ab21c3438402850fb8dfa1aaa87cc6590d9a1aba87bc1e9047143d61ce84b507c143ce0268003022d0b8e03682e30c2243c63878676a1df11c405350eda1d20242872d0e5012143ae37e8634a1d318d4873c6fd0c3d4396310905f022d438e048862305ce19ee2fc867aa1c3001c1ee4a3f8b2a28fa86fc19300f918c638686308bdf00d42f750dd8262016286dc035005202cc09b90b1809a02448588602a1b30b5401f8321048d435e3778642a1ab16544ec50c1a1821942869c1a9022d43463868650a19f00ec02c463f8e1e18fa866c1f1051d1a9e38686a6a19718fc864c70f0c3942fe85f8622a18f025417745ef81b6024430e85ef0c7e05ba31bc6370dde195a862c117009a430e31890c18e1a180a314c70f0c5142fe11b90bd8bf2196285dc7170dcb1c4437250b98cb202442fc8622a16f0b4c14550b583d208da859c0910cea42c6386861aa15f00fc16a90ad83de091a02fc03b00bd42ae81785d8a15301041d083eca067008410f438b8b8640ca1c4c38b01420e22347c0a3071917fe2ff868ea10b421434850a783f207ec2df50a58b8a15842ec50a381ea0582850c5c30bc942068408690a13f1c04340c7110d0117f638185fd0d420e5284ec2d90729426e2f586bd0909426606781dca12f071c1c680a509e1425682c80228c03180434e50938b9e1792848c1cf072d423e300869d072d423634e86898e2a1a22845c1d7211303fc0cb46838d060e5c2fe86a0a10f1c4c842c7150cfd3fee1ec8ffaa107044418b46fb8df616c2840c7150dfd41fe06682ee8d1b17f434683168d8b1c54362507d86ce0da41818288a0f71c14341507985a60a1a83bc2d1051141d62e78377062941ce00f83c6a0e307cc0f8836aa0df0d9c1b581f120db0b4c144506b8076032402c5069807610a402f50478752411a833c4770752113a832cd1f07ea344a831c095013213aa0a5c04107d1016e01d80c70296016a830c6ad20bf1bbc31b505d8a7e150c2df505b813e008a82cc1f303ea16fa82bc04108ee0fa282ac479089d414e07384a6a0a306ec2754105803e04120abc0c70076055c02c504f829e13220f0c093013607720edc1e1012a076a213c03b084e0172826c0a103b9412e01d80c900b9412601d842100b9411e23b8446a07f0e8c81f44ed88e6010420183a107d513a627680a309d1411601d80cb08360172821c1bb08ea13ba820c03b0196106c02d503f88a240f62388446881f11cc20783e8a07707dc14350398bb6146481bc7010dab1c4436a503581ce03c40cb50338bb640c62f1902f8dfe40b638a8712a057171c2ee502981e20622813c5c90bb9409624f84a10045408e2ee85a90615408617c837106a9407e0fb82d1049d) (ReplayFast.packedGroup 6 0x16041b791db84d20d921afc38d06be476a934c0c30101499e83d86a0a4cb0df4813902f0bc9498e03d819ca4c313f428c525f8ad2176292ec0e3030d496e1b7911a90870b4c1c747598eb2210a928c3a907d520fe2ac851710731b5c373482d818a020240fc45510270e8c1e34803893a12c23acc7590fab1c0491c4759a4a220e43728759243a20fa3acc6930daa494441c806500ce20b44098759103e10f492d84d902fa0efc3ea880306b6159c2d68516a4b71274416525986ea0d62928d251103d495e03d817d033549562829253887a162a928c3c51025493e1798377062d49361d283c6a49705f4924c43d09b1491e34a907b223d491613e836aa48714142c55241887a134a91fc17d09a948f62848022a4771c242ee52398b86177291bc2d3071948d638085dca46714242838022a4631274269517985d645e2917d125072d48b63819026a45703fc258522986de0e5a913c27d0b1948960aa8196a44709f41b2522185ea0d6a90fc1f1051148760348067242d486e38186e6a4331c0c2ee521789fe161288bc2d306c2445a90ac0370d5e43ec85e92138d56002c11c521180d211a43684e8f8182029a72dc3a1080a052a710ce210352396a710d2111c4206c47475211835e06ac0d98e249cb706b40d58e5aa41f098c906c39d07f2482e1ee909ba1360142904c1bb019e17ea903c035096a1c34830811ca40b00ac01a80ad00da1bf4318860ea4070aec1c98380a403142c2c551ffa136013a8fec1bd01d2061a8fdc4cd205147e6295859aa3ef0b3c17751f5819241228f9c393034a074a8f8c1af0626045a2fbc5f7047142fe0328037058a06ac85f51ef8326076a8f6c42500c1468e28991a2875b11d427843ab875a0eac2df51eb87f214bc02990c1a18208e289bc313226e18dc11b51e9a2a60f1a8f3c2cf20fd47968388222a3c707948a791e1a18208da203c40707d5477e01e81c3014d477689c806ea3b747541c651d9828a41aa8ebc0a5092947561c782fd06d5474e16781c70ddd0b8e0f3826f05c608628e8d15307950cbe19b832f0b7d473e23d83f0a39b0ae4296859aa39714142c851c98c56184a8e3c62901ed47161d0847b0295470e31e816ea2af00940559156a3830bd41aa51bf883e017a8dec311070d46ee239814aa3730c2c340869f072946de203814aa36b18dc11e4015a0be00528d9c473092946c61d0814aa35f0c441a451ad80420f228d5c6d10c4a180c35880512353001c1ed5199896a04728c1c3a107e145be1488080a2db14a41f8516b8c0e01428b1c3a1080e0f2a8afc525079545761a88386a2b3031422b8080a2af01b4335826ea2a70e9c1d285bea1ff013486190d28c9b0adc14981e721fe09ba171c64d0ccd00b615c8251015e00b414c82e2a297033c24a513b81c204a2308c61100d90d0e1f984c686770cec2db8342a1f343e41ee461f807e187a2f7c1ad0bdd0b8e03182e280e3018c038510d806e454a870c03721c143d615c91588bf311942fc45eb807217aa86dc1a321b509b6033826ca1e70aec879492b80d2457a38ac06923051c46162916e8e1f00e4886470d88ce43d2382c06322751bf60d191988c4300ec31046fb8082457237bc04112551bd60d191628de7068c8a546f188be45aa375c06322d901460198050809b00cc02640538066014a027c033009d01560198054846f00dc11b426f80ce09ba0b7c06502dd05c6032817087bb00e41ee406d80c601b21edc03907b50f8601c83e087bf00e41ef423d806e08f211cc037047108ee01b823a823b00d408e4119806a046208dc0350235045e01a8116885f01a4217406f80c601ba039c06300e509c60338270886301a421846e98e0a1bea36ec7050db91b2638286c88daf1c1436b466f8e2219ba2f8c6fd0be11b8637e86e08c9b1bf4326462b8dfa18aa368c70d22ad17a638685e88d6b1c3437546a58e1a1ad2351c6a50d451a5e35286968d0f1a9434346618d4a1982367c6d10d9d1b2e36886ca8dc71bd437446df8dea1b7a359c6f50d651b6637a86d88b631c542d8469b8d361bca366c69b0dc51b0e34d86c28c9f1b34378464b8d9a193a2f6c70f0bd917d6387864a8b631bdc2d840158bea00522f8c5f1002917b62f680148bd317a400a41d3816600cc0e950b5806e42d2869c0db006a434a0b6c1a102d9469e05f90ce881b11cc2065123807e448a207c041081d091e01f8246849f00fc127424b807e092a124c03f0491093601f824c87d701041f54127807a049a097c03d025d018601d8060825300f409443ed80820fb21f7c04107dd415e1d49056884f032c213501f807e407a0e9c1d300994696148821e82db019406c816ca347144401151a18d0a19ce37a8672a1fb02d487e519f836e04b601e812ca33b094417250dd817e00ec86e5137835600dc189913687e301041f8512b837613c2321d12b0c852a5e26f8a968d771a6c35d463d8e1a18f28cdd0b90479196603180af053200b403645f7802a17dc32c519981ae04cc08b519783821bba8cac0e30045464e1089038a32307bc111518f824203ca8c6c1ef0441017601d805ca31711ec2ab46218aea0172048c6210121452601b9148a2bb105402e492b81a2246623980a68ddf03442fdc475014d01c62fd80708c6b24641bb892a8c5b1bbc316461f80660244019861f0dfa)) (q (ReplayFast.packedGroup 6 0x1cce031802500de184c307860721d61b44026822d022d18b6241816d194e1ccc0988041004e035c9aa93691b6600fc0208f4b004e027407b862d0c12453c87e8f0f224e3e4a399cd0d194e05b41f9809f0136010401e84c72372397c70584eb026a200c3994d0d8136024c6868f2b829a077a686c09f013634340aa84f1237116be2d785a90971343607a8ca707f605b41f984c71e561cec39a85c70bb61c0437f86810d8a1ca418685af09713376020803d1c5204d46e94cd5a5ce176a659c71f0da1329e0b68c7d807601049aa8d148e47133c277448187e612fa0b6c16d26aa4d720b6c3f70902120c1f9809f013600f401d80310b3e05b46598cd509e234946828ca719f2131c25f84a9026205540ad84d31926331406b81a30e4631f469682bd21c931f604e809b06220e3c68647238076018c391845518f9335604d8093007e00f401d803119c2335c6718c9b19ce335426782bd19ba01a41ce842f0d7618940d18cb722ff056c0ef4d1da2fe10ba676c375214132ce1f9848309020fdc2cf816d013e026c01d84f11a4a135425484be82db027c04e809b007e00f401d8031003600642778d251a0a338c6538d2d19f20b1c29a9375196601940d4861d0c4a18fc34d859b0af6113c68e82df19da131c147815502b60d44649816d19894dd601d803f013e026c2778ce31a5a14d4163803d194e00c400b8189098e04c40aa815b033a324c662930701ae068c68e806905be43946768311222e34329b9c155098d4dc6875811aa6df1c049b6c68106154b4696885daa6d7085428f534d8136024c09881df26994da603791c9a39203da9b3c72521d11b1e36a86c6a6cb010401d8cfd07ea341a645c041007632541fa8c8aa417004c002920aa6c7010401d8cc707ea32f29b0c041007615941ec8d16a6bf0ddc7d7534d807a00ec9a6410b821a042c864535d808200ec9ad8ffd07f634529adc3f707ea34aa8dcc041007634941fb8ff69e57010401e83f71cbe04dc7654235a29e180c11a86d09e530bcc8dc4ee39dc609747944ee5807e00ec66f8ee504ba3caa9acd2c906154d5e0208ff10a6a403a9aac09f26a7026c2785351807634929a6ce27269a322401e803b269f04cc64f534d807a389c01d8cba9c4f389c09b81391b8d389e6e881351c4d4d2e11e863702394d2600b8102a68f04dc75f53458136024c0ef5343807a00ec6538cc50266324a686c03d0076329c1898d0ca03b3ffc7ab8f4b0a563d627ffd01d1ffa14b47ff501d8a5e14d480e534186ee424c1ca933f8d461c7299ec17d032d4cee020803f07f2096c7a35339996e096465c533784b6098c7505335854a0bba6fbcdf7190e096c6ef5333807e00ec99993351dca096c6685335807e00ec12a826119bd4cce01f803b1a463d3c1298f14a66300fc01d8cd71e4a0974770532f84ae094c778532d807a00ec7278d01026e3aea995c041007e154e2818552a653010401d8cfd04ae3df2993c01904454c9630486ad07ee0f6c003804ea64716242a65203834a480a990c2b924294c7e15c910c8bd717ac11c508da11a0e5a98ec5b90b7a080298dc0ef01ca065a98cc28f262f0bf41b35315837a051c094531383ca4c461638238a2d745ac360530f817e0182986ceb304ae3aaa985c0a30132050c0ef53098a161532983c455260b0e8c2235303857a02bc35544cd899a062a980d0a7048d1ae6218859b0c9e1ae2335c2b70cd54bfe01a81b10c454bf6060818f00f94bee1d885be827704ec09452f9857e08f297bc2cd054e07dc144525d8322497297ac1af02394bce05f805c9de700e429a82df80d215f40f482df04723bcc32d42df85be19b6137866d1de71a6c2cd42df85be3bcc2cd52f1839e4bbe91785daa5db05ac21684d6a5d704a41a252e9807e029a973c7010daa145a972c5c50bb14b8e27f8516a5c306e494452df8a0a09dc2c652dd886e116296dc07b055d4b661db8022a5af0ddc1cb52d59e463cdc2be8f40a183430402844bb8d8a12ea969c2991b154b463808681223d4b3e18692cd8d0e1c2c2ee52cb8ad240e2964c6d90d094b1e179830c9de7193c3114d97852e0a4c6cb4d7b9af60a54779508389fe14622e9c5d321054b1624e84d8a41b119490652c3862e4afc2ec52c18b924b02346c68d0e314b0618b85dd257f17fc38552bd8dd21c6295dc2d103ee092295cd0c3022d4ade16692b08b57169c2d584b8a56b07f40ff85bea567019c15b8622a56307bc12452af88ca0e741f0917f086117a601b81e50bd1101e1d08406a55b11a41ce853507c14aae29a83dea55301a423386d0a54f098c79f52a5858a06cc35552a3815e02e463552a1837e0d840c3529f8b96178a94ec0cd0372029a94dc0cd253306ec053529785960a9494ac1f1050d408e1cb869f0d421a0438190228e271c4c37f5293a06e1762948c4ff0a3947fe8ff83daa51f033c0608d46a137117c1fb909b07bd19ae14a806d0cd644ca946c1a901b605c28add15b09094a2e05b845d21d14a2616980a6a50f40fc6a2528585aa091a941c0d701b634ca940c0ef031549fe2f68604a1d300d4874527d8a4a088a93dc0c702b2018293cc50d24ef17542df527580f20aba939c2b703ce0a4c137527188da14ac1ee461185321842937c1bd01d204ba928c47724a143b60d190ed023549b61b09078a4d7) (ReplayFast.packedGroup 6 0x387a64bc0ab00d200fc6f4809d0062006435490fb0d6e43dc35584310dd60afc2bd8291051237ba646c03b08d600fc01e8031191e32046428dd308a2115c0d88c8d18d20e7464b8d1d1929325e01d803f190a00c42d08c97190e4ab487d93029ba7018c0348c6908aa3232392cc930216053c01d83f70982026c04984f722fe320a0a7c10b1926130404d80930082053c3928e0909ee45fc6e94dc7846e04c4188834a8e4b042c7878c92829f324c1f984c109ba027c049849508a212fc25484d3078a11fc41388330ace4c9a085c041007e00ec6fe810b19fa3bfc2ce8fbb0efa15449c1410b9bfa0fcc392803b192613046e38c890076006c1e3845119fe376c683915f029e1684666810b1975376e1ce803b007a327c01f8cd708d600c468ec52f1a3a1c326e8c6b7085d371e260846b1bfa0fcc00d8725078e115c01e83f91b8e374472a8dab036212d4055803f1e7e00f472a801b078e11447e180311faa4d2416392ad026215526e8cdfd07e61c948af85a126621dba6e3c3f91bfa0fcc00d8725078e115c260803f007a00c46e38de11a7e380c0d880250156457c6ed825307ae16846f847259bfa00ec64984c1008200fc01e84af191237ec6e38de107f212d47018e0b1ba24d142d081310e4a37c2705c03d1b8e00ec64481cb026e057c39a4dfd9926010401d8e0b095e32246fd83f71bf9382e01d8c9309820fcc01f803d0062382c2358e131bfa34047278f3907f206c425a8fc722be053c780932d1d7600a412980b3009a180c353863102361bd40048011046a0f82709c4c11c1600ec64983f71912053c27b8cba9c17324c26080411bf63ed40a784f71d6d1dce1298772992713049cc8e13270a382c649809b01263cac9cb4c93a70a3b4c0208ff1192613dc7654ed3807e00f41fb8f4d1cce3e5c76987249c274e642608e130b3a3d22392c46b006206c425a87251fdf02d412b82b90da243a4301800300993d2601f803d1e920fe47ce8f53264239b27a4c3f3013e024c24a8041007e00f40188f911cbe3d2405a81b10572114422b8fef1b624aa4012860f00dd4c8625a82570ee5384e9cc84c107e6027c0498495008200fc01e803b006233dc6898ca519c211ac0d8859d1a4e14bc12c845108ae346c63d870d015e4c82705c041273a382c1fb8e12a73b00ec648538580824e147db939b87ee3f129ccc0410076168c2cf939503da419468b5395a01a4e529cbc03b198613dc68f5395808200ec8328d26a01b0fdc1fc900ca72707a48865391a592147a328c2bf0ca14e3e12991e2a71b0a649c5c6eb227201329c4c311071d4e1e38985daa70b00ec68153838ac21dea9c0c5d506910f5e15c81e5053201c403683d70c26195411c537f84a24c7a9bec17d262d4dee39692cda59a447a9bccebb07ee3ada787c4af1e1d4dde257815502053c3e0aa93489be713c46924c938136024c79548378e021c7e34092c68a6f010401f8f4883db3fc41fd8ff883d707b40f585b0898300ec260853726aa324a2aac6ad21f6417c3558009023114ce2978533108114de29b834f0a6e130401d815526aa349229bc3f3007613048dc8d028a6715842b38836821700fc01e803b19ae327c6848cef03ca068c236853504a202e438f931e81bb0ae4018861d0c464c7c2f690bd0a6e14cc06e80df046e16c408586ff0bb21cea260c5551be60fcc9b984c09be737cc2ac862d00323c3c2ed87090e161b3c35184f924fa00fc773859d03a54d5e35b86529e5b13f428b41d3816600fc01e8e671e9a3c4c09b81a30052079402681d30c064344796839522e30b148b84f2d807e3d3415c935704713b4e01e8e670136024c098813703be3b4a787cdf30c5a00fc00c927d0efa3b9e773825304ba3d342d08f2c9dcf3b9c78982570b423be26f9c555098218b41f9809b012601046f98f0f26ee4dcc7958ecaa6ef0fcc9b980b307e6027c0498041007e00f472f8f491fe204dc12d849508ae36c4012935da3ba01329a9d0f700dd3c3e1f9804126e63fe26f9c3f3098215549b983f90edb027c9a990168aab1db42aa83f926aa38726f1c681061d155604f809b00823c3a2a8c5550b6615423b6c62d0eda15640208e090b4237cc01f8de304ae1df4993c5db0e0e1acc1fe476d8c5a16749ae876d26ee4c9c6ee5377807e379401e8dc90ab2094c38f877d0bb61c2470b86cf08da0b1c86d84f8a6eb026c049917e8edb00fc6f283c50a4a3774129876ca6bb0fcc2ce803f1bca457c6ee82530edd13063168041098237f46fd83f90b3a380a260c4c126ba053e0a79344a6bb18b4020935d0b3a3f129aecfb707f23f32260c3f3007a4d7409884c11ca204dc75e535d8c5a0fcc04f8093008200fc01e803b26ba059c39d8fb71ca23cec7e28ebd07f2068c24a80b30bb63f342d084510dfe3f3c7c18fbf205a11b4163853504ae0e748b8932122360f829aec3f32371457e00d915ea6634cbc9984eff808200fc79a825b265216847dd462d87e601040b6862d1f6e3bfc6fd91b9895e12fa77fc62d008205b401d8cfd07f6120c77f86050c5200f40208e4d01ae00ec67e8027026a03da7c9c02700dd3bfe01d804119fa00f472681351f7600fc79a914f1dfe343629293268c5b05b4020803d0c5a4d54730462d82da343404f809b008218b4787c4f11c1936ce29282ab0441))) (q (q (ReplayFast.packedGroup 6 0x36646888d1b18f60e741184ca78076330c63a8d1e870f0d0c66e93951aa6037406b877d0076347c22f809f013a026c049803103ba33fc68b8d0b19ee35b4188838706a2329c04890e921ae12d49a8928d20a205f46584ca7807633746538d1e9adb0d0c66e93950076347c06e80d70efa117c67b809b0126077467f8d5300624394653c1b1194d354e01f803b19c20b1c6944cf7807633da68bc03b0136024c0ee8cff007e338401882c5062606bc8728cf7817a167c67b4cff80c6019463d818f1961337601d809b0efa027c6418c7b1be6037401580d70686327e64091c70c651df601d80dd02661df46614c738b6a16f41a2416d82da037407a934c8efb04c49a2416d8686037401e803b0032337464f80d70efa340422f936502da06c425a8d1719de33fc015802f18e636cc6664cff99ba037467f86330c5200ec01e8c9f01ae03da68bc03b007a327c01f8cd7057202f49b3416d99ba00ec1a1877d02da340267fccdd00760d0c3be8d0101ba00f464f80d7190205b2674c15f098d1df606e803b007a337464f80d706860fcc6888c730056345c2288cff08ca0e743be86331aa606c49aa8d048efb018c01f803b19ae027401880190d6e43dc2f6877d08620794674857b199a0a2414882a500da02bc6774d5399ba00ec06e803d193e0d0c06b809f0136046425a84f11a0908c6015806301ae068c3b980ad0c26183c87585f10da208c408b4d1787e6344e04f80930929344604f8093229933761a183f3013e024c1fb83f919ba02ac6888fc7229a36aa688ccdd016a0d0c1fb859f0b3a3e02317c09300360f2404080f70a2a0a44317864b043133761a183f907ee00fc66e8d111e723f1c8a78d0d1e01344606e802719ba013468885a11a1a4cc2688c34307f2337406e803f1e7e43f42d18f8699bb0d0c1fc83f701ba009c1f9809f013a024c01f803d0062006430186050d4a43dc66e8f3f1caa3f1c06b849508a2115c7e18dab08ca0e74218806d0efa15ec14882891ecd33762ce80dd06860fdc01e8e4f192f035c64b4cb39fa63f042be8f64990306c429bc4b502310d0e1a180dd007a010429b8e4d026a00fc79a802707e6027c0498c811f760fec12d8fb5092a115c6d180ab26b932061a185370082037401e8e4d026a16747da80b7007e3cd40188c811f7206c4230859f1efa344415c90fd1966180a640c537008216747da84dd0c5914de64083430082344c6a98f911aa603741a18041016a35b409a8d8519ba14dc12b82b91a1a3c348d791e299bb01041f9809f0126337468b4d998036114481f8803078d36166b68135016a009c020853721fa181487b806f1b6135b6020803d1cbd354e9ba8c809a2f12540f64d138b3e01049ba85a303d9337622b81ec99030d0c06e80411902344c7578cdd1a2e354c02083f3013e024c1fd84951d91345e0208d171aa7167c7674cdd8082009c6b680ab19ba184c0374cdd808200f471480d701ea33740138d1d8c5603da689c0dd1902344c1a14d1787f6115c7644d13808200f471480d701ea337401f8ea5192e43f265ec02701ed32066408cbd0686037409c8041007e00f463a8f471cba3e3c65090fc9a23010401f93291e6932f663a8c810686037401e80411cba035c09c80b3004e167c7fa933b1927324c0264ca181ae04e464bc0271927471c3024c8f89e2134a646c375270d1b2e2e384b90d9648ea640cc8103460d0c06e803d008200fc71d81390166009c1f9809f012612542ce8e6304b6013422b86051aa643dc3b94c81868603741f9809f012612546408c83027202cc0138041006216742d18c8d04b60134301860521ee1dcc6cc8db7057211449088dae991b04e40138db51f2a1dcc645d13921f9320e04f809307e64532640c09f01260fcc24a83430082037401f8c8108ae3612640c03d008200fc71d80d718fb04e4059802726d121061298ef48e4b027404982ee868700ec020803d1942037467e83430e4a32f40d180d70266046431983f31082344463ac4f70c59210601d8041197a027c049849518ea00ac4204c75a1ee00ec02087731083115c63a477d80ce07a42f6477780561dce056806e8e4b010401d93751a251306056936886870d0c2ce83f30686027c0498495007601046898d17097e13043be8567078a1dda260c0410076345c01f856d26c215444204343807601046888cfd0686344c0ad8cbd09ee31f21a1c03b00820fcc2638d12829f0c4c379410b853201b206ecc9307e6027c049801b029e03741e384af02160d0c1fb83f9092a38521a1c03b07e6006c1e384af013e024c6458495191d042e64983f3003603741e384af0792053c08584c1013e024c01d85250686056c24a8725190613dc6474725807e00f41fb8dc91bca377425a877286870d0c64940dd8216324c00b937701b90f5e351839481bb1c9401d814f098200f406e84b5190237241fc859d1b99037639284c1029e11ac01f803d191a0fe464b859d1b9237940d883d71a8e1154707839d0b3e37d403482b904ae02d41fc80311fde1aac098804521f603741f0800f046644221ebc59d004a02ac1eb8df5007e379404e809300620bbc1488e17058e01c21ebc0ab004a00fc6f280310032095c15c83d700e2377414885250441325e646846b007e00f470a8de91b9a114422b81b11c2235341ce8c97255a) (ReplayFast.packedGroup 6 0xd0c06e816d03a6022c038822b02b600fc01d822d18ea32da118c5fd0bb508b61a180dd02da074c04580710456117c0ad813101ae00ec1168cbf26c601a43168483036212d487482b90b3e32e2116c0dd068605b40e9808b00e231d4115c3f302b604c406b809d007600c4240822b0462130468c8cc118f201a41ce822d010a02e467a859f224e348c66893330a5e00bc0f285f6845b0e7403480d7013a00ec1e98cf5224e334401785e904590f4e0d1839d08ca01a401883d289830fcc098815b090208ac11880d7007600c46888c770c7a31aa118c03f0076337c6888c6c8457035c01f803b005608ac2608cb6845701ac04f809b007600c41188cc10c5e14cc65c92a3045606c42788cc48a67010401f803b0b42331c2a885328c5f0b1c664448182b604c401f803b006218bc2408cdf04623302240c3f31a260f14240422b806200ac03180d726a608aa118c02b00c6035c0d180ad04621dca317c15b0262035c1f9803f007600c43178d1118ee31ac636863d80d211941ce81a30b4631c405c83d385720f4a317c15b0262035c01f803b1a32337c6608465073a068c3178cf50c7a046431d86b107c214bc2cf8d228c7b00ec31e462f807634642328069007e337c09880d7057218bc31ec4b526aa3482038c08b03a605b40ad813101ba035c1a180f507e6027c049803f0076006c3698071088e1ccc66f8cc103461c9467a863d057202e463c807f032e133c690846b096a4d9a392c07107e6006c1e4809f08921ccc28286d30116027401d872518f2167c89385268e670d0c40584b50c591c961f9801b00e2027c0e984470da6022c0b6815b02620d0c06e803b0e6a18f601580d71982068c07b86270c6218f4640816f1a42133c657407187e6074c369808b02da056c09880dd01ae0d0c01f803b0062115403887330e4a1cd466f8cc1034602b43bb82318c2643dc875822b0232023c1e882308e6b022c0e9816d02b6167c63a93628e4b022c0e9816d02b600ec39247338076018c63c83f50b3e31fa038c45507e6074c369808b02da056c01d807100c61c9663c8c7518d501c622a83f303a61b4c045816d02b60d0c06e80f5013600ec00b8725198232e4635845f26c602f403881b10352331465584cf033a0622038c02b007600fc65b82b9006201c414c8d0d19691c9622a83f30da6022c01d872518ea31e2392c1a3011604c406e80d7068600fc01d8031015a1ddc87b8c750456337c15c8cf48da71144689462f834602e487443d39ba208ae319822b0c390e1e1889116845b189c07b422b87aa0462045c3f304563444116822b06860fe406e802703a605b40ad8131007e022c7558d671a1a02ac74b85a11d4209749c6408b8456168c116822b03a605b40ad834301ba022c05580b51ad5022e1f98d1308a2056c098838707f2009c06b80311ad63acc0458d0d1d310e1e1fc802701ae43f430183871ae635bc6868069073a17a46b24387a1fa181487b8f92845b08ac1a180dd02620e1c6418031045a02cc1fc802707a618cc82f90f70c121dcc8a785a31b3e34346bb43d3813e00c411683f901ae026c64086f507a20f5411884f11b8a16846ce438784560d0c1fc80dd02620fcc059802701ae00fc688859d26d23622115c34307f20fdc06e802703a605b40ad8131007e0e1c059822b07a63d3c64b804d0b3e343477243d381660fdc018822d0da618bc64b914f07a518be05983f907ee009c06b83f300624ccc78a804d03ca180c302862f0c62115437a900307a201a42f646d3806208b41fb83f91a1a3e641558724845b068c05980d721fa095c15c86030c0e18c486886f507b20f54909422b87ee0fe4369822b1a1a36f2115c3f907ee00fc1158d0d1e9d08ae03180b3004e00c400c8ca1009a08ac31990f7234a01b2115c1a30166009c06b86fd0dea08b411583d107aa4322369c0b307f20fdc01380d7007e00c439986d31e9e022c78a473381660fdc04f809b007e361c6be914f0c0618c464084f11b751b4e05983f7004e035c3698c930b3e3b92369c0b307ee009c06b80310116328487e83d38b3e3bda045c06301150e1e1f983f707f2009c06b803f00623a9c76a83871ae2018c0558d0d1d3a022e0f2808b229e0f4493f4387870e343474e4387807e3a9c013803104a6079431784550b3e3b447588069073a49fc87e408b83ca094c03180ab229e180c31890d10bd204641e9808b0471074e1a181d3070e12d441243878686074c1c380dd026a0fdc06b80f5007e00f401d873b02c2072c27c86d30d461ccc9ca8f4d0fe6167c7cb90fd0c0618c48f883968e670fe42ce876c83a70fcc0e98343070e037409a83f907ee035c07a803f0062176c38486cf0e6a3d4c6cc8d11200e3704232839d015608c427c81b10e651cd61a1838707f2176c38486cf07e6027c0e980dd026a0fdc07a809b007e00c4688876f100613ac39a83d1096a0f547a88dbf046213e23b7c03f22be3b9c3b741d386860e1c1fb939507f2037407a83f3013e026c39a84b5096e402c2ec84eb0e121c2c40186cf0d46457c01f8f4d1e26094c0e984f88e6b03741c3813506860fe41fb802701ae03d401e803b0e6a176c0b0870903961b3c64f84f8870f03741a180f5007a00ec3be838702c231ec1ea873498f71df401d80dd01ea0e1c661803f19c20d0c1f98031194e)) (q (ReplayFast.packedGroup 6 0x331600e801f198932de2938577078d259e7e98435087240344b38cb7030605f44b8896f0e9e170c7ca917912d60ab415784ff0406114c6f8d0391b3b15642d249679fa610d421c900d04ea09e47098df112e21d3c0538d9d1fe20dbc1c289671bea247a7e9cfd312b1426e16c82aca133156c972508584a20e5283bc59515a541962ba85509f830e8c7e0503b8a0615cc293500d894a061426a500388e211227fdc2fd24f13fd61d4847708913fc626a89b38b7a0d9a4d8c9b11366165494f4fd382fa135465b84a5075e09e47e0d05b08913e660c491d49f2f06d40dc83689f2b45e4011821d05593e4e22985a3055d3e464918f8f8bb63e06179936e9efb45e493a80a69e9f447c18682f31635288e2b6856114453d367d68fcb0bbe3f3a7a4c76f0bb93d1e2d685849e57409425883a301fa008a78ac3a3095e008c0bc819a8dd30bcc3744f1381f6463a787c0a3071d3c3625883a323293c0626f8c4a9dff1a54779c5c324313b961b88dfa9dc701c44034ed380e21f7a768c3771bf5201603888049d97061413c80229d9306fc1c64ebb82d64882759c01f02053ac68e0912d0bc93abe00e818a9d4f1494159448f891e029a72fc01b1cbd3a9616c83989d4344fc2ee4e9d8b9e0ddc2f14e9983aa029a74bc70324be26b2733c1d70205399607a816b0335397e04f844e9cbb42148e046e98a02172c3744e4f86ea176c84091c09c9b427c2ed4e4983fe07c42934e47837a03a40c44e4386ee2ad271fd36f0bb537961018de49c7b0e1419f4de3845e0c62618c4df18611dbe6f1870083db07b43b74db5a05a446a6cccdb5097e07b261bcbff188e366461b4e3ba4ce0e6271bd02d19e938d605e861a9c5715a48c94e29803202741474e1f8142077a70bd221210a4462709c07b04ea05f413c925703321354073813b0b6a16f46f8836725c206e40ef803f1c230e3c0a683408dd31ba42c347138e26177229cc3d90a71161e28085950b0d383e1ba8bb69c1714d405e808a9c13470434b871d22353816343830c9c07486435041d383a6446a41bc837204d380638d911a9bfb446c57e4dfba45e409a6fad11b245a1c626f9cdf91c0a177c7004df18126008a374c6e90dcd37be0da80a69bcb0b641594ddd806a43b26edc52f0da5374e1ba91068f4301c43d04dd1a4364b926e4c5c3207136ee2cf85269b6f1c042ec4db5897e1dba6d9c163083e057a3fcc0710ff136c60e7884a9b57108c6d54daf83ee0b441474dab881615426d1c1f10445367613a8183014d36662ca8ffa9b2f44b42f14d87a436176a6c2c4df1af51ae623486b89afb0adc7794d7b8b9e49926bbc465241d35ce12d91ea9ae3156c0854d6f816e4c92335c0af0cd535b699b930c9ad7365c6bd4d6780c64c0a6b2c0bd05d1355e01b92a49aab02dc84d4d538362481a691c46d23f1347e16291368bf302dc2fc4d1b835a05c268cc46d2555345e167929c9a2700ac036426d858209b2686c0b921e524ae234892a8e2b119438a470f85861c3a386c0390e191c160128704992f07e464b4cff838217da0b6c0c302d904ee0db813a99ef03a498a4cf586ee424a670c1bb2131188605f86208dfb00d437e44cd838213321a1c5410685337e0e091fa99bb0b4481d4cb199620202668c3a308913326225844900420ebc91f828c998b0a240528448998314d42f54cbf82fa135a65cc17d196f13542de836a996b019403392209963025c04c828900421122657c47b1cb532ae10a82a0994f05f439a4ca383de091a650c2fd06791d8e1088762993f157c106926099370b341264c99803a088a64bc31d0495324e90d85dc991714142934c83826e45c263dc5bd068131e6861804e98ef04e401391f28bd7482c2f54c75838e13ba635c1e925f123be7e18fd50afa3d9a420ce271a051df62ea85030a9907b60f690648ee70dac152906e8edf349c0f6d00d03d918be012862e899b03c4266476d854a14940f882208e6b127426a47338b7e454c392c50f00451b4e2e190ab0bc118f60fb90768c5f02ac9c5462d81e213440c546179dc6095c42045f788f21c8a2fac5110876162a2f4c5e90bea23bc10888fe8beb082c10689128bd3234c473821511a914ce06681de8983009c05a804c8903070c1c743d384fa0ab21a1c5b30b72429c116c2cd0491086e0f28237043617d4329416d854e01f2085c5c509fa4b9c2ec40dd8a6a4c42038c03f007a0fcc06e834300e205b4116802707ee0fe471f8e671cda34442d08d571c9202ac12b8e6f0a6a343471b810b0c2e4c4a116c03d007632920b6c03d007601c40b68343045a0f4c9ba8c9887a70fe401e83d326ea167471843d387ee00f49ba8e2a845b00f4038834301ba03d401f81cb045a009c1fb83f902720f4c0ce84811c7a39a46aa859f0ee6322c7234481807a010401f859d1c8639cc2a885350ead0f4e1e983f31a2204e41fc83f7007a00fc71e8e6908aa167c7328e4708ca0e7487e86030d4a10ba1e9c3f3027202cc1fc83f7004e00f404f8093007e006c24a8e3d1cd20f2428a85250b3e38d4723825303ca453c30290f70bea042c10c916f1aa908b606e8071007a00ec11681cb068603d40ce8c75194600ec01e803f193601042ce8ca90aa214bc3ab422d807601c401e8c8318ea328a115c5e103a740bc2ee408b83ca4dfa038c16d069e) (q (ReplayFast.packedGroup 6 0x122496d8365071e3df42cf836f077e12a402e81ed23c630426f8cc410dce01ec21f85e90896397c1d18f15089e0c0c13c80a501460d941c7807b1cbe10b417e8f1504f237447c846e7988210fc22585e91cbe419c21686e70b6a16e42de849f089e029405190251e8e0e3c1b2863d0aae37c45b2837717d53d1e24f844f014612842de85b520ce10b47be8f4719430d9431e8345194204a40a080ff08aa06727c8d09f1be11b9e37383c518be13fc5b28aa117d6173c10a8377137a1a8438c92d709ea1792373c2fd240e0f146e88c5f085a37c41b7836504d2485c37386d7252208545504f4786de37c68f18c629ba3175428785be9883112c2f4897e907f030c03e444b9be217a441f844d07620ebc22580a3014a419c2168dd10b8643cc6204dd19be217a441f844b08e2419c2168b010b8633248f58b02988300846e88f47160520fe21f8df10bd2471c00e8021089e0294051883f04f230d403d83c50562080c2e18c40907f17a48e3843f1be2008422780a3014a0c0c72f9067085a0f145808dd116063e4427f82690c7a485c41f85509efb16e42da8f7ca38f10fc2f491c71cbe115478a52079cbe0bf4836817923f30e8c011506d86d641b41b34f0f814a3c3a8e3cdf10bd224426f8c5e91be23f061d1844c9be337c421f85e91f8143f62b389dea14b159c81c4fc189fe170c71583bf23e2159c4fb4f95842a265a6f8c5e9087e10b46f88f9517ca40fc8fc85c323d62f9a7cace5f20ce10b41e284551e2a170c2ee92130e022d7c3728cb118b63e4e28785d51ef93e46287873306ca16d41c78f7d8486155a78acf151e551cce00e83030e660d942ea838e9be30f144bc4c938b760d924dec6d70a39259e2b489bc929308344d4475387460f222f4c43f194e1d4c4b2843f078a17a2481c4df15311d4e2f4843f078a1d4a47bd0a5238e1c023a9c43f201a329c7fa842d0ea60e8c22480a5013211c46648f950dce1c0c2ed855912cd1d4e21687530b86324c7ca4753a07608747e045e9887e329c3a985e9122e23dc4b28ca7085a240c10a84ff129215fc3a686e6929310e465385951312240c10a8949201a127454987170ebe25dc26f8cf512520bf42ea87250b7d30ee82b855091ef329c4c247d589be2f8a3a6c6d7252117a63a98c3b087e329c90383bf0bd21f5436a8a93042a23dc2b392e28bd348e4653874d0e0217a43728681201a329c24e842d1c220c2c49182f1196247ec4c04c3b887e329c48683bf1226242c2b3891309fe43f42ed4a91814a2a423a9c43f093a13540c18ca7187610e421a87530ebe3b2c8bc8455055d1d4e61d843f093a13548068ca71efa10d421c8183093a1d34765917900463e4c3a982ad09fe37c23a6c071077e1d326f8c20320b217046f84f7d921210d421c81830e863b2c0118f7d06060d941c1921312091d4e3a9917900463df4156830304060efc1b288e712a20e0c2b68f90a41f1c2c91c4c3b887e329c4b28c3b241e10fa914c4bd0961486e23885a4a43302e4045521386ee409c76886ff09ea40b4849520f994e481e2e1895f09fe38ac46f51fb8baa1cca61dc43f194e243221fc43f187630f28f1c595196242ec94f45fd8bfa176261dc43f207e10fc8f191f9187630fa8fcd067199130ee21f842d0b8630ec8f5cc931961478e21f91e323d630fa8f9c3771e5147ae2e191eb23e34a4c97151eb8ad228328f1c43f187142ae16c90aa9ba332c42ad8dd0a22b0e5435087030bb231924c8c215042226427ccc64f0d5d3d1e7fd838f06ca16dc12385569c0316542e585e08df30bcc37c92349b6b083481c4c41960226b427f92ca986b06247cc836895e3137c2f04a91813211c44b3c2ef0b491d3e0e592288ba313f42e2911488a70bcc2e885b0887f10fc806843912ce114c8d2896f121e25c43a7842d0b86177438086810dca32c44b685030ae640ec1018e110046247c0f791ae88a710b4578896708a62f645488cb904d22f5c5ed92170b86324a548ce0111f5114e229896f189205f42e184d5186a16f4374c3670bba0dbc6da86fe88a710b44b3843f15e22a4480684351c0205f465c84d504d218f424b85b50b7216f41b3836f05a60a2400c8e67014e4b841c28199032e114c07a8c410d3e1c0438b839505b23d1c2ca85a50ab21ba42ed90570aae311a7a3c5e31d3a170c5aa4c418d021b947a3830c8dd30dbc2ac857518822d543748c4698830e2c2ed85950e02310437292169c0325ac4b885c3246a0854549c6d525212a465488a93152a23ec2e190f319712bc657a890f15e205f465c84d515da09a42de921706ce1b8c1b78e008a7314042ca8538a3ab48f4293509d86de42728e3c6e5196146be2ea854ea34b403421a817d197213542de836705a6115414481991cce0064970519585fa17541a051938406149a8bfcac70ada26928b7d11b15fd457e10a8f819f02409a89bc21505e64dbc2ee50fd8e021b542f48518a1e709a46499216a1db030c2d24e6780ee0664733819aa193082c18750ab83960e6284fc36f06c910fe21f8cb912b13fc62ac8fd385b216927caccb112c1384e10a8e1185e60c2a6fac3af25f533262b9903b0aa216943be908e998b080c81d4cb18a0216542bf443f92ce256409dccc5196218f4664817d03320294051843f20b613540cd907d03fa16d4081813b1c21) (ReplayFast.packedGroup 6 0xc2c2d6851c844b04ec709848f24b605f46328beb09d22c1c55082150e9a05f462884df160e03d407f818d061e2334342867f039e3b5c371902d1d3e12ac78a82251ba2318a92dce1306ce427c1b78b0715423194628911b042a2a4c38b448f891e05f45838aa117d62d94628821509be421a247c367091e496c406448f9c2603fc07a836706de427c5838beb119a123c5b253458b8e17245ab533b8aea131a3a6cc6515422fac51082dd0e9a19c299bcb4f24262f526dac5691b69384e09d8e1318894cce88d8c50a66316f47c8532d8cde1a7a709cc3f15ee2f6c62484ff10422a540be8c191c262d5417e923506ce0dac836836f070a09a431e81ff1cce4a2421a84d9197e16d426e847b0bce155c2ca8c469c27085470982f30b9e421c33f85b109ba125c91f5329817a1212993c6a50c1d4c962b489bea61b4c342ed5321817a0af485946f98b921be298ac26905394c462ec930da06e420a91ac01d24693e561088f94a17705ac0cb45e7a60642ec2f3508799ea421c70848c189be2302538c59514e14c0e27f8580891f0bcc24752fb84224b2297cc43f09ad3e460be8f91247d4b9e21c9206a5cb083443052c99c224b2484152cb842a4d64841448fa122499c186413d827a05040cb4487890e123a962c17d25894aae1d583f0a54b040c0cb4d55896a355294ec0a3092948961f1854ca0fb40cc1e3506f86420d92421d26509b120361b5884306cd09fe0ad9224827709fc406929d02fa41bc09d907d0b7a13641d192a388f21122837c57720de0edc2de8303060a416c22484d8827705f409d84d6a53b09fc4068c12a1e707c4879431785e60c5a949c1cf073141f683e906ca51b065c0cd80c1010141f601083c6a0df41f48378526a4ef140c93b4bfd97fa15842b189f2a4ff3efc7e7846924fd2ff65fe856d1421469618183649af30bcc2e483148cd73bc47758d79199a0094335507d8b76142483650318b8640c42ee4e3785ba0e52420cae3161a15944da427f84fe2034420817d1be213c421a84d9094a027c1dd80230b7a0dac72485590b6a11ec2dc863d0aae0f04052907d06de13749c38c37897e30dc6244841a34a32fa399cf031f8a3f3c7c18d031e7602dc15e938e8e6311f405346e7a40e0d9213fc80d078212fc13f86e706961ccc00b803b007a024c04d80710206077c42087308e6720341e083bb240e48ec00e8509094e040c2df8e3724be175c8ea8e4902ea07bc39980a523b7052c2a846e784fe13a4406843f078212fc3fc83c107761b9c8298e3724760d2407c83bb060639248ea928d06d64a4c93781669c6f0eec2b985d71c6e48ea373d2072476007428484a70b7e175c81d906f24de0d2494e427f901a0f043fc827f09d2203421f83bb24760074081834f07820bf492f8175254a007409483bb094e47ec1f684e90dce476c95191d4a54b063c0ef849108b14a8e0ce8457224e16928edc59d08fa116403b80a684ff13a4406843f078212fc3fc82fd077609fc91d90531c6e476c192923d06ca0644724859d08b1476e17e83bb247638dc94680f923b64754724929306ca0cdc0b35293a0de06448228458a51b075486f81d7031a116491e836b09124a228edc2fd07820eec2ce852108b216fc97990df03224a340b3427f85fa0f041dd923b003a142425391fb0b7e0fb49498325065648f41b291db02ea09fc72480a70b3a11f2949c2fd252639241b28337253b05948ed805ca527167422c92f302d205940c7928d866e48f2945ce511e76340c7c18ebd029e3eb293fcfcb1f9e39447db8f3b1f063d8c7df81b11af949d6094833aa4d711e47be508b81fe422c040819aa4cb11e4278526189be2be292fd11506ce496e0dc8196a47b481c1b3523ba40e008c91ac17920d948b67628fe109ee3f92903c303060a008a8f5c4b523c7035c034928aa3b7075c0ce80bf02c1471e2ee85c90b8e2ca288ac197033603040ef50f385960a22406c80d213f1274653817d1f23136423c8df109e13df61e28cd09e8f170c9674e37860614242df480d878a30a41e28c270b862f2c40692130bba2d1438086ff05fa38dc372902d184a3c56280859524d64a7a5eec4df17b93b2e105830a9cbf0bf48ed4e3785fa15cc28185d50b7e4094121854e9be302840e3907c8d4303d496746718ce21a841ca839906de072c1b2819d04d201ac14f4ca181ea072c0cb4c618416384209dccb9234a04ea552cd7115491dbe2ed90390e0216b49b644fd8b524d6224fc76f0bb5112e24f844b09fa309a24fc4fd093e112c4be49558e16409a24fc4fd0896319424f807b087e13f44aa844b1cbe170c1df8f15060609e4157836505b20dbc62e8be91812159c88a449f92aa112c21f84fd12fa127c6324c419c6e1bfa24fc49f18ba2fa49098b6305fa481c6e88d7118c1127e63285c3093e113c05184a10b7a16d45f48c4f242617745b186ff194240b492d4955878a10fa27ec43f0896329c27e8962928f167c15944fd889610fc24e8ca709aa0efc4028435087240341e2845500460c0c4aa8915093a13f46e8898b128e484c4934955830645e476582ae8dcf08fc1c1833a89fb261c4c189011316255427e85cb042a42922f4c3772235112e2f4844b1852112c2f48b07087e112c2f48e5f20ce10b462086e71be216f424f9025089e09e405280990146))))) (q (q (q (ReplayFast.packedGroup 6 0x4dfc1de80ff0b46167c29385b90a1212c41f687df270601c440353858ac620029c1c02327064e1423e47df87da1f7c26e847d09a64e0c3fec0710ff94e0e01180a703aa05cc0cb47df87da4e0c0388ee326d21f7a9c1c02327064e16274817b09b14e0e23e8fd1014e05cc13f537f974a0ab403d9377878e141c6dd4ba58f8a01ec1348ba5014a0a3c0108e49078e15642ce83ed08fa1374274849d09b24ad40b585c11c17382c83bd07723d61b4c56b82f516f947ae80c82f516f5382e9b48b99191f0dd42f2912d06b12e9664780ff25e601d43e28e291c160a9c03d84950b4a15648f584d326ee2f741348ba4a6ef03fc8f584d3179647ac2698c2926d31b4c9c3935d86ea45d28f5c4e926d213c2705c0ff204a12a413980a703aa4d740b44c8fa5760a9c13487c500f601d497983c70042141c1d083a5051e149c05082b50ab212546478e0a96631b4c9c38b3106fa2dea598cb310b2a2cba83bcbd30bb61b4c380869306b62dee5bd859516f1406683b8ad49f93176c9c386ff06ea0ddc8168b1f1c022c72795cbbb0b2a2ee2705c4ef1c15381e7ed8fd71fc2396470391eb1a15382e7958bdd1c153cae5d28e0a9e0b3f242ef8faa974b137c9308c511c9e2e92705c4bf1b6b406478b8f9b200a3fdc7a88d25201611a429a8251016a36d23e2d2f30a0a490c2c692df0a4e494440f83a304d20a9c95d827b0ab216743e2809f0146116c221847920b63cac91b80fd1c164a7c1a7911501d22bcc6f98f0526663d046848f891f663b0c1288c76a667177c7d38fab1ef63ccc67d8eb501760af429a82511b693c167298f3d1f0a34147d7814f1d7d382e07e813108b601ec9799333217e065c705930b17ba394c79e8faf06263c1285fc18f01d2057a705c45b032e42fc9858e211cae177c70580651d05395e7a08f091a12395c7c48fb304a24dd605a91709c17177c77e8fa71f563dec7058f32a6df14d4045533384fe05ac5e58b9106ea0d6434a86970e061c742ed9332a47709741288cd68f8b207c03a9307247601c477187fb0fbe1f1426f8c8ca47712740538f2b02ee12bc91d84d4a6d305dc0ea81969aef369c7c18fbf1e763edc68180af0a5e00946bb536784ae42ca9b2cd071f0e095c79f419582e603e40ea8194900f1dac4008563100d4d8e812802301fa12c29b0c9eb0ac2277a91acda71f063efc7e280af08ba48d29afcebd1f9613dc7e2535d869e0d240918160a6b32bdc70b8ba2a69b07540e4534980f611629a2cd030c5e369a6cbc3751b2e0d6258bc37506ee2c5a99bcfad1f060e4c75e533186ea0d52677cf25265e33ba85fd35f1e0b34147d78f3d1d123e1478280b5265e079485f532786ee0dd459052f986ea1f12975c0e501ce16fa973d29f033114662e18518a53f026405181dea52312c40ad819ca4eb01740eb805e9d33075c74c525b83720e32733ce671e4a096c677523b8376065a91ac431264e01ca8c5c4bf03da349c3828dc09cbb44641ba8e5c8f6300f47d88f3f1caa0c4c3d883750f6944de2b185da99b3098c66c50a58bae16fa84fc4f109a9408e1ba929e9f230f647dc4f4996ea393672691189de700f404d838d06753a7e25284d49d370d3c93a4e9786e23ca2733c25904c6335a719c505244d384e9c8830a95f305f457c4dfba19e10aa6f8c2150edd1e1e03887869b8705f426c4db587ee17aa650c5cb18ad30f62eb92b48b0b10b42c24c33869e0cea5b1c097012a0e3a59ccaa7042a2c3257cc5bd25ce1362579cccd1c663b847788efd029e3a6a546c1111ca10f5e16e83d68e9b0b3c1c746e986ee0e5236bc385014d19c67cf8dc305323c6a28cc5cd0b9e2d720e9d0f700e504ee0e9813b0a32317484f8c428a33074c09d851926621b5c61c45198a32074c09d8a8d0dd2427c5f28a9b1896170c2ee87010dfe1c0c372902d1e2a446c62d836f0baa1d3407f867105ba2872374c1d3027630e4619817d0b861ba2546c51903a604ec546909f15272d7c9098be4951b14640e9813b17ae209e9098b508daf308c41383b9240d14660e9813b1c26427c62f41d3951a074c17e851915262bcc9a286d695e7146454681d305fa37c2549c519151a074c17e9336951b384c0e98305060614644198c290772008a28cd33103a513f627e85188e4b1434392474da46a0d941b3863d02ea4baa389c17d06cd179e27f8db4891f170c3894225a2363bcc38c41d3844a179c2e181d3213e123c54f84ff0e99123e2f38215044a170c2ee87010daa1a0424741d3844a170c2f381d3151e085461e85dd15261c020e9c22502fa0d9c1b78af30b86074c5464af382fa170c10a8af317b213fc71589e295e7408c6508f488e9b38ac4cb45e78e9a08942f3909f0f4e2c149308af915e62ce437f902d1c022c0c93c8dd124752ce68158af895e7170c24b85b51d2e1c6488d836f06ca18f41a285dd021212ee25d86fe8bcf1d34577817d1f220d9c2da85b907060e140be836b0c7a09a4836801906ce0dbc91a8ae515ea2bb473384df014e179c21a859509ae462c5794a4b86ee073c6fd474d96c608942e1874d213e1b5e36b8a6d2426292a36bc2150dae13fc852915f168a0efc59c474d844a1d3499b4b63844a2d8c84f8df1959e484c5584b6395de1d360be880d1be24be2371d35925211b5e9a2913716c512ae36b907b091f) (ReplayFast.packedGroup 6 0xc6c19282010b7e008c25290531afa07541c682b5186236d267cd243216d332e1058cca99df025c04a838c8e67030425f8e6f0776149429092f324861ccc744834f0ff21334100802301f204846be8345031e16d4079473386220a448ac92f3051a0a2c00e80a1014a0ad41f584f11d3636d4098873319de177c67c84e3029a05047034e6f81820a4404083c7074a39ba744cf831e060a4c7b14e6f813202542788e5789a6304a665cef71dea0fdc6654e0b958a09ac58749e18bb61b4c9b4870120321a04185827384162782060c27322b2030416c80c301020bbc1e283bb014a395c7374c9d993a15b47054e739ffa4d6c8084e6f87d64bcc6cc8e6e99fb0fd41fd8cfc9cdf299453e899314fe294c2e5856306ea17f272bc59f018309cc8ac80c10b49382e2b0899a9a572a5c6bd4d2994fe32765538565133d2bce28285912286149a481c4df0455030613985210182207c1d18455010202647be9307093a020404a80990126240c84f849d02f6008c61e858c9207127404080950132024c26685bf0b8212742ac84f109aa05ac2c6826915e6240c2ed8c9d09be29aa64ec7010d26323692c8a5495e72bcc53a8c8f14c52bce2ed93870e021a4c52a8375244228ca538c3752459201e403822a899b0bfc64e42e3807e0274779413d947e2902060c2730f0e34ac92185250a424bcc28a80c108ae0f141dd84bf05c604f4266818f032205840b480e924de0cac18f832700464c742df44cd89ae2a3a09ed2f3027a063c0c884cd02c205a4937832b063e16fa171c34f1ec6340c7c18f031f7e3f3c161802904ba15f4171413da5e6425c538834f069204f40988311191929c67e78fad15e629c2646cd2914e204fc1ba8f0b1fc2342c7c58e8d1cb202f40148c8c9a533c6c7cf8d291d2a39bc01480b5191b097487f4af386ea04fa403ca71191a04fe52f859514c1030613987871a56490c29285210ab2020404b8095013203041c68407027e0ef4579880726c600740c5908b069e3a1c99b8f6322aa3eb2579c13f0102025c04a838d018202a404c92f3095e12a4946816b09e2134c0c5801d263603a412485bf0b822bcc1a7834902620c4454b8e0b1cae3e8c6968f1f1eb20adc9c74af395e61f7c4cb413f8102025c04a838d0182026441692f3078e41cc01083a5049213c4269818b251a04fc5d28dbb19f22f741bc922c827f41cc952813126e604fc6ddcdbb1caf29c49b48aa90b2a2a9a538ca7114e536ee3698a8a9afb04840b04d2ba48609cc145809701020f1414580a5080e149414580970102115c16982b5014a028431e92f309e212fc6da8a9709ae063c9af8cf9869e0d24098831119de177c9164cef9e363e7c6948f55201e02f49c7413f832e04fc7108af31cae11bc99947dfa47633ba139c2730552149415585230fbe207c2c6921b1ef933ce274849d1b75336680d8fe70bbe405a64ec3010045321e23a84948fbf09cc15482ab0a4a087403a807b0fbe0ef464390251a221692643c3ed1b76321c1a784c726c600f401f927e990f36ec1f692f3026203fc25885a51a22125401180a50146116c124838d190e42fc0cb814319e6365c7338c9c990f134c1a4814902b60c4467c8d2b193a321c6be85df19b23c9a64ec4df193935f66438ce704c63cc2643c259190d34ae69585df1f1a3f7c7a28fd91eda3b1c0d38d7c9a573fb47ad8fa51a5e3b7c0a78e7299f334ac7978cf9143e14ac7ff8f4a99e73d9479e8e531d1245247d74c9d943627d42b08a18990f096c6798cf1193a321c29780d71aa53cbe6958cf90456288267cccf91e5e098c6714cf984b2096c67c4d2b9a5639c476e8fa10de63d5a7ebc37706fa272a7bac0710ed5365e6838fc31ece3e1c7d88f3f006602d40348467056e06cc9b347df84e6149415582a9043a01d403d924d0fbe0d3c2648dbb1f96134c61847df878e0e8483992f3026212fc6dd84d30b4a125405280a308b609241c6818b0fbe04f47108fd71fb63dd42ef8d969eeb3e6c7ba90051fee35f47a84fdb9f3e34a47f48f551cde098c9ba4fd79f3a406c7bb90071ff235f47a94d979fb6342c7c58f431d1a365c7eb4dbb89d213640bb84f108ea16926cbc069035a43d23efce871ec63efc7c18fb71e763f2c7e781ad1af90b7e16382de8457170c11547c5806e3fba139c07b0f8a09cc40f83a31efa113404f8479093a13540b5817b0046142429385590b3e0ab413492b50b82382c3ef84df17911f7e6cb85df09be1f7c38085db18ae165462c47df8d260d643ef4d979b2e1f7e26f8b8e84e709cc2d1827305d64e341de87df25e60fb42638dbb03220d3c2cf85270a124d8c124809b071a2e926ddc4b10b7236ea403c49d09b2064440142738f8a01ec03a82ad04e6392440385a484e71f141568e29271a0ef43ef939104e6131c9b153918b3a0ab471492bb00ea0fb42639395032212b426c9390a72b131c1f68e292576200c9c8c34f26df13a423e80a7033e4dba599cb7d06fa2cca9b7cf831f8a3efc79d8f031f6e3f3c7e58461017a01a49b7538d8fbe1f1403d83c70a0e149c2cf807b078e008415692bb051e0284169807503be132403d907325e604a41a7928aa717137c628537f89ba134a5d2cfc51f7e3cec7d68fb71a063f3c74382c70a6a06ac2fc4807a3ae0a3a3efc7c500f601d45d282ad05d6)) (q (ReplayFast.packedGroup 6 0x450c7cf4fe181320bba7efc3a3089d3f6e0f8828c9f9307cc10f4fa5837a03a40934e2d837e062a6eac01d043d372e0108cb6994b2ec41be8b64992332946ea8c91026e372a661c0d7023132966618ca5027238b2661c133026a330a7d1c2d3051d382e7058a429f430ebc2234f9f8a0a16324e5cb0715422ec44e58c649f1b1e1c7ba8e371da51a0e341830a9f1716544004f899a063e0c12b8f3a827b0bd409e4a9f953e165454e4ca18b9a32827c2c5db0e161a8c1ca86ff205a38dc1498e4f13613db619e814906893da616a8248893f176c24f86ff0e1640b43518e37136136ee6dd907713c22fdc1358b7c93c308ac8f589e094b3137c52c46f39db2349c7ce8e6d0de63d4a7b2cb790ac22db27accc9d14c92bb62ed8aed07153d265f58f49159d3a367468a949eaf176c38586a3072e13d49c34a41827e44645204f558b9e493a7a5ced1226226da7a2c375072d0c6e550831b14293d0e2ed870b0d463d0c71b89d49e870ddc58c4ec5862212fc6858f450bbe35ca72cce3724ce44622bfc5010afd2c4658f8b1111ee2c72685cf431f16342c76286f31cb13d1676b8fe507263e6a797d37919753c9e3fc80229e3f416c76dc4950b493a26252817b1b2e37ce95184d89b2f134c26a844902f6416a6b9cedb1f3e0e4c1c54d1186924a2a5bdc5db04562bb638090190d021cc688c8b7a80d7137c576401b80360f1403585731e4e3a2213fc5b72656481a035c01b077a0f14035827f0276020404a80990e62111c921473182fa127484f427f803601ac719827f24d6112a13fc06b00ea006c1de83c50e6209fc10e82ab0b4a344424a9207204a31da13fc73100d601d400d83bd078a149c2dc85bb0b66142463b84951ae60ab41b5836505d605d48ef838f049209fc1a04d73854e169263bc09f20b6207e9b187fd81fa1ff2398c06b00ea006c1de83c525e614942ce859f055a4aec13c827504fe207c3989362903f207c97984af09521ff439880228ffb05e407981970286497a13fc34f07da09fc9b187f780e21fda13fc0ff04fe12a40be87fd2705207e97982fd240e0d24398c0710fbe1daa00dc06b103e006c81d87310552490c09d4731a076207c8e58f1f02750d7e7288d031f063cec3798ebc832332744c9418f8ac629f200dc06b003604ec40f9242803701ac03d83c7103e01d400d85070a4e0aac1548f2f0742008483982911e8a125464380a50146116c124818f22a60d941c78337097e49fa0c7d2f305fa0d7c1b4818f0322365c398812f24fd1cc673384c9026237cc3988c770bbe3d847bd8cfb1f4e3ccc16180b5004e0fe429a920b1ae531de7d78f851a0a31dc75f4d979b2e3f427a2c07b078e006c283852705561692797c34905fa454c1928364803701ac71985250b3a006a5d2c53514551cc67c48fb31a1231dc761401b8b3e01ec1e383a50742006c0108075103e4bcc15682752576370c5d29153097e4dbc1a48325263213a40ba8730974b4aec17e836306ba0d2425f8ba49d1b2f6c5d18c4915ee272e1358e5c80d701ac2b98f2f22b23a34797915900d615cc81d821f00420f1c03b8f4505de272a7a2c021014a052c6644f318b6a153a797c06b20763c7e03d8f1e9d1345647444f27a0763c7e03a821d05562e0a785c5d51def13342df4b838ae6169424a80a508e615443be824696674c9c59940c186ea2c42035c06b01820a448ac8b831d1b0f14744d0ed010136d626f8ba8987b44648bf4c378ada2e1e2b18b86970701ac0608291103e2bcc5c180c301020bbc1dd80a1014a0b3c25f83eb09e233645fe8c36970701ac0608291139745642d2421b97ba0dd45c1406b8b3e149429080c105224bcc10d9251103e0e8c22a8081012e02646778f7d260e12740358349049a1f7c6da8291187a0a1a035c49d0522020404c8095012615648ac84cd0b7e13c42e084d502d61634134806a857748844e5406ba5e601ac15d85db19962b5c5be89ef0416385a665cccb1436277426f8c8e99970b7418d8b8b19962b1218dc3751c6e18041ac42bb8e021a4c14f8ac924422dba14fc7010d260a7c92c89ce853f1c0433782dd053d086e29280c105224bcc18d83890692086c1e28081012e09343ef82bb1b6b3a344e4cfd722a226e215dc0c104360f141488081012e36d210dc31b06920e24292855901824bcc28a84bf1d123e0c7818d031f5a09a495d82bb0052097479d8fd7043626e44db8e4f13912cc67e48b309d1b3d8477e82931ef51f7e3ef8ccd265e3b8218dc31b01820a441e28081012a0264278923118520c6c0608291078a020404a809909e248c404b85251d1a3374124801d03160a44946908b095e0d3c7444e8d877a030414883c50102024c26685210ab2025404c84f1012e149474691cb040240942698bcb26d23bd626f8c1a9d1b0a446dad24305150a6e10582dd05350c6e29080c105220c6c01f8db5099a3a3419a82d50b7e3b241c68249038e007426b84a69d1b0304148831b19ba08a429284bf1d1a381c2ac85db0e021c1c340865f1d8f09945658b711cde278a132c3751576274410582dd04c93a5610582649d1b3e2c78582931ed139be10591189c0f2f6c1ba8ba29b6b00841dd8249012e020267cc3410e6703b42df431b8e6603042908525052233bc04083bb22b212fc84b83ed25e633e474487f9069e) (q (ReplayFast.packedGroup 6 0x6c18d46719eba4b4c775462d9d5e0a1a18dc43d24a2167c2c6826925760c6c0cd8199209e44f402d87df1f9e3edc5d28f3a8637114467f831b033a038c0818e2d031602540de805d0c5a0d240aa8311147219c4685462d8fbe288218dc16b036a49d4316818b01de16fc2e0831b19962faa18dca63063629d224fc5730a0a3b8c00d859d0b3e4b7422c858d0bea101c292843d240e4aec142849f004605e40cd819901c2413c89e805b1ca21f7c7db8fcb096a286a51cca6314e229d2132c5050b1a490c8a1826491ef05f460948079da601c497c8f8c8ff33b4c3c391311ee913be0c58198893f13bc67f82bb838e0d9a132c3a3196d00b615d8265003600b481d8503216e0eec6ea8fc9043e00640f7849f08b2122482287f9097e153c0a593811aed1fe67988f2e893f40ec10f81ef187500b65fe802d02760aec132801b093e137451f8806893f127c91c86ff205a1c0434082bb005a04ec132801b0ff2134c25f85b9202e28e42938a6914b2080c47b47f9805a04ec15d8265003628fc016813b093e3a7c3fc82bb0746475410192390dfe40b43808681100e2f0452c88f786ea446447b9030893f2ff4132802d0576006c09d849f147f12fc51ccf9d1b820a6414a8f191fb63dda24fc52114d9064683b85a4831f32740c78190852f28e47af8d9b052e3be215dc559005a04ec2b982bb093e1374115938706ea2e7c2ca8ba0947328e414982991b2528e66bf82951ddd23de51f8dfc893f15cc15d802d0ab2099400d852511ee12fc24f86719472177c3384a399e2e36fc14c8f9a893f176c38586a30dfe40b4380868102760e5c85081cb033a127c07a8f85219115fe2ed87010dca0e2459883491ef60ddc1ba85df163e15fc58e48f78276156440385db0e161a8c52c8f450396067407a92d114711cc61bb8375148918462ed870b0d4638dc7c289d48a43176c37f902d14b62a7454f902288030dd41ab42bb8c2215642b9802d0276006c52f88f708b20eec290852508fe122424882bb09ba2dec11588071482406215dc5590bb61c1c35987010d2604ec3fc8e9f09a6135c3988023097e29a42de816b02ee2bcc053823f040209a415d89a5158e3b9c20042bb84160aea47bc525005a04ec2b9842d0ab212fc57688f714d12bb65bd8aed0bbe3c6a47bcd7304162b5456388f715a535ce4f689eb11ee277a579caf313c6082c5654af394a2444c52347318d0212fc78d87312031297e2ac8f49159e29a4520c20b13c51846409802d0276304c2ac85730c224da426e84d309460f1a24fc19d1ae603d42ef849e8c2315cc409802d0276304c2ac8265003618440b583c71b76128c9bf46118332066c26b904f00b644f426e90971f9e340c6d38f831f5a2dec1648029016a0974308449f8bb61c043409031093e04fc5209119147d28c60cc913d033500b6132802d15e6204c0a8c4510b4900b69218573146215642828265003616342ed843d22864aec928843b0e161a8c75b81510332066c0e5904f227a3f3c7818f3b1b4e3edc7c1802d053214d47a28a5e82a309a42ed870b0d461c04349816b19fe3b0c92c8a5b1e8612fc4ea913105ba072c7c1819d1d8a05441a74ec5833a038c0c58e2d037a3b12761cacf24422dd275bc5db0ff2450c38586a3050a3adc011817903321d3c91e499b8a6a266a75bced314d2008c0bc81990336413c89e9010946328c41d192429783294488c8a329463141483e8cb68d731c2c35187010d023d2c5188e11148909967f08ec31eb23b0c00d826508b2034417782cd056a454409d85a11d6e2ff400d845909da12fc8038ff91eee406c7a9839d0afa14d435c426597fa09948a8813b1fc23fb47f78f04962347540bd819884cb3f841d19151089e10b409d8bc11d6e3fbc16c85590a4214942ed870b0d460e54383865f02761fe43748375162213342788e9f00460804114826514ad2f067618fe117823d6681d85730776087c0f791da9e5f47ec1a484bf1f992f068a88ec31fc204ec7f68fef003648e43808681178211642d08f051eca3d648bf911904164d82782c4f11e092f0691c87010dca1a048a8813b1fc23fb47f7842d178203340ef8fdf0b3e3cba7efcf651eb245fc88c820b13da27ac13585869e5f13c466cccd902b63f447ea85df1f612f068a88ec302763fb45e08f2e987b30f47b24f2f8036066467f91ca9e0b12fc66c4ec78b461162761cfe122a23fbc16c801b216e3344761924d1d8e072c89f92389d8f04ec0cc819d01c6062c26984dd17fa4da2761d151216e3f84668813b249a304c26984d909ba05ac5fe8dba97833f7c8a8801b0ab215cc2d084590746148429291f50bb61c1c32f87010d024944769813b1d6e3f847f68fef1782133425f84f11d3e008c1008229245a3b1c5344e9f82f63a7a75bc2cb05152f06598834919363c1427b8f2f1d6e3b0c751853517813f7e7f0915102763fb47f7801b09de3f7c22c83bb01a2168417782cd23b6472e25f8bfd19b13f860528fe0a2ab12fc7a651518a0a167c8a4c52722861632864c9d121922aea87ac2cb0b1943b6282903b252e1632863c2cb050d42fe1358354a16f41f481d509f839e3b5a83bc09525394046781900f9b4e0a647c14fff837a04a27bdcf7b1b420a6477e4ffd9da63b8c038838b06ee1eda7f7c0a1218d3fb667791f69fd3) (ReplayFast.packedGroup 6 0x168c7cf809b03764d248fc83bb1d3e113a057c02d003626c4057878704e6169424881df02ea06e40cd836701ca040a139c2a51f2e14ca057c9b11c660acc2d183bb269210fc23c905519fe4d545888d17247901ae02d834f005a006c0578947043a1e1c03582af04e60e6e14780971c3d09ce016801b00b60d3c05789470f0e4a7c035914b09920a442bd8813078e0e6c91a4265836a062a035c02d00be0a4400d806a815f016c1a7802d003638cc132821d00be09cc15792bb015e05f40cd8103003e3a223c3c19d0a430664071810284e7017c148806b854a4adc40984c900d50996159859f20e6149c08185bb24be06740ba8532815f13241a78f89140501ae7b18fbf1e76369c6818fcf057e07a42be915680b700b400d806b055e02bc771805b0f0e251c10e826904060eec01180f9033605ac9ac406b80b6006c0168787128e167c8258203015e04c414883bb04c9016e0578131005a0a4400d8273055e0acc95d88f7097e016c650820304d205ac5d18bdb1ba601ac64742658b4612fc1f6826484e702bc7718131005a0a4400d90730a42080c10e904b0a4a0f1c8fc924d0742168c4cd84bf04cb462c4cf884104ca09cc518816b1ba5266e6e18c128a4300b400d899a815f00b42908a0b00360abc3c389470a4a1694822845109120eec1f692bb043a04c414884bf00b6490c714828f0046028416980f901d213c40b2834906222ff40574a0b805a006c2908787128e04c429283bb07da412c14885a317fa462a4e5c48925b91e1e098802d0522006c71984bf0f0e08744e582af2576016c1dd8a0a80b7066c0cc8a3100b63e249a24a0b82f23c9a4e5c2910b46267c4e593488f0f006c0168e3305220ac415992bb05da168c02e93490f0e272e21f8cff146126c62cf8ea68a4304c40168291003623dc4a3821d1362272c4f082af2096168c92684bf04060f1c40983a1231607b42e192390e021bfc340902d1826134c26e85e1214230f41ba8b870a41278694b828f012e029476d49cb9026490a4d8c01b005a23dc29289478562251c2938e490a0a1a7247bc131005a0a4400d84bf133623dc4cf82af1f064aec79d85251f9a09649a2805d019616924cfc59f20964adc7e68d03268a096c79d48f7803623dc51840afa00e37047a98f9d1fce3fe480b8e6d00d2119c05781b31aae12d49b8499ba6ee0aca403d117071e06e40cc462f8c5e3ec2402c5091b951ff60388ffd1f1620123b9d207004605e43b947f9804605e491e462f9b423ccc67d825b0c5d1e1e6818f03268a094c79d46dd81f2463a35ccf191a4e094c7a9469d85620acc175828e8ce306e4406466ba6564092308c26b24b1172e19585be8aff09ac14e453b9c4e32ec9a78c888a4343544ed428185ea1002139cbc517ea15944f7426597722e2c2b289dc831f09a40b58358827f082c72c413d85260e52016c02d027a40ec2b98503078a080c8a1858d0a4204fc24e923109b207046798fe109e104fe09d813f13962f4a09fc13b24721c0438586810d462f2c09f8b9106ea446471b89ac827f48e4380868114aa446451d413d805a0f14140813b005a006c09e826517a630a424e8b9906ea063c09f869f0d3a1a4c81685212462136426e816b04e514865488f7c893f3f842d2413f86ea127409f923109b213740b5818f0d3e1a74349902d04e70d5c2d485e4831f0dd429d413f8a4a3df405280a31fc20e346b586b8827b00b41de8281027648e437f870b205a1a8c403813d027e127491884d909ba05ec11590a1004614249ae822b24721c04340813b14ce278480c85591eca464c88c413fa4721c2c35186ff205a1c04349868102762f2c09f818f04e60dd471b83951362446414bc293238109ce61b89d4831f48e438586a30dfe40b4380868117220dd43088e37223226c209fc18f0a4104f6140813b24721c2c3518807005a0ef400d842d1efa113495180a5013211c47f0849d1b2e1354145805d0b4a078c284816b0ab21494139813d0afe0a5c26684af040216fc0ce8329039619c41cc8f45052619aa09ed2390e021a4c2e59031027e04f41ab42738e0209cc5334281805a0f14140802d1dc6127c5e9850515162e6457586dd0416282a36ece5d04d2163235ccb9906ea14ec34f869d0d2640b48e0916e8a7738dc5054281805a0f141409242853f274c2b68b80850348e438586a3003600b43fc88070f0e14ec28291490dba48e428285250b3e163413492bb05020a7c25780ff069e403a14fc70b0d46066c0ce816b03960a7c14c839885030a0425780ff069e3c0a140c269088648e43808693033606740b5817702f6072c92c923723f21ae41408e991d351b7636e8f9e8ff3127c921809f0ff24c140e5817d03311e1e00d802d0a7648e43808ed3093e09ce5b78681159209cc88c46dda60a02940518287003a062c84592e6893f0ef4921849f1f3d14ee2829149247214ec53345cb86ea295229dc525077a1e1c28292430b3e49442c682692576127c29d84af01fe0d3c02f8fcf1f6e3cec3ef899a8a771c04349819b02d6323224fc285240e40949b187fd23f109966948a6314ea290c4cf8aa715520dd42e585010b2a178c38b87190e3a1a0436e86a32232421429d402d805a099409d8a951d1a28541058af686370dd471b42658a0a4524921852504ca1414016849f0ae6)))) (q (q (ReplayFast.packedGroup 6 0x40c09884f909be4d447a88e6b1f9605340388ed701661c2452082c5029e4e3c7cd8f17043e0a4415587051b7d1c2626f848f104113e640c84bb83c213e441184bb0f4a209438487bb0e4e1c7a394c99b1e791c7e07a90a10e3e1c5a393c7270e1300fc01e848f06de0d1417e87cd06ea1f9225dc4f91046027c04d84f10976027c04d84f126a2024c01e87290e7639ac09b87088e5303fc3af44bb8b9a00fc7a8803d1cd601047fb84b309761e9c07a809b002e1ca4080818902623a4c0d480db21a618cc31f92cd02e11ca601e8e6b26a203fc39481370e711ca604d80930e13077c76b44f9813e026c278849d09aa1c2427c93510e5e1d0c01e8e6b2456063439f87288e5f4d4424e84d503c200f4397875f24560634735873b0e7f04dc76b472fa6a21734020803f007a3fdc7a88e6b096612ec01f849d09aa026c01e80170e5e48ac0c3874705fa28fc1a2472f807a39ac07a8017020248fc0c68ed7026e4dea27cc49d01ea1e9441284f905ea3d1a384c09f013613c407a84df0f4a127426f84f905ea3d1c4a346cfa67e3d12350c4bd1dc507860f0882103c21a8477186cf097a0784350809f013613c43f980930e76077c0e7834f1d7d1b3e04f809b09e21fcc2da809310421d7c915873b03be427a350c1e1128d0d2e7e68fb70a5e3cea0f0c34b03c2137c3f2434b83c2208c0f0834b0b6a137426a816b09ba17042ee87010d26137c2da86a1141613e2350c5b506ea13e63a8923f0f990d2e0f084df0f4907862e085b3013e026c2ee86ff205a07842ea84f106961fb470087ef0b161f9c21e87e0869717042ee834b0baa1bfc81685b3013a024c00c848f06ea1a8436787570e921cfc700875b244e13e43a046cf8b6a48fc26987d31c021f5c21e87c68d430274049801910561dd43e78e01105e1e3c91384f985ba082c177821f1df50d2e2da8743091e0dd43cc923f0f4d07862e085dd0dfe40b439781e119ea1e5a0f0c5c100e20d2c2da84f90f6e07843dc44f98e5e170462085dc83a31c2c35187090d9e074427c80bd0731078601e803b097a48ac0f0874702c20bcc350472f869617042da803d00761e743da8ed305e61f8c25e922b03c2428c967472d897a2062393c7e506ee1eea1a5c7270126026c0ef809f007a00ec278872d0696394c9a38d048e5b026c01f8017091e0dbc74d47278b6a027c04d872f091e0dd4396872709e248fc39c4a41807e00f47a883131cd528fe1b7848e9473010401d8d150a6a34b2518c0ff2451282e17a835693630be418a499f8a6a376a25dc48f062612ec815499b807a0c4c729482389be208a4a3c4df104923de26f87ba8f1f20bc3e792270f1d210625a8f3c903f04d40998cc6900f0bd42d847fd85f20dc418a47f785fa488a3d8d22704fa324a3d0c2bd1ac902b60568d12846b00dc11a4787806a43922f7c0650bdd155601a85548ee714d487c80dc8deb04dc6b783f720be1bd4008800323fd19ae71d911e8c5f4dac55a44ef8a1a052a21fd22f0bb10e6e6ff8d03026a3942171c58d19ba155a139c3250b7d086e2da85b701e5075e04a81d709dd062e31f860480d70dd4443405b838e0e32016d2070ee5006e02d83c504e600b40c5903b043a080c02d83bd0ae6006c1cd806b043612bc9b187a11dc601c47c082e30f6d086e0cd819d253e06d40ef914b05da1692035c01b005a016c0c58573207608741cd8273077a140c03582e30baa409477b406b831640ec101806b0f423b8c0388f810f6d01ae02d802d003603fc0cd818b207608741de802302f6016c274818b005a006c07f819d24ea15cc81d821d0736066c139838903ae05ac098820305222e0c16c90ed211e01ac94b862f0396336421f8ca5247215b4385821b0d4632cc1cc8bc2887f3f5c4d089b71ba626e21cdc34f069203fc2ea866b087d09ce016818b2076087402d83bd0ae609fc3fb8772831709cc02d801b07361e1c00b809b05c60d3c51880ff0316127421f4787805a016c00d83bd13621b5c1399025004603f40cd819d01d210fc3c380a505d6452c2d247879d92092419d443fa5220d3a1cdc02d00b6006c4d886d704e60d241c4824b07363b8c0388f75270a1ec21cdc02d00360ef44d886d7004603f40cd817b07360abc15989e1248640fc2d2439b805a0ef400d89b10dae008c07e819b01de05ec0ce81b5204a0bb417585a30a66175c1f693830b7e14142264273805a09cc36b839b05fa016c1de843f0ee6005c0498f1e8ee7409440f8022887f016c1de802d04e61b5c1cd82ed05d61fdc21f46d78a120874293443f85fa1fe4812838518ee029a1cdc02d1c660e6c02d801b077a1b5c1578275087d1b5e71982eb087e0ac410e8772887f09e440387f887373b8c0388f75270a1ff2139c02d003626c20a8cdaf0a9d016e016801b00b615cc13983bb02a20e6c15785a5091211448ed92431b5d01ae82b806a82a3016c13983bb005a40ec10e857300360e6c157827502a21164244849123b600fc12386d70ff105462b98150873700b4139805b0b4601ac82b934884e7016c2b98813248600b481d83c70742087400d827313c201ac1574273a0760f1c1d08573249a08747fd806b055e09d4057c2470aa101ae2d18cc880b700b400d805b00d602bc4a38787043a4a7c13982af073614942d28451248509ce10e82a50a66) (ReplayFast.packedGroup 6 0x43646a081a5017a0af4173829108be00e435790fb0c9e1aac69180670af618f469d456f8ade098c12c825f18d234fc69c8d3702ae436469a83931a8115be29583f508be15bc1ee90fb0d6915be1fa845f0ade1ad636093288adf004c15e80bd0cfa0b94148852b07ea117c32a86e1047215bc69c8515231a34dc1498d3b0c7a15ec69186b50d7a4ca233ec3f508be19f4361932899a704b4666cd3f199705246a44cc1a3b234fa65dd0cf028a34fa65bc15d20d1329603a819c994338dc9338eca963b383c5f84a5197ae0dd45ce4a47948e2cb41be8b76948f0ddc1ba8b1a900320041bb837516391cc63988a4706fa294264ec0b32215325e05b916b0e75323e05c864c991b00840fd8dcb079932260ae834e990b11bc3684c79858e096c8bd4a1998ae15a450c411f823e03ca63bd129090931c623790da87b700441ed4c6d98da3c1c79f82531a0d31b6636825b04aa3332636cee104c2335a620cc9b0ebe208261ec36b037e0d923f1c7e3187a31c412c8c6c987b096c1318d808fc7367c3f18c7e9113399c9b2406b80d6222261bcd6d2672331a5fec25504b6334a46dc847039e236a5e1c15d0f1d2de66fb8b79192a095c6f44b7996f2096464240c186ee03025e0c9a5132227a25d2c15d00c12e7e69083f91fe52e1e1018b83a2321a1c9074b7b869e0cfa3f6c7ed19e92de612d82631bbd2cc62db85bb0a992cbe75a81371c952c7e88c86810d3e44ba588c4af07952bce38691871a351b6e97191f10db616a47024187803e128c26c818709a52bb615382cf06d606fc05349458ad22512563cab504f21b9a55ac023030a48f254fc27d07a6030e15880c300fd0d0e95d83430b192a4626e9240950f1b549b685ad0a3529de267905094e3180c0264a5f88ae01fa52cc1f123f110fe2e4843e948b221410a88d094830bd4135835a947309f41428220945f084472649b39e7e39541898fb0936309a484d499f80ea0aca1d7c3af0996113a4cdc33d0682070c67c8128928f09e41b54945842213f247bc37d0b9220be2b1882f257e176a42dc47924010aee0e082ba906713348fd482f845e26c2415c0190dcd209624e82fd030a3c4a411c5c31be10d561be82f906a92086285858c81cf038c07384d4903b3e9c2978f3290330b1411d480b80ce019473f480196f20df459747ff88da33023fdc0ab00a11fce810837122391fbe3f78f071f0e094479f47ef8fde097c12a8f248fdf3bc412c8ee08fdb4cfc96b47e78416083458547e58fca2acc1058a4c8fcb08441068a2e8fc7095c6c447c780521f1a3f0c029009d1f6e68181371ca11f5e12682490652429a3e9d2b5050d1f3e1d383c88f9b15042df47c784ba01323ddc40307d11ee61ce846507b91ede012804e8f6b11c4668442d885a134a3d6c2f906ad061e0e081868f4f071409647a580ce01946ad479d803e0f223ccc46305324c823cbc2b705d11e3e06591ec8eeb216c3b7c1cf12891dae0db81de8ebf07dc16882468eb744540db81968eaf03a47ff4751825a1d2604a80608e8f11dc1d483f08e8748541ee8741801a004c886472d9f32166a2f8c035006e0c6200ac3190e5a00d400a45a7a1d617c424c8cc289fb1dbc2d384fc8e7f2a2c4ca85690ada2a1c53b83c315011cee22e84848e73090c10f45e18b8a16542f0472f8b72135426c83b125451cb618a8319035e0462394d2bd0bc91c9e285854e8e371b7c38d4721888a134a109c213223100f601e923d01d2008a38fc5350a5a3eea384c28304ea04ea37ec03322c913e62a384068317009c06c80b302de062c02744bb992e0fc495580210652092a115c0cb0076071c2fd41ff85a2029a0f0c465073a0f6a0e8c4032389055606c81a102dd0536145828703fe162a080c1b12331027e21280cb190d027679d83131f5901c605a80508063078401f803d020213e481586ff205a00c488d836f013a1e5c1a282fd0f320dd43ce403183c2053408084f9013e00c403881d08063078408084f9069e00c204fc09d03c2053408084f900620d3c018809f013613c4098815502b601c401f803d0076137c11586fd1c823aa467184bb1bcd1bf6020803d0a6a28e47668e611c1a12ee05986fd004e31e20e8c5c7008200fc0e8876b1002155c28184fb1c561ffa0e8c041007e12f4832881c813b0c440f0810109f20d24018d02b0dfe171c04f809b09e2010401f803d0062027425d88f70e421ed4115848f1ca63ee479e81d1059211b41bd84b3133e07ac8cd44bba0561bfc816803f09be1ca488d409d813a00fc01e84bb1de51a86285922689f3053403887fb09f201c439687fa89f3130c1df880a8203209408084f9013e026c27889470262026c049803d03be1fcc9a181cf1bae04d47174101802e13e40988103020203d404f809b09e21eb435087db223e19fc816911b06ea1fca350cca710651a362e6868d223513e639d814d0d42208225dc2fd068105360a6809f013613c4020803f007a12ec2e192390dfe40b427c84df22364d447fb8f511cd6386452082c50966267c06b81af026a045c0f591b489f312ec0a6809f013613c427c88231006206227cc071008200fc01e803b1fee3d447358d251c3208ac247899f08da0f7c06b81af026a1ab482f81188977053441088031065053e0be89b2829b027c04d84f1007e00f400b80190976)) (q (ReplayFast.packedGroup 6 0x67c050826104c634dc69f8d3d19460c9c19083111a6235040428d35036a41fc6999283054a434c69d86331d5f0d4c754c63f02e13a9e830811a8fc3352409887e11a9a3a4e20e84c68aab155469e47e19a7e352474d813101423a4c69c87e11a6204ae193812a9d3711b423184691a86351c6a2840b20ad3a4e12d82c7033e1f8469881b71a6a02cc35a83f307f20fec6a183e91a8d37766a585df1a811f8609b8d35037235040dd83ae823312d41ef41138622025405082470ebe09340f78d3b1a6e019c16187e10232044c63447e186221d7c69d82c300ce028412381ef1a6e093404a8d3f02ba31a404290db1a9a11b42a38d42897702146a68c69016635040cf80a1006612ec1888ca30ebe093469b8d3b0a8e09746a18d4f1a7a11b416086070fc20fdc2aac5a11a8d12ee0428d4d18d202cc6a080a31a7e353c2aa8d430a8e12ea2aac19f059211b42aa84b51a960704699928300ca1e1a2aac5551bba019c0068d3b07c214a495d4e8d810a353473fc1ef24f902160428d4e9ccf37f46a1408598d202cc6a080851a6607041d7c5df1a950ea686d81fb8ebe019c69d4085810a067c634806503f6350c295846d07f217cc733826103de34da0fdc1cb021205ac0e48065010a028c63483a9004207ec0f781f71a6e0fc4130854b21b6429c23483af1a890ea60428c691cce118c2348d471a8a0ea405184030295399e06d8065033e028430f408581460254050809b18d2021416182c9057a34ec6a08d3d03ee4b840e181bf1a6a34c469981370d3634dc014826121fe1b8618882468d37423c1c292968ae301040539289056a0b541678d3b1a7234f403381e91c5208e405a931f0cb615c434d83fb239a351c2be86e11a8931e6163825b08f611cc23b8d4b1a8e35141fd80b709c619f2638c01d0666399a08cc1b9038e34d46388d4a8227017408984091a85044e02e83f3219e07dc69d8d4f0586019c12181ef05aa0074294846d02260f7c08c8e671a610466356905f0262055c69a81a30aaa046405c80bb250634f46a381bf091645ca089c01d1cce34c408984b5038e352a354cd31096a352c12182d5038e0e3a1d7c58d075d044e69b8d311a9212d46a581e30032029c23a84791a8e35140898c6918f2433a089c39d007200a48b485f90d52044c2f64e67838604ba730ce591a823904682cd051a7539661648d4e9c830b0c6a74e3ba2b6013a717c131022e35240d1815b1a6938b60ab80c9219e01746d980c902bb433c0ae8d4897872f0c6a4412b848e00740954e2b807e0cc42df915301da40942534415882a3532714c52d1a9d37de05280a10bbe37da713c1af006a0c4c70f86ab22121954007823c9c3f0024005934a9c1f0b5465b8d3885bf11a416f4e0d9a620ccc6a04e05856e0a4c172473381d61cca6fece5b1a9137de2788d4a9be3117422f8de99a8a1d1c6a14de7826204dc6efc1271a61376e15b829322ba44ca6ebc4b51ad5372e6a38dbf881635226ddc1c709e1369e69f90d91a6d367e2098d489b3700ec06480a68583019c16086aa9b27050469f456fa51e117c2308d430ade352a207c3a9081d36261298d3f064e34e26c0d153004535fe69f83271a6135de27b8d4a9ae7352463c91be9adf13dc69a40bd9a7a097405e82bd25760b941498d3a9adb031c9478c691a4609740148d289ad704bc6984d658296026402e4d5b837214ca694c0b700a1348e1fb8d2182ae31a2376c2932339138665b8d3903de02f437690fb0c9e11b401c825f0a524aec9588d3b05aa4acc6a081af1a62092c240c3271a7d097e1fb846d0de245a41ef825f1a8a13842408d4a85cf15f415b806724e60a4c87386770c3a0dec1734d1b828e410266cc3f307ea3362336c2c30cd9344e13e844b08f20eba682c75f19f30c8469f4cd9a0ae350a538c06727251dce69d91171a6519e60cf81a7084f0eb46a542e984764384868800114e108ae065822b07e60172115c22b017234d40abc1571a7d08ae2138d4d058e11b429a8ce319b21bb42cd857b0cf21d0c174837b1a8208ac3b9839d19e71b346a24ce384b2095c6a68c69196e109c6a34cb7834a35343da8c691a7e32dc6a44cd98a6a11b487d865507ba004c06e4c7982ba34fa3dac0bd058e095c1fb87fe8d9b11443da46c1899e419a2b8c52d04b2194432d869b0ae215ec2be8d450d82419a115c52d04b20ae401b81e30016004c00281e91a760b4c144828f05220d841728d330cf243ec303927100a2350c634822b1a9611bc0d687a084570104169847b038e08ac9448d47018e118c99081a11a6915c61b7852d04b20ae48e6846f1a96071c36681e91a760b4c2b8938904751b362968259057208e42b8c65b0d9a123c2b847a1857200dc88686232166078c0f4864f052234ec2cd926d20f215ec1ae906c8d6b14b435a8c788d83067c0468ff108fe1b849478d350342069c36046e188ee0104296825905724a2469d86510cb61a6c2cd857b08a23fd2360cd4b099e34ca35ac0010016430233ec06908ba45ea2b7c1bb08f613c2240ccff1a6606ac0d48d411a620b54199848084bf003415e80bd08be00e430d41a5857a02f422f803907ea19f42b787a104c6096412f8c691a7e34e469b815721b234d46a081a50d6a49c4006861a8d6b19f42b787a104be34dc1318c691a7e055c69a82591a72) (q (ReplayFast.packedGroup 6 0x29c469d82d31a1a3502115ccb70456351a2b8c05507e6052a0e8c57108c611b46a381d11a8515c601b84ed0cd209b40748d3300ca03b40758c71003e188c33d90bd0ae235043d38c6902ae343469a47a78cd203a4699806518e209b4052801f00221e9c6a1853521c20c4466947a787e2052c29483f322f515c6052809705a634ec0f48cbb01ba31a42b88d428cd309b4052809701d234cc07680eb003e005c008808d034206ac69a8d4102ae345c16a8d4f18d234f469c82570ae2350c3da8d47013635222b8c0110ae2353482e83f08903348c3ff8c6884db09b46a08011071e0c8c69f43af8022096412d8d3d1b3631a2136c0170022353c13680a90092029c6a38475075d09b66a7826d075e121c00f91cf1a8634fc2408ccb0f4d12062408d390a6a00dc0748d3300ca31c40d58623217a0dbc07680eb003a0c441958c6b047a43842df8d3b03ca338c98c8d371a7a141451c9296890f11b42348de884db353c008852919b21754096826d1a9e177c6a5885b002213c2136c0e91a6606ac1b784811a7203ac638801d178634ec0f483530cd209b41388d3f052215f40a28d4518d2121c53882531baa34da66ccd4f01d234cc0d5836f090234e401b806501da03ac63880d5003a16fc2858bc31a7607a41a9866904e215f46a290cb090f007c00b801108b6118c23684491a8e350c24391ba8cd3035433490d702e12f0e1b3828e890312045e1454b8a92152c2df4c83802204c40964c7198e2353a63cc01d049131c640c82b5003a091c1648d4119f220625e1c01d048d2e966a98d30903334e43a4c2c71a9d1c460d881ad034e34c46998d3501d200446c981288a6f00841f8874707da11ec6a28d4f00d2206469c871103ee34ec16181ef1a6e352c0248d4d0e9231a413080290a6e06c40d98d3118e235023a4c7491a95206623d8d4b0e2235343a18c690e93055c6b747438a5a31e2388c4111a911af62be8d3a803300740088d6b08c6012429480350e22006469c81f70a8e34ec6a680670586188c368864f0d7a166c2be8d4519b2121200cc7110092078c00c8011058e1d0c03380691a76351416581f108ee34dc6cd80a718d203341298d35047204dc8688603229d1d0e163803508c601240f180110d56195411e83130e9a3502388c0190362068c0d78d4b1a6a350423d8d168b97118c2368d470dee350a214c1af006a012409b85cb0c12180c3038631022e002421446098092454c02783f307ee0fec6a18d4d0a8e0fb22e5c1af006a01240008003022e43ac214cd4f08c60b24355407184ae01c20dac13103bd057618080ed0b9504ae008838e82270f3c2d085508137050c8814087a17a31aa008c0111906350a042c3a1236d012605b80bb02b900460248d47002234c40db8d35038a35da008c0491a8e117c0088d39033e35240428d350176021c25a8d4b038e07046a08d3325060b1418980650f0e04c409b8c69083e1d22043c0491a8e021469a80871a82071c6bb40878092351c0428d3508be02ec37a8c691a92004469c8095058a389c2978d4d08522e9469f40858092351c22f80111a72055c0da81bb037231a46998d4b1a8202dc25a8710809301246348bc31a7d01260438d4d083201241f48d42809301246a081bf1a6601940e38d4b038634c469080871a9a004469c819f08d612d43e280848093021c6a68085009234c40db8d35016606f46998065038a352c0088d3904ae004469c82c5006e067c6868d4f190a19d2024c049002234e40438d4d0136095c042409b802234e40438d4d033e45c405a8084810f004469c825b010e02cc69a81b7036a06e46988d331a820c4c024809b1a3e18e482f8005217a182408985291031021e04380111a72096c0cf8c831a8614bc1fc8743058a3504690812b21860152690c1b9038634d409b8d309907028c6fe46b584b60b1c35a4087802234e412d8087190634166a5846b1a0a350a641c0111a72067c0e281c7037634c46418d409a0b119c6a28dbf20ad320e6418d348a6f0fec68244ed817202d40aecd211a6904ae0cf81c3037e071c69892830a6e352a089c04d00a602dc1fc8d4709da350a04dc1b7036a34c48698d32802300440ae8c688023044c0508011026204ac69f40118136044c0db8d35016600cc0e28d4b03863504008819f009a181c6ee875f1a760b042378d4e9bbb1204089409b8226028404d80291a6e07bc12482470baa0cc40928d80822705740894d8999f235023f0c5470491044e69887e102263522682c4610df91f8669a81b91a8206ec34dcd4b0977177c6a741139a9e31a409b80b30022067c74d81130976000400180290f0e34dc15e82c31d1a34f434d8d3a897704dc00881130166067c25d804d00124ae225dc7e1006600440cf80b3022643fc8588d33059206fc6a04011812a004409890cf18d201263f08d4e80230254024801082bb025402440858b4234f2024c15d1a7d00460cf80a118d202146a6801125624aec1268d371a760c4412e8d891a9e019c1618d3d1a6234fc19085a10976351c69a8df1016e06d494187868023353c0088d31038607146ee4011810a35346a785471a8611b4634811b0022352c0e381bb0091046e1a48d3e809312ec69a40119a8612d46a78529033e0c4408d863b0d6204641f08049001a00443c382c9058634146a0408598d2) (ReplayFast.packedGroup 6 0x346a5810118e2035400e822b0c3e06bc6a0801d0829155623c8a76845700346a5804b1a66004403485f71a8905060068d4b0202012c69980471a6231c406a8017003a00446a3920908ea34d405381a3019631a409b84eb099e3514034861e8203005c00880a90092029c23a8d46801b00740a08d3904560b5437081411a7208ac16a80471a6206c40488d43096a012c69980f101de31c406a801d020218ec35885552212019c034800d1a7635141f083610a5236bc1278589066a16fa2aac01d0aaa12ee2948248845712ec6a04141808e34c40a083130ae235020a0c22b1a7a02446a18d4f0a6a05040238d31036212d463880d50aaa387c8844571845634f40488d431a9e14d40a08011271105060488d43008e34c406a82cb059e34ec6a083130282040225bc1310a6508ae6a784ed008e34c40d880911a8612d463881eb8a6a338c06e41d18a6a353a06ed2150e820f82025cd4f03a234e40238d31035202446a18c710a6a11b40f580dd1a7a13b4115804b18d20c4c31b8d4081bb07ac0488d4303a234e40238d310352035416582cf1a7635041a9831301ba1c3a0f5c0911a86074469c8535008e34c406a8017002207ac25b80a9009215540538d47062611d42388d411a9635148ae8af2896f011c69881d11a72012c1898d4103d604aa025c0911a8611b40238d31035231c403280350c4a1ac431190bd03a234e429a80d50f0e438411e8ce3002634f41ee83f30096412c63441eb8122350c23681d11a7214d4023816b1a6206a4032803518e2035400b801106220c0407984970aaa188c31287872212438485e86b1096a12dc671823d1a9634f400981e503d61bbc1ee865d1a8e012c1fa82668aab02446a180471a62035400b8011015201240538d4708ea11c46a58d531a89074600e81d10aaa13b41168d3c8aab15542e582d105aa34ec2b88d408b97074463c45558122350c2368d4e83a300740e882d5082b33e412341d1882a35340e8804909da15520e8cd41082a35342a081d10122350c6a7846d008e34c40d4806518e2035400f8017003a1e1c0988d490b9634f48918f0b204a107426245cb9a82353c0488d4308da37dc00e85711a76172c1a88287052202446a1846d008e34c40d48065006a31c41ba90e28b97011c6988065035203546388035219515c60238d3100ca06a406a8c71006a45020e8c0911a86353c23680471a6206a4032803518e2035418881d11a7a13b43af861d1d5e34ea20ac16b0122011c2ac821b166215342dc80f2882311cc6a3411381de03c42a540918b9631a42088529082a0c440238d3118e2007c00b80911a720c4c6a08113010606c40d181a9021a352c69a8d3308f6445c68b8d3b1a7a07a412b823921a2180c2b84113808e34c420a80911a720c4c6a085cb18d2044c2088529062231c4008838f0c6f0b3c1698d3d1a7613b412b8a708123172c63481130822105418880471a6200d400e854722461d7c1238d4d1a7a34ec16a84ed04c635040d7809125660dc433d87968b97367c00f8d648b3302640a544e59a8e118c6a74487808e34c400b8011090d104600f841107e1121e8e980d11a8245cc1898d388823105418880471a62007c00e80a508b611ec239824f1a96351c6a78d39036201241f683f31b3e31a46a486b50822353220ac0471a6200d4638801f082a116c23d847708e6352c6a28d47036201a402486250d86121c1f683f30e75121e20a847b1a96011c698845b036211cc6a3804901aa31c423b8d4500d235243c3813107ca131a20ac01f02960e062028d4886db13e46a6426d84ae01c40028236828318dc635409180ce011c6988c7101aa00440d780911a7a050469c82cd06da45cc6cd80cd18d234d409b81d10f0e172c6a741d1859a0074370414186da011c698831303d206bc033803518e2007c0a086670d5609c42cc8d4e8123011c69881af00ce00d4638801f012234cc0e88d4504da34e4189836d02821a64355920308ba119c69a8d471a9633840bd904284db09b41b6c47b0d3509b60488d3301de03c42a587a683a3024469980f101de007c23b81d1082a34e20e8c477012234cc0238d31035e019c01a8c7101aa007c0f483130282199c34c86ab04e244cc1c0857b05ba1b0485a8d4b0cae139482f92f4828319548b68c6a812303540238d31035e05c40238d31035e019c01a8c7121ae0244089c45b003e353c2318dcb0295011e0238d4e81bb3aa432940478cd209b40748d3300ca03b40758c7103a234f416582cd1a7634e437d8653008e14a43288cc118d2096c6a680dd20ba350a06ecd39006e11b430e80490226351a023c6fb0ca609b40e88d3d059a34e401b80e91a660b3c6a082cb1a760d4c0f480eb06da19a40328c71090e18743e68d430a6a03746608d3f18d202cc0238d35028222823e6c26d014a1e9e00f83f08df703a4699826d03a234f41678d41059634ec1a9866901aa3aa220ac54b07e107460e88d39082a31a400e80eb01da1bec69f80e91a6609b416a8d4105a234ec1a980eb06da0c9c6418ccb10c91bee1318d4d1a7e0c9c12585450f991056136809719750746136809703a2095c671825918d2350c37d8d4c83a313b4334826d014a03a4699806518e2007c0e88d4b08de1e9c634822b1a861ffc294852d082a0faa3ffc1571a6a00dc27686230cf6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15541f04141857a13b46b98c6900664844301800d002214a49588d370f8e04c48818d350282379a05ec0bd003211fc7e940bd803235cc63480110432350c22f80bd0a5215142a08d4f057a097c169825d1a6e34fc27090d919460c9c2cd8d41063a34c42bd85df0b7e06bc6a585f91a8a11e4265916685a713b46b98c690122001c01486f11a6e1abc29281ef0cf64624110425f9ae631a430186a704bd02f610c8d4300320b646b98c69256234dc014825d0122182c33d80bd1a9d08662a3841482af15f43364019803234f208ec75f211e0ac2080c11d1a6902461fb8d28803300642cf8d4c8097094c0f280291a520864325860a803335cc63480190a52012c69c81570122350c2958d4e81230b346b98c6905a61042025ce29003335cc6348019007e34e412d877b0032010401f85590aa101268818d34803335cc634800d0032096c1308d391a6e34fc84781ef06520c746c040199a9e15646b98011090e006469c85510a6e45f40538d3b01220b3c03386511a8219546a48caf1d36355c6a54019890e353c2ac8d7318d200448b9845b0032350c59880491a8e11c423a8e611a8a352c025908f1a6e04041ef40538262049a025cd7318d20e7402586b10c1a01a41fc80110baa10a424085f300a602cc09885331a690126006804907be34dc84781ef0baa360200cc2cd001a004437b83e71a8e416c1218018890f35cc6348011097634e40ab82cd256e34dc24383df1a861bdc1698d468ae3429c12443df9ae631a41fc802908b60034008920d00a2351430184790d4e352c1ef81190aab35fc6eb44bb9a9e35cc6348011058e14dc05380910aaa350c23684ba8aab35241d0840507d514de1638d7318d2116c24384bb0e86350a25dc3f90bd5121e6b9810118d112066b98c69001a000c0148d37211e07bc6c0831106622e92214c1b103663832169d2b71a6e00a416984771a8a10546a683fb04c2325a20ac5370fc10b4e095801125d108ae6578d4882af00440959172828304dc6bf412b9936033469a80d11a8e047669f8311064e0c84194831d1a6210a46a04115825234c2080c0b31a6a04046a4815b1a7d040600880b31a6a02a40ef409198d213b469e80491a8e02a405282cd0596353c69c8d3b0a5a096c328865b0d6202446a1804b073a35142288d4901bb105c24a409198d202cc69a80911b2600340088128812302cc69a80491a8e004469880910262440a048c4ed1a7a0b3469c82cf1a820c4c12d8d4f0a5a0b2c69d865121a2180c32b905f0092351c04181170006014c1f983e8810f0acc936404b87f249c2023c1a72551005e682801108b613c2006c0911a86012c699800d08d611946a58cff1a8900366a7800d1a96021c0808115009634cc0488d43008e34c463880d5002e004408e8d3d232e351c06e8d3503461bd46348d9b019211e48678d45026201a487440dd81ba021c0068d4b002e012c699811d1a7a465c6a38115028234e463880911a8614d40ab929b1a4631a423c8fe11a32094c6a286af1a6e193c15286bd0b350376043800d1a96005c0258d33023a34f48cb8d470122350c0a08d390a6a040408a80471a6231c406e81a31a6a055c240411d8122350c0a08d390a6a00346a58087020204540238d3118e2005c67180dd034634d40ab920918d21ed46a34087822a050469c80911a86011c6988c710256021c6a785351c4e350416782d31a7a34ec6718e0f0ca2351c32d86b1255a4a1a043c0a5022a050469c800d1a9602446a180471a620354041804909da351c69e8487059604746a78d3b0c7214d4043412b9a9e04ac0258d33001a352c2678d45022a050469c80911a86011c6988c710a6a389c9578d410afa0b4c69d412b814a04540068d4b008e34c406a8083009213b46a38d3d090e0b2c08e8d4f1a7618cc35b822a822b050469c800d1a9602446a18011022a012427681011a8e34f40528487059613ac6a78d3b0a6a31ac9ab822a822b02446a180471a62050469c800d1a96012c69980d5002e04ac0d181151a6a055c63485551a9e351429a839d082a48246a387b50de234f4356929b20be4a7c7178d3e882b0294895412b828234e40488d430976350409582cf05a634f469d8d4f00ce07a429a8ce3263d04ae20a8311097604ac6a044bb808e34c40a08d39062610566a78415028234e40068d4b009634cc0488d43008e34c401a8c7101aa005c29a84bb0d561e1c87090fb0caa04c4671823d1a7a004c8cb83dd1a8e0fdc8358c68897700346a5804b1a66005c00880691a8a11e42679063014d10560068d4b009634cc00880a5082a01a43918d44882b105469e81411a72011c698803518e21aac32a8d4f0122350c638853519c608ea20ac1411a7202446a180471a6200d463882cb1a9e34ec29a8067217231aa0a0c00d1a9605041688d3b1a9e019c63882cd1a7a13b40238d31006a0b546a081af0c4a1aec11580a5002213aa115c04b1a6602446a184cf0e2a35120a0cd4f045605040488d43008e34c406a801d082a31a41fb8c790a520f7c356905f048e0c4497a8d88845705040068d4b009634cc0488d43008e34c4638801d0456043c6a7841518d204dc69a85551a8a12ec2fc422b828208ac6348d4f082b012c69980f10122350c023801f002e007412382491e1615046a68e2d034a34f2115c0471a62) (ReplayFast.packedGroup 6 0x160288013022a34c46b98c69009204dc69a928f010a180c0028dc71a7d00166b98c690026024c00681e3000a008c04883a11a8502160078d7318d20454698804900a2004c054803321a2002c368810d035242d46998d3b06c233ba005c06700ca002c69d8d33070e08da024c0531a7a014400781151a62004c6b98c6900e202140d18d35251e012405e8d428093045469881b10091015600981151a62068c69a928f0362352c0548d7318d20154691822b1a8502160298d3d00a204546988013015202646b98c6900661b4435590b10f8a180c32a800500aa08e41f983d90a520fbc6a14071822a34c400980a91ae631a40338065011234ec69983872189014e028800f022a34c400980a91ae631a40668d3503464314188804500ce01943b94045822a34c400980cd1a6a068c0688d47015202646b98c6900661b44301804500a9014608a8d31002602a404c80971ae631a40198257075e094c69e8d4d1a6e03440668d471a6a04dc0d180530da21aac30190fb00a2001c0018787045e1bc40428d4280a3004c05480991ae631a4027804587ee399a00cce5b1a85003e08a8d31002602a404c8d7318d200cc6a081af008a34f406880cd1a8e34d409b80191a720c4c8b8825b271e35340078d36803304546988d7318d2004c0228d3d019a34d400c8d41211e34dc1d48d7318d2423c69b8029002604ac08a8d31019a34d409b80d11a8e06bc054803304c2448c3af8d4d03f234ec2a282c10c0e1822022c0191ae631a4022825d04ae040469b81ef1a71011600980a91ae631a401981151a6235040d780710d56195436886470c0602640288d39062645c4870826d024e14a402280912306350a028c0191ae631a402880291a6e06ae0f78013034b025c1234051803204546988d41035e35cc6348033002602a403886d10c06025c00680112162379c69a928f1946014469b40718026024c006806700d234ec6a2807114b234da080c013012e35cc6348257048e34e2038c019022a34c46a08d7318d209740388d3906261d92038c1fb0033350400c8d3900e200340338d3b03ee01a46a28013012647e2028cd7318d2097400980a9013201446b681008283045c86187c680e3045469881af002602a46b98c6900661b443238071024f045469881af002635cc6348d47251e034469a8d3d07263272038c1151a6206bc6b98c690066004c05486d10c060264049800d08fe01c469e80d31a7e0c74194808d1a6e00a412e8d6d0dfa04066a183fb06d902360f78d8080e3004c6b98c69019a040200cc311022a34c46a081af002602a404c8d7318d200cc00c9171271e096c12b8d371a9a34f40688d47001f014c36886ab0f0e180c32a8003001e013c11e83f70a52101c6a1405380ce1db469d4019862204546988d41035e004c05480991ae631a46a481371a6a4a3c0668d3d04ae396c6a183f70282000400591e100e1004e0468d4300a6004c23d87111a95004e0298011034a34c40d18d35036a02346a18d7318d200640098d3904ae014c0d28d31035e35040088041251234ec15c84ed024e180c30590d10cf6194417286ed0a520a4469b903307e106960468d430032004c69c82b91ae631a412b800d002204bc09483110262049c30190d1047614a48c14127811a350c6b98c690032004c69c825709da01541f991b080a702346a183a1011a350c0d2814b034a049c0468d431ae631a400c80131a72095c27684771a9e351403483ed0a52014c3d08d40834b02341c08d4280a7049c00c80131a720ae46b98c6904ae13b4019800d00224434870800506220c4c85880531a61049e6a48e9b1a9d04560068011022902360068011024e02340d28115999a04a2086c311001a0044098810d1bbd043e098800d0022043c08a4127824e351c0d58d49001a004433c8d35036634c40d88d4b03a311d489541b3828604a20d5c0131a72074400c82b91ae631a412b84ed001a00440d2812f02520c4409882e8834b353c00c80131a7234c40938d47057213b4008846d03d612d4213414180661b4435586fd2356180c32a800500aa044411b4127802634e46b98c69003202f63da8d4e802700642768d7318d202f41688d4f1a76004c6a381411a860fdc0d28219024e35320a0c0bd014a13e400c80131fa501261158d4a802702f400c8d7318d2050400982631a9a108c6a44013856a353c1688d3b05aa350412f83f309da35cc634801105a6004c301867500aa343409880488027019c2768d7318d200cc33186a50da206cc0d5837f1a9634cc1388cff002624ac6a242d39a9e11b42018d42843300a412e80510c1619ec7024141817a0b4469d8d4f003213b46b98c690282353413182191a6e193412fc57b0afa33ca10cc1411a9a00fc00681ef23f207bc00c8d7318d2098c05e82d11a76353c01f800d1a8a15f401183a1074e350c2c983f913f905060a0840d1a85050605e82d10282351436683a308a23e7c1e44141817a0b4469d8d4f08da0b546a0801909da35cc63480331cfe0b9c69b41279cfe34da05ec03f002202f46a390ef1a8a05040938d42828302f46a3803f00222462093c0bd1a8e00fc00881270bf6352a093c0bd1a8e006400680111a92353c0a08429034e06c469a8d310286049a0a0c2bd073a119403484ed1ae631a4019800d00221aac87d81410e1a)) (q (ReplayFast.packedGroup 6 0x14ce6ec881f1c61120e77f828087ff2ecc2768bec87fb214c0e789388723407c7cf42898406374a0b8c375091d05462dd85b702a101062dd84bd20ae01040f981f903fa0bfc181859302e216ec2db83ed0a9e40ec2ac9057029611ec91882890b8e176437f839116be2c6455884e113810e4681683910bd22dd21c8d02d06a70df488d4289a0ae052c23d92310a32312c8f88c4e82e312f482b814b08f616ec02081fd0b6e0fb40fc854f05fe07cc81d85590b76164c9188b6518ca317c58392fb144101062998041097a052c82b847b2462026405283ed237605c46008c0b0b8e48046048353180e0a242ac931113ee084456f4289a402302460589f70ad20a221a9c5bb0b6e0f1481d801b0ae601fc2a785a5099a047488742898da616ec2db854f0b4a40242be8f79051e0a2497b82fd023905c625e905723760fb40a5847b008214cc04c92010a8205c480986d307f601746964171897a415c0a5847b2462010429b853307da04c490085410b86116c05180a5079e151c1e29207099a008c1c8828f250203540758e210aaa4e1c2ec82c90e0e1acc1fe83ff090605c473e8e911c4a019c2be878706fa2eba0b8c03300ca1aac30e862b0c7e05c465e83531bd915562b38bab189636145af4547899a48c491c86ff205a306c5a285e917951506918854118ca029490384cd07220a3c5d88b6506fa3f742be8f6a8a83481c266839117622d941be8fea8a67010425e814b20ae11ec91883ed0a663bd21c8c0a3014a481c26683908a6f03ec0114533a46212f41e29201099a10348c084df16ae314462585cf0ace47c227cc121106513b60e78238831706840c5411988d60462272c5cd15e1061e21c818689c315a451744bb8376077a243c01d1d11095e12b92a68823102c208402987f600a204dc1b7013506ce0db81b2890302ac3db41ff804a1fea01fc03f03fd118603187a48853031452f442783e2278216fc03705bd108e17f8dd0882b159c511441188e6452a206c4df18010fa682b83e908b10ce620191b286630cc419c83aa852b0a543754407874611541e440298052098469443f1899e41521efc5b518f50ec624583e519910ebe07e8724849b0b5412643a9942615a462142399e8a449491c40d395fa245411c8b0480af015c03a80d2874f0df417c868c870f12745184239961e40ac37f902d044a2bd424e8ad50472014c7214201848608021c0c2f90ba50dfe2e68375225e4cfc2f2436d81ea42ea1a3c64f0b35093e127901f06c90c1e5978cfa85d303ac18342e78782006a172c0670cc90b4e142820085a3118c71a42c187123eb215ccea31c7204dc66b424f85aa093a138c4f525dd09b610a8a86801f003c2dc924884bf0dd491c848f0e1613d43518f44847b16b42c2423b801a153a11ccafd15aa2b0c11bc375223508d61139147044508ae8d185908433117c37a418b8272062a0fdc30105fe4b620f5c2f51c2507961d5814a836b15dc64541af8aee149a0d5c0e3031104ae58b8b28824f00842fa828c8237144c007411587621132087c211021b0bd4878410182023d6c79082531a5d04065fe8ce704c23ba205ed2011042411c991409382460bf471e409188f24a62047c4df189902362da85bd067d021e3ab833e810b490c3e7858a80e300fc046406b857e29c202ac7db1d79014e17e801680a30a1496c40499ea60c4c736404584d60d5201dcfd3072900661bb8e36802f48fc6e182bb24c9004e13e85908023008c2898285001f10f42c8400d8b7616cc19e400b8076107c9b1400780d60ddc1be8894800b1184058816f0c8a435c35d8615085e001c0374003886e4802000c0010622046a000c001000a00040018e411a75000e00b8d41001e34e400181151a6235cc634800b1a6a04dc00980a9001a07dc0088d3321fe00a469b82a5043d005e72c800080234a84652926c801f1d2400040038002206400080031cb23502001c001011e000a005c00100260334002cd3d057a353a000c013000215bc0008d73000a004c00b80d2800b000400980d109c9000600780051a720004001ccf9022a34c400980a9012e35cc6348247049a42bc69b825d04c234f46a680d1019a151c6a38d351a861aa437a4001800a34e40078001026234fc19083468003000c02a860b0cf6045469881a91a66003c0028d390002011469e800b065a0cd40088d37003234ec0fb80868033004c0548e048023004c049800d0119002e009800300aa180c33181151a6206a4699800f000a34e400080451a7a025c00891171a76369c0f38dda8007003c0028d39000204546988013015235cc63480332162000c01487871a6e0c440d54001822a34c400980a9012e35cc634801100ce01940448001001234ec699804d06c2180c31891bd022d00166b98c690022001469b81e5002602a404b800f00a2006430190d1046e0c44005866300a634f46ed8d3b047204546988071222e08d40d48d328017001469b81e500a2006430190d1046e003c00980a91ae631a4019810d00161b4200cc0051a6e35cc634802900a204546988013015202640268d49026e34d494780910031001602880130126003402480850c06001432d8655217a1ac405e806700d234ec52c8d44817b35cc6348013022a34c409b8d35251e352405480330d564bfc0878d4b195e350c1fb91a90121) (q (ReplayFast.packedGroup 6 0x125c1168537097234948f18e1895eb15642a8854f07ce16e42878af38a6e12c2578c34f098e2b7c3708ca707552bb608c85d50ab207942a8854d048a142c286844b0c660eac247836f06ce0f24392817f014e12442d2917708b12b7e1a784c71f9528fe51f836495ab0d3c19f8699838a1a62563ce9f066210e40114a5988960cc21d5c40d0ace3c02198c55509a5021e17e808706cd04662ac85d50232297c25f8a5906622cc48e8433188f6052c2788331075602540dd805d15870c740b34a5f8aa2153c23d84ee823312fc52c813107be175429483110ab248e438586a314be0dbc2478a77048a0cb419983211ca22b0c7db84b5023215b42b38a169587415c1d581e50a9608b404c80a302ca059c1c69053197e077253bc5510a9e14348dd803a94bf296453b8a5e956b088c1564a77897e3d3418e85d523a1297e2ea85590bf2153c1a281210e4929661ef834f098a1b8452f84dd09d2123c0b8836f26fa296252fc559069e131452f86e114ee17547a6832d23a129de2ea85510bf2415c1d581e523760cf404c85a5269247da538c56713ad1b860ed8ebd07be236c2b4856d0dc1297e50085690ada2fe252cca510ace2dfa51cc4d309aa112c7644a2f87ca1542515c47303c91d3e3a7933c944f3b241c681c71447155426a4a0f8b72153a4fbc757068918e60bd863893c3127421183bf076a008c3cb850b090d254e1b78224927328141df8a0e925708945ef4919844a25d2459c6ef0a951ede2f48c028bdf080c15845d38d1235e2200c23912ae08e45e28b8b167e303c5ff8ae31816174c5fd84f52682421c16c82030cf61eda15bc46f216508e606088b3047203041128b80847308e41128bbc84730be48138d7b0c6a08e496087010e1611bc34986a306aa100489782b70bdd245603d8198916703041128b368f5b0df481691050f5a424a346c1110d191eb626e88b30f59174e3f685d309ba22ce0b587348b27164c8e045ef817217ba18ac75f187501ae1be82f90b8618d48138ee50e021bfc3858d7b034e1a4c34486a308de0d5418a912f017201aa060c0c1164603041be8b6c88ef4c2423b92008dd71bac900428da56a0a32432c2fd03820d9a42dce47068920ce23d81e4905f158c6064819898e3af23ffc26b242d1fee07980228ff3392c67d8faf1f5637e47d380271aa91f9e04b904c8fb7384496382030f9f03d43e6438186e2073c84683808f9b498c855867a8f8f4c3406947b78f6e2b8a3adc7570eb51f167d2875a8bef16e42de85f68f6f085453f4031806237ba327c0310c9d044e01881128aab00c42aa42bf80620afa3dac031212914de01885368bf700c42fd4273806209ca27cc03109f10b5601882d4875f00c41d7422b806208aa028c03100a107ee01881fa812300c4048472580621c923d3c0311b011e960188aec8f4300c4563479780623c2a3bdc03115691dce01892328dcf00c4373476d80621fe23b2c0311d3100b6018802c8e9300c48fc474380624d8a266c03109991d060188af88e6700c49034723806248f2390c03123a91c5601891fa8e2300c4786470f80624b62386c03125c11bf6018917c8df700c494d46f78062345a37ac03122f11bc60188e8e814f00c405340238062008a377c03120491bb635492268dd7415c2ab46e1839e22ca0ebc07703ad0b8e28582e2856301ec15846d18ad2156c4fd46c18062141421e8591050a1554018843d0a0a164414286bd07762ad235ec0312492061421e836104551ad613e8c9300251ace018817d258a111491e414f829e370a357c0310aaa1c84011401180620f24924818500211aa601891a2828309a47cf40b5816a0502132c03100f60ac433d82eb05da498c0cd8def09124d2421b8479086a0994225869c84cb007413c82648d37090c8d746998e6604a2348c2031f0119f603480651c4504f61b8813d204119ee03d82b28107020c027409d813a394233cc4af020519d692985b9248119a6142836a8ccf4914332c5bb244d198e24e90288cbb19743318c670ad63042331c5650abe303a32ec9ff144e1574515465b8ace15b44eb465786e220ba328ced51b7a481470a45999ce23b746e292051c3908b6204805d074210242cc41a5845a017404c91b1045a017404b92b103de0694328822d00ba025c95881ef22c104660d884b51d4e046232ac06300d23582265c4cb08f23e82327c5bf0aab1294251802282270f8c0898022857f16e42aa41d383a61afa116c421208a07bc15f822d0b490afe21082bf0c9d19460f7877d0445193e8478421208a1692326c3a30782192e7cf8448857f4644204877c84df3b7c76785351d5507a60f482bf04dd191e04c809509e11916289863f84f6163231dc27d055d18e625280f28c6f096c1fd867c8c6b409c8178e9c8c67112c9184623834e06c471841a5834a017230fc7e713b918567ea871f1e7d09ce2668272809b009c05981390099182e03382b70d55182603380631b1917ee2bb82d48bf316dc2dd854e80fb01f422c45f783ca155a2f9c301231d17ae13483588ba70dc434885468b9f031c02e45cb86ea4bba2cdc9530ac623720b0c10502c1164e134882087bf0f7c2b4856d177d0f7e87e89e885ab1b5c96c408d811a0b541ef45858a4a458a2b7c63506ea0df448d455581e61c922a3c3710f59150649e83751261) (ReplayFast.packedGroup 6 0x1c9c2a785510bf2143c1a087570386100c2d291350dea41b2043c11900ae170c1a785d50ab2044c2d282d901262cc419f8757010e1cd42ee83bf0e161a8c5c8912f1795024e08c80570ab20d3c049824307c61524091c6ef0f2d044e2ac834f0126090c12281190baa01dc0898b310a9a0cfc28681250045044e08c834f08163d32049c5d50475015e08c8113048a015c04981c70ab2175402d84f107ca11e42a684e90b7213640c287248127046408980570baa15640e4848b07ca11e423b85a5166215342748fe101260b642e1812306ca4bdc22c895881274d2404941c98baa046416f81130486015c27881bb038215640e485a5050e0b642e1805710ca048a143c559032e03e439292250045072608c82df00ae13a408984f10376071426e85d50ab2072428592010a9a0dec207840b15860afa0e4c11900ae1234089824509e207040dd8243263225642d18ab5105a0662089c0570856071c2ac8119145e13c2049c50d090e1c9203bc48b0926029a02bc5c30126177438586a300ae01dc1b785590b4a0b641ca893c80af0b3c03b832d0486091408c82df0baa156402b850b08ee15343b2854b206a1abc1d44057812601dc16782450232015c051865b08960e3202bc09302320b7c16780770642090c12285d500ae3b2451184b881270464167807704860914246848b09260de45138c1280af024c02b407780ee13e425382cf0486170c0898ac71b3a0b64091c5dd0e161a8c49e912f1261044e4ac8077023217542ac8e9f02260f94365411385be01dc0918e9f059e04642538243048a17543b285590b4a45dc089412382460f9a089c55903321c94089854c80ef13e416f84a7059e090c12285d50ab201dc23b882124020a1c2d282a70dea1d240ca896880ef25a460984f9059e36bc25381190baa156403b83e50b4a3f841588c990dc101de60982cf02320b7c2538243048a1d9403b80a702460724419824500ee029c0b985d50e5901de03b84590766113a08ac3e50cb604542a648338ab2044c598472d87521b862ac86cb8e4a153227cc2cf0486175417e84f914b2156428592010a9a152c268836689f3129c167824309f1015e02b813a8cb70f9423e40578eca029c37a805689f325a460984f90bea1db227cc44b269204ea253c11905be123424582cf048a124c0538123182625641f3c17726990ea61f184a70a950b3e2ea8559075210ac25c85a50ab20b3c1f344b986de30c4247442b8ab217e416f85d5068a04842ac87250a9d0f9e393854f0b7228e2162c2c50c6d0ea62ac8551023212342ac85d50e4e3fd42a785b91cad0b7e08c85d50ab20b7c24583e5145e153426183e685bf0b7c08c85d50ab2130c21585bb09e202541d48dfb07c613321d4c559075110ae261842b05be046425c855907ce36ec2ea8ad4897310ac12282df023217542498dbb014e07145bd42bf879e152c24b82be88570b7c6dd84f1038a30ca16fc1190baa156426182df09160f9451783e70a990b7e261834f05be15647e28fcb0b4a3d3437b84f71d790f9e2a4842b20d616921d5d053192223021bcc38306f10b7e08c85d50ab20b7c28583a9880615321bdc2fd03060c9e1c2836685bf130c1a78fcb0232124c24683f30baa0c9c16f837b1b5e3d8c2ac8fcf0a9a3fd47df857d07510dee2ea85590a9d0b7e29485bb0a1a400c7df846705be36bc2a48f631f6e3f3c161857d0e5a1ee216fc5d50a520cf41a08f3b0eae070c7439135246e3f3c0d68f8305be3d8a193c5d5064e09140438379870a029a193c2fd067a0d041c191de857f0afc19385690d962f7a193c6cb13c90afe36582bf0ad205c45d342bf82e2274a116c9e50ad22f7a0f2c50f06f5046608c83df0ab207942de82fd0bf22cc4196831d20ae48040a8822d08f60a7e27484f103821362116d23107563ebc6598375171215b44ed41e582320f7c2ea8559045a137452f8243053e131c0f2847508f611e42d2854d1fc21434274848f02e20dbc3bd83c92692196a0f2c5590baa297c12181e50a9a143429b85b909e207140e087fa853f156414f83e708f60dec2a6429f8ab20d3c370829f1066153214fc5b9075e12c2116c11907be17542ac822d064e0de44598243057e11dc14f854d0a1a0f2424485a508fa088c7f084070d390a7e91c86ff0d8a170c1e790570a9648c424b83ab097205c414f42bf8ab20f7c19383791166090c12292390e161a8c11681190baa07942a685b90a16143429b8a3f09f21c9415f8ec9067e056c49683ab02e224cc0b9819d00ee029a496c3df0ab248c474f86cd0b4a0b64897865b8cb624b251fc44924620eac0b88b90916748e438586a30baa3db41b78a7686f30c9c08c85d506f2090c1bd84ef8dde16fa1f3c55906f646c42a6437b8b72143457943798ab215442a78af509dd0c9e08c834f098e2b7c37083ab1d3e127438a422d823217542ac8aed15e211dc2258633075608b4247836f1eda0c9c24485a508b24bdc51f4327823215642ea8aed08ee18cc1d5822d091e0dbc5788f6d04861564459854d0a1a0f22116c5590baa2bb423b844b02322bc41ef8af5048608b424488b308f908b612185590baa11dc31983ab0896028c2e19239091e3f2c80286ff06de0dec1bc83270d8a0d9c735822d0a9a16e4915879d031108b60988099079e46cc2a583e72016)))) (q (q (ReplayFast.packedGroup 6 0x8b602b8a470ab62002114c1bf021204ec02b803b065a12341f3838909e5081e190811f8ab615a44f5409392b2042424683c1023d00ee0df813b021200ec1e18093040e09fc2e485dd0e021a4c37f87ad06aa309c135859a840f09fc1ef8b9322be15a44d1409380760efc084403b807640ec10181090782015c5a08f8115c900ee0df813b0212015c1c483e70076123402b8227069248e42478fad0dfe36ac21280930d1208a45728d79040d00ee0df813b07ce156491c870b0d4600ec112822c89e7015c1a48fab09e6123a2a9c5511fea154a2cdcd2b07bd160e2d2908f0aa1154e26985b5141d047e2ac893d0852047a286c95f0ad2237a273c377044910a6813870b0d463f4c37443e780ae27242b48a4687bf263c2b48a5c84ff015c4b38b46837f042421481bf11a615a447f41bf837e15a413f90270e021a04630891284ff015c49141bf8aa6239c8af88d4823f015c9928b5080eb05e43b6819b06d6065c079807526161c32084c109023e06fc084859a837f042408f810907cd047e00d81c88213042427381bf04fe14342c183df2426047a2c1c5590dae0ef4016450d8212015c11c41bf8212139c0df84b9878a252a0dfc109037d109e61e8c3484ff0424273827f078a0ffe00d894a84ff042402b8239027606fe4a8856911b9047e02b8b3b0ad212e2084c1bf0ada139c02b85590a1a006c81d86d7077a0d24084827f07fe015c01186ef0a6e047c2ac83a7084e0a943af85a523761542213c6e7055e0bac1c74109837e14342b6810887ff236c26381db1d79042602b84e70036156436b83bd06920f1481d842707120e9c157811d0aa2476c23d8109098e3d32084c5590a6e04221d3c2ab07fd0426157811d2096476c1bd815f0212238c46c83a711ad1436294850c8a9333f468083f91f6914362b38548837f06fc273903b04060f1400d850d037e006c2b6855380ae235a08fc17f023d14367c0890c840f26dc12f89b8837f06fc10344ed965a223c2768b1a837f04ec2b3856d037e1432103c0570ace248c29489130ace15b47c085c90bba1c2c35186ff0d1240b410341bfa04e42040df454b8b86178a273c4e72076080c02b8553247215b438086810a95154e4d58f81137d152e59a8e1115b5139e02b851909ce152c59d8bbf0bba1bfc81687b68a97139c29485498a1a15b42a444e78ad2159c4f941bf9332289402281be840f0bcc4ba88ff0eaa250c10386351da233d4374907508de02e4273931e8a930f7c91c86ff205a33d431a846f06ee1c2c35186890e021a044d787791c223d546bc8ed1072a068c90c450d80ae270c2b68b3a89f31a0463044b980ae26ec2b389c2881f148c20744a78eca067223bc5030a9d0d061de8340889f09ac52092ed0b0510b617e8f14885732c420ac4dd08590d06281812281db4aec2c640578682015c1e180ed00ae0d041e081a5982e158c5004125890e304a076c4150ab2015c1a085d52076069428183c303f60d3c93b899b0986090c038864f25d603b4274839b024910561a080570ab2140c12285d5207606941d8841508561d9423b82d5089d11de07c8d7c848b1754122854e889f015c281903b0ab21a6c10f41a5881206942a9442b80ae0d04214c3c30782256220ac34100ae0f0c28185d5078215640fd84050aa6090c3278c12881f12a42df43418682015c00d83e70b35102e951844a87ff10a42d243fd9a0637fc09c8ebc87cf15b42b088e8875705942e781628753124424480a68683015c2ac85d50a060ea402b83410ab20f1c1d0877c87530ef42a7824302450d0602b903b0a06175400d8559078a0eec25f854f099a090c0d2864f09d249dc715834103b60eac76b88db0ada0ff21a0c5d500ae0f1425f903b0ab2140c1dd854f034a090c01192eb003635f41a0837b8132028c0ee434180ae0eec2ac814b0ef90a5e91c870b0d461c04349837517060a5c897433f8e9e4df2199c64700f90b7e1da874284c3155426d405784c2015c16f83330ac60cfc629822506de4df462d433f80ae0b7c199856313010cce02b82df1272072216fc0570476015c2ad856903920efc50842cf857e0b7c167856307fd0b3e4eb84ed13d109862ac82610b4a0b6402b82cf0b860cfc2b18bed06662eca19fc5c313ae27a4199ce03225d0b3e2ad856913b2097c4f5426180ae07242468261050e0afe2ad856913b221ac27689ea84c3015c0e4848d04c20cb41c382cf184507960f284df057d079626f81e4865b08ec60a432197da158c4f4422180420882130c0570392123413042df90d2158c46742cf8ab615a450f42bf942e158c62942879856158c502426192be08ee2ad8569140d07962ad8a18839310543688415105e27e20a6c14d0b1d06fe53889cc8233057c0b184bd00b9045626f8a1682273e544d64093810e177c68482611e11021e67d82611df9016624e85be80af046402b8059097a17542ac81e50d3615341f1812280b30164043836f09ba123a043c34f00b217542ac80931662153419f85b90eae071442184e880b304641a780570baa156402c80a50146122c1f284770cb62cc4225838d067e1d5c39a83bf022901662e18559010e0dbc02c85a505b2177438586a3091e137c1ca822c80b3021c08c8057069e044c199824500ee06e40df84170e6a016402a812591823f2a089c5d50ab2) (ReplayFast.packedGroup 6 0xf9637a899f014d0f8e2fd801a858f4bcc8fa82b2835703fc0d5853684ff40b42f44087a426021c49e82c7078a24ea0d5c30304f20dac61e81aa810f09fc00d8086852b470c313427f810e0f0413f4087810e001414a8bd684ff2f1c043c3df010d083e24e8df30e69021e002801501fe021c14a892b148e04ec92b8be4810f021c5e64015802a083c4938015041e034c5a983df002a083c4e3894516d1083e1078015000a17242ec87010d02034c70888eb042225bc4c183c512c5083e1f1827f000a17242ec870b0d461bfc34487010d261a0400a80d307ca0476708800507fa083c630811c87fb267409e89da87cb04ec1f1c01501a609fc00a80050b92176438086810e161a8c3ed86ff0d1228241bb820e84ff005413f8bef07be2f6213fc01513da00142e485d90e021a04069825584223842084c9b9155609fc596401587c6005412a8005069a076c0848ebd07ca3b021f1c01504aa00141cfc905124609fc46b425584aa00541ef831985ce2d0212ac005002a0c641cf8255000a021c5594255928a13b47ab8b5f06de09545a3439f8bb61c0436a92e313850c6600a800506322cb41ef8b26863326e4555827f89fe08446e4420f8b9238442fe82511af100561f1827f000a0ff400a40dfa0aa112a00ac1db069a0054101820f1f1e037a107c015040617242ec87010d0238444844015a076076c1a684090826005406fcdb1103100560ed834d103217242ec87010d023844102820f05e61bfc34487070dbe1dd42318501045e114c29e831901be0e7c25987370029118e17987752242378a209c1db069a236c40c4409869a131c49f822d10a10ff613f80050aee0d347e683e78786130a1f2c577098d0f8e13f800507be0d3400d8577006d0f7e1e1801a876313247e6432d8e924d22168c5e915f509fe909827f058f250c0028086858b26445e0820d146509fe00285c90bb21bfc344834d058a27a44558ad105e62f7c2e4811106320494117827f17d90b1600282958b9247c213fc111151a4cec72a42558e821c4a120c005124623c441189048477386c69381391db108b61168751151908b6546812d215a06dc1fe41098212246a0e4c1c90cb908a62e28656843302ac14a41f9816608620f2c3bb0e41078e287869a83a7033c25d41bf803e121a0d2c0650ca905ce06f85a682af00cc858410f8ad2043a097c2bd05a1049685687c4823b0dc45304109839e2132043c5db0e0201ce36a92e280770ddc7d8403789863f32014c2ab24d100160028109077e001408483c3034a00a40028125007601cc02b834902120f0c0b983e7071200da014c057007615640398109000a04940b9838906920f0c1f38efd1f5614a47d980870aa23ccc12a931321a2180c204802919f5021e02b803b0ab201cc0848005024a05cc1c4834907860f9c7d58fb308c6169417682eb0a520a443af8247023a0ac47b0801d0042078c28781570cda028c1f2857d025e15347d485b5089a4a8c51884d5219e497404387f882e715642d282eb012605cc51785510dea0f8c116417383f21d7c123838f234900de7d5855907e616942c18fb305d60bb489382a5211e0f9423180a71b423d84799819f00c602c416180370c350496002810907860efc28640938b7a16dc98085f880e7042401d800500ae15641e185a307be104c3af8241156900160028109012600ec24683b307824d2403d8057024a015c1c483e705220fcc1a48fab1b4202c403986190d86121422f8fa7080a06fa092c73308960fc41144005812600ec148810907e6015c2ac8125069209fc16285fb0dae007c1258005014a028c22d838f0eda05cc0f2912704763eac6d080b103a612120f2c057014a028c1c7851504760fcc7d68fab1e663bf420f804b19f505ce2ac81250b49001602b803b0126049413f82c5021217ec163801f090e11342ac86d7049603541a483891b3a0bac37a819f02e607941969127033206ec11d8fab1f523ebc74180051b410cb601d855900ae09fc1c48109058a1b5c1258349083e1014636859a858f007c0bc83050e4615644068b630b4a06e43d28198858b0cb413fc0570076156409283490126042429482c70bf60ec436b903b003e11246ce82eb05da1bd4891912704fe067c0ca8389219e130c6818fbf1e763f147d680b7058907e63af824703f230f2209c75f048e07bc15642c78076015c2ac81250692024c08485a505d60b1c1f28a2f0b06323412342c78ab200ec2d285290212015c37a819f02ae17e42a883e31fea08b41f38389037e3eac7d48f331f66104c1638cfb016e18da116cc3d02ea0a9c11686f70331055e2ac85a500761bd417585290522015c3af824703f200840f18c3d08920f9c1c48fab1f523ecc7b0846302ad049601d84f30212024c2fd801f024909fe182827e8b37281c11d881c89e70cb42d1803b09e6088c01083cc89e7015c2ac82ad0ebe0f7e3dd8550864344647088b1a859f001c7d642c183060982143c183050e135c2de82ba850f060c26c427f8dea0a9461e423b80ae20042b189c8845b156411685f906cd08b63af882b224508a615d880c83cb0e2479d8fad1f9e14b440041bf80ae0f9c16041a584760a1a01dc109037e0f0c0f2803b034907960df83c1021106fe0df813b045200ec167805702760e241168109097a0e1c27481e51fc9)) (q (ReplayFast.packedGroup 6 0x243a0f4c43d03d2145a009c43d00261ad42dc86bc884f143c10184271f022472213caad15920ddc213450f85a6143c4af45f792ea08dc49a452b844a2d62287c90d128a237a279c3751ead121e911909d07a5120e2858796884f089457342018a1e080220cc51109e505ce1dc87fa806b00d40b9400b876a002a206c2f305ea26da1a1c2bb09e10b8e82b82e28677293447b8a5c866330544a28ae4860f110c22542d7893a1e5a169d03b002906d63a48330802b0b4c1e182d3002a06bc0da88050b7616cc60981bf0cb50b4e00d8014847f0dbc16c823081f70bf44fb836681870d3c7e640158d8600544ac83c30b86176438386df1296258c4b0853912b500564ac83c3191600541a7823e802b03ec06186c312b200541de84cd01f62a7c2e185d90e021a4c486826904f61bbc0118537231e05ac910892e81f71b0c07d8f9f04d224ec4978e4f121903ee00a895901f600542828959077a0d3c16b895c81f70f0c64580fb047f131c02f81db0e0903ee1de84cd0a0a0c1c11f801d094203ec09080ed01e60cec9368f9e847f133401182d3050a08fc2134307904a008c1428f9e85af133424e8059060e09cc19490f505060b5a183c4cd093a20943eb82d300450bfe1a18344851b0294347428b8c2e1954667425184f2048a100c2ff040107f62ea863d05160a3405285f6825713a47e58fb71f8a340c1fb840c8233071439a4085850a1dea03acb25155a393c589404b8e661d0c3778023095e01d200ac04b010a0052060c2850059021628281af0097021c645808500960d241e28505244e0e242b780c08097021c0428a9f0712322c02583490a56030637b8fac809707f4043808500962a7c6458505077a12741a4903b090e175c02c80c1095e186409580eb01de1cd4264864703760462095c645004503061c48fad1f6e04ac06083d9100107f64ac8087077a0214645859f24860acc223809900fd012e1488c8b0a2a0fcc20e841908420d242418f031e763f140258d02810b40ec0438505010a494c0438c8b010a120c1a488e503fa3c0c79d825304a247d47c141fd99160f142bb84be810b256404383bd0dd612746458483069215dc36585b70e660e2437984af0b3e3e7c3e981fd012e1f9c042805d01d6057c3ef88470ade0c1a382cebd04a6236a375c087077a141436585bd0b6e1ccc2c58447014a1f4c2c646cb810e141437586cb0dde4292375c0870692141437586f28def107425f46f3871215bc7d646eb89524292370c6f50b491b4642d8366835f06bc00d46cb89060b4a1a1d2bb20dd094e6818f0304a6097479d83431f051b0e2ac8c8b00091a6e636906b0fdd197641092010ebe411c2a841298252440c02a465b8ee6193a32bd2510b1d195630b8cdb04a233c2321c50b0dd518de14e932d1c6d18be2e482f92585189e1178bac8c373b2492d81988c333a4c40145e38b1a163c28884468b9f3b646938e6d1b8204dc382405b9d92016c26a422b8046111411541e989f6162a0b7c5470b9e4082007c269001d036e0d080db02de190c0f445cf84d205ac00745a789ba19d22cdc365187a0e3a295c52b178d121e928858a890b121c2428c948b07060426a45498a920df41bb8b6e8a932c4c1ba8b2486670eb419944a382fa128c22284d8824f144409384f2825704ac1be8b1716e514f65cf83fb26b63452299cd0f1fc60fdc7ec40c381860ab2297c4df18ad14ae1bb8b4087d70fac92880a5029902163a480848a1b137c62c44f388761642276c4790b1d132642184d4864340041908d2e859b0b3498044bb9daa0fdc7674487890e14ca189cd0f1952325463f8cc706264812243c139026e3732242c81f19510c569008315104101267f380490de50c4e654831319c9120e3af8f9e882b105466b441389d2104a231c4630a5a14bc7de44639e6a14ac7a044539f6e4e6c68144159e6a0fdc79c4413881a3f2a204c6a90b190ff67d78e5306263cf21cfc2a521e50dce013802500010c861fb9014863315246838fc707ee3eea14ac0a5220109567de8f410a5e3f52120c49d041e0e8c26c418785fa061c266421399621054700410982f6008a043c0870212249c00ac087021200540028b5b0b8e176438086d516a603fc5a583c516d2147c10182650c5e293a084c08704aa04241e28319123d04260848087002a00142ed8701048204ec09883fd0d261a040398ab3149a2c6c7a78a41042609ac06c91c101ee0dcc14a410984aa021c00a8005073e102408485db0e161a8c380868101fe170c3e691f104062acc5af9257064110262ed87010daa4b8c5a843fd8daa4b8c5964255810e09545a0891d168a0ef4107816b02fa2c9455684831625095604380051686171c8f88b46823b14642ec408787fa021c12a80d30b9200142ec87010d021c2c35186ff0d121a4c08e8a7318c227b21fec08704aa0ff409d841312c50ff6043825507fa034c204813b1306001441189008813172400285d90e021a0434986ff0d121c2c351811c87fb021c5f7808704aa29cc002882301a5095604383fd08120954209c3c512dd095604383fd01a600142e485d90e021a044c1825511d510261fe808712c50ff604385c9000a0ff42ec87010e161a0435184090fb6034a204c08707fa172400285d90dfe40b42f48c1e87fb021c00a8bd117b203fc132869101a5) (q (ReplayFast.packedGroup 6 0xed47e082230096044a038c5bd093a128425482e3011a3f3412180710fc215d4163812883af04840eb81e783ce252451b41e7904625144ca41d780ea054627e87c6801703fc07e8075010e14542568207069e108c1118749022612b403a808701fe1454090834f0846002c25780f50aea16741e483a108a62b644a286db13f9044e04385291e0e075c0a8811283af3f547e184691ece23bc0f380d3104619b2005c0ff0016017a090c07503ae127404381fd03ae01d4043833d0b761c941d7812113c2131a0ebc1d709f633520ebc1d707721e5c03041fd87721e5a0ebc0750a2a075c03086ef048646141df86ef269204ec0fe82270401075e2de848d14561bbc7c9806080eb20840eb82850a1601d42ea82fd09dd0c5657489451405075e03a9201074604642ea850b03ae133402c865483af175418a81d682334804410843b02320c5466e84830aea190a18ac50b0c8a048a08cd2010876142c0f1812280eb19c44108269062a1d7c03087270bf219742da8387002e04641a68389136601d2338c5750a2a01843a992008c8716d432146558aea02f42ea865c8ca7006c11346518ae60c52235c21505ea1b8a1edc6310d4e12d423583db190118de16e86368c9319c41b3463f812e475a095c0ab26a6194a094c4e91f9604ac4609077025100561e280148983291443a42e38b6a0b8a1cdce511a060c441cd8dff0982035c95c463b80ae0e2a31cd237226a0aba316c2790401186695d8f6906c917d63288e688a73137c29c45d18baa15cc81d873908ed14e62e685388a7b0ea422c45399c021c6c29c45218a7a39ca261c3c505a512461dd84cc885315e402e8c6c876317544108cdd0e4d0cf624e84230589097612e885f042221ba198cdf508990b8e2dc85bd133504663ab8119057d0b2e24e8052858b0ee43a142bf893a1322090c1210c71097610a92e4829b10dc0a642358dbe04ea103c2fd0e29075e1719200833b14541624195840603d4132413d9462049e2dc863f0ddd04761988a0082273e8c6d7833c80c3021c03e806100f6044c31d82eb0cca1862089c07d00c2145408985a30109044e03e808700c21454042859f05da4d2421d84370692044c11c805d02960c62089c34900c201f40438515010a19149a484370dea0bac1c4807b077e0cb40ca85210df6130c7a6408580f608d433d4061810e1454042848d00c2156418a81c880c301f40438085091a124409e86df024e168c08e834d00c2341c7c3834d0a2a089c783825d0225047636f8489207e047209ec085091a08e42b38127071214541a482271f623c1c398820d1391049e042848d0a2a021c2bc850b2402494c81f411d8b16163c38487650d6a1aa2042c087023a156403e8127027a208438485f50b4a3fbc1c78084827b15a42ad85590a2a04f2093c0870ab215a42ad807d0a2a049c15f850b104216949298fef0596192483f862d0331049e0438559024e04f610384291389049e28588212402169492984371fde1bf4863801d03ad047608e807d010e14541a4813d024e06742bc85f510420a1436f876d24022d8c03085d0833b049c09e834900fa021c08e819d0762094e1dc8084827b145403e8087023a04f40938579033a17d4042419d96c647dc2d24127824e047209ec50b104248043658709086e1d92093c3bf00fa021c36f86bc823b04f41a68087023a14540ce8239024e094c900805f0ba3131c82b812a84a714542bc86f2833b04f41a68087023a1c0436a8253077e1bda09ec5150ba208e40438349027a049e093843d08b2480497985790ca904f603e80870a2a089c1a485d10712047409e882124020c543af86430b6a1c1407f922b08aa167c0ce927b0fbe27247bd868e8e0b13a41c491548ba30efc2e886f7810e142c92986bc8ba30d24043811d0e021b54129c38904a63ec4796880084a714541138389083a10847d68253139104f61c484e90ba204f47d746f3871204f47d845d1a4c2208c54b413d8e621744411813c823f1a04349811e8a4301ec29092628dd709dc96d45d18ba213f458146dfa49616e4929413d8e161a8c380869315622af409e8ace8d971ad421346bd951e208c57746af9d3e1aba347c98d131e0df434789968d6b05e407c81968cab0fac18c44278bea1634142802283d30084111411fa23e0db450540858caa1db203ec6b503d21564043842700fa142c3509253010a12342d282d9023e248435e91f3042a23f235ed2612681047e043807d084e142c9298940810b021c213850b24a607a42b3894e80fb1ad40f4855b010e109c08f897b091a10f400983b300fa025c5b18733010a166a08fc1e9023e156c2b3921316791ad60f486b50ace08e404384270ab6156424686bd12f620842d2826905b225043f989328d7b156c21e9201077e25b235ac4270ab6021c492850b24a624822b7c3b9093a00420f4c1e9010e109c35a89110ade170c35e836f0d9617f416c83d304063e3c49046cb83d21ad4213856f010e1af41b78bdd270d1af613e84190e66488a2b7c6b50ade08944b944878e66121a35ac087084e07a4009856f0d1f494c9c385b91521169e2d38cf48c3309f42cd41e9884e18642e185d90e02021c28a81e911fa021c24e83bf2482494c26e8511270e004439841e98daa208c0f489108cab0a143734619927a484c48f46179046) (ReplayFast.packedGroup 6 0x1a0434f839707320dbc16c8713029e19ec2de85b7060a10e43da428984de2d5411c8c1917b62e8c57b827186e2075a137c23900ae00141378bd5178e0b9c03d843d0dbe2f5c22c8567091a1002137c00500ae09bc5a08271182a0b4c7198ae504062e347088e9714020dc433f82590ba509c61378569140109be02b823905ce0184413416f952a08e45478a81046a295c534837502de13741378a4900ae09c2137c3110cea021a0b7ca950b8608e45478a81046a295c53483750bca1c5c3498263149205bc043426380ae4e1a08fc7170396047a121c17b094a49220eac21d0cb5040e11c807b02ee24540cd912b03aa3a7c08142398472090c4b5807d12e1096e10186c2848708e44ac896912e24954043423992e2015c2ed85c30dfe40b412184dd0bca15044b88057047223ec12d861712d5096e12182fd12d225644b885c300ae176c37f902d09ba17941b7836719be1b0493b896f1c0225b2121c971047223ec121896f04b616544b6890f022617444b5425b848625bc4b4897100ae176c38086e50d2608e447d825b1262113c487425b92e218ec1b7896f00ae176c37f902d0e021b9411c82fd06ca3c54134863d12da4c0c2ea896b0ae611da121c9690cea2562120c42b0bc108e6120896b12e208e4487424192d2256492a896f048225b42b9850307761b5c2aa8796848325c402b85db0e021b9428085950c7616041b78e5f0a8108e64a288e084573b2c18782f705ba1a8c330913118fa099a0fec98903fa07bc5dc8c2d0dbe318a10dc27d04030ac464c86ec83fb30b40f78bb90276311c63181f782fa1d041dc836b04f200b20f9c2030d461f3a0f7cb0d03e6446434381ee83e72fd41ba81f323821a5c0f741f3840607cc16c826905260ab455341f397ea0dd41ca8b1f0d3e1a4c8e082690406262461682b11672319c1e28c4683df2fd438e823718ad079e1ba81d780f6075c34f86810d26447c7328a0a83af3d1489781cb05b2245433d816b051106be6898cb8833b09d41574181830a08aa0a8d143035d04a61f384c682431b3c11b4117822e2b72056c2dd0159045e08b8c0300362532087c375021e156c2e58e4f10460e2c9c385fd0172069c16182b6822f30144a289f48227015c41140ef8baa0d0417e91e8815b082c2bf91a11cdd01466378d8d07ee3642024c0290aee0ffa01fccff089500a601f83a3005211342238c8b014a02647cf93350b4900a601f85a50746012467f84d1015a00a42818797211e154c8768821187640340284029815a012467f83a300523a7c0be929701ce3f8432540e7843a008a014c959015a01242688cff05b20e8c01f80290e6640343d0877300460f0c2df844b03e2412c32b90f520fe48fc4a585210b820c641a484f501ce1f5402b84bb198d039e7508964805302b494b83a31f3e1124014821d1fc100a61d180ad252e01247cf844908b6028c04c8ff5256e00a42688cff02d600fc0118d9703ba035407380e90786412c0778005010e12141888fe105220c4c2fa859906e602dc3118113009e180c318811709ee38c2089c0b7064214cc1fb82c90c121e1c73140efa0964adc10182d91fc20a4408980ef06920c4409085210a5e159413784f70be904866028bc51716041e26f837e81df0c644ab40ad8a4e0e8c64584490a1201242688cff191602646cb877b00fe1a747f04049815a012429340ad8a0a1cba03bccfb1e66096c7d8404987461c8c94b80491f3e029404c84790482135440984a505aa0bba024c4490a0a16343919296807f1b342389305009202b401f80ef020e1d242da84d50a0a322c0c080770b1a4b7c8a14107820e1b32077cc8b0a0a07ec077864e817b07cc174403f8d9a00fc645804908e24c1428281070aaa02f426a4107991603be0f88f9e807f02b424986cd191611c498280490b6a00fc20180ee807f07bc1c887491042160c01f40ad8d9a322c238930500921414409863f2296125424e8735019602f405681ef0e921c4407180e919460ca467440ad8d9a3e7c08386cd0a0a322c2389305102612740248735017a0e8c2e0816b092a034406580c5229618fc10182691c921d24388877b01aa038c263929502620a440908c3716f21f8c01591c90159048608980570bb61c0434989cf021a0d641ba89a4822726d44f78dd313b9041e36683a308e214146459305102612740248735017a052c077c5510bad02f62df905901de1d22024c3ad08e24c1426784cb012a06ec0e2833920ee106c20b83c30b46067c0508c8b074614142c68e490e461d2494a82a9033202f41a4877d04920c440248d0b00ae381a05ec167020e00dc7c1928b1a06086c131839b2601023601c806908ca1aaa03ac19d17822b441058a6e80a714540058559000a015c2b3850b1042014c393854d03ee01d403080bc80eb016403a840106ba1aca03ac40505bd014e00580570ad216d42db85c100a603d40308075002e26a420692ce80eb002c002855900ae018432e4053801600142ac8057240220842b383a300a6030411c83bf0cb9014e2da84b1240220842218e5b0ebe1542005c075010e175403a80870a2a0484005808d022612740298803037e127421181b50e2a1c946578b310aae167c6d78ab48227048418a408d83ce0542038c1d7069e1454005812100ea021c3ad8071084612c4263857513c2))))) (q (q (q (ReplayFast.packedGroup 6 0x2b466b8025015600cc031806f1e72010c7518131016216847a08f25057a0334036860f2206074c0cf8c851e79033614882990ca63b82058c06f1e7202b466b8f3f0162032e1fc80c98f763cd2058c0a900863a8c0378f39013602c41f4841081633d0479f80ad00de3ce40218ea30262154423189fb1112356c79985df03a63cf2054c06f082e3ce204dc0431d4602a40c98de10162335c09a8e391e7601bc04d8f38816301bc79c8131261e109479d40a980863a8c098801903b2437466b80431d4604c40db8e39026a47bc6f0406f80863a8c09881db00de010c75181310032064c6f080a919ae04d43b58e3881534374037c0431d4601bc0dd8f3d03723ccc2ef8f4080df01bc02184b71d4501be79d80190262433c66b847f00863a8c0658e39036e01bc1f983fb082a3cfc1d0804d07da04b4171905c80df360c00c8131219e335c0128f2500de3b843ef8659227234a2037c0c91b06006409890cf19ae009479280b100de3cdc1d180cf0152181487b8219019a01b2067c41d0a4a089c1e48da325b501be6c180190262433c66b802508ba01ba065c0c91b06006409890cf19ae009479280b100863a8c09a8de1031a39e40d480cb1e7e22241fd8d290c0a43dc32c821900da3b84066cf230522450a065c4af1b06335c012847f01963cd420a845f00dd032e66b80331e4a018c2c28f411dc21f7c3cc40c98262010c0ed8ea280df02c463b806e810b021471c40bf836638e2021c04319ae02b60988019219d010e02181cb1e7604e46f082b901c204c433c409789ee3ce2026c0eb036500663238f3d012a025c04c80191e7213dc75186f11b06018c0638cd700660334792804d1e82138c09740a984ae07fa042c7571cf1013679d804d0132396a026c0191e7202a420a8f35019202fc063803908be0fd47928d831d463cfc031804d21ee3d0415e861d0342068c73c8cf71c7101363bb8de102a641a200ccf411e761eec79a846d01a23c9415e80cb19ae00cc0628d83004a018c0678ea30152025420b80851ace187430390f7015a00640ab804d02620ae489d8de08033009412b852500320884148806c815b018c66b80330c3a43dc79286591dc102160678ea3034e191c79e401996221ddc6f0400f801e04740568085025609ac3f982dd003102b60568aca8033003c1888019010e2852095c0ad0032034a056c11d001e0c4400c8087010a02b45ed411d8472021414880190276003c1888087174500660a7800f062202141488239003208d408e8c3900c230fa08ec23905ce053a00cc14f001e006408e800f010a2f545cd8c39141a0b740a087f2823b003c042811d17aa2e6c1b882f915de085434184f5210d0476007814f0033006421e837d0cea163c26e8269212644b41aa4019801e053c0428b7113a2006499f85a6801f003c11c814f010a0a445a78235162a04741ba89bf027e2aba08ecb27001f04ac11c814f010a0a4411a800f00ae381c5d1811d05ce2854622820d0abe09ac0f783b11891003e0a7823905ce08e40a78085052208d40d78239029e0214148823504ce2e8c5ed8e0715ee0bd410a9107259639740b5800f1891099e11c814f010a0a4411a85db10461bfc55d8acb205a172c27a8cec835f2f5c5ce84f31889047611c822b0ab2053c0428291046a06bc1518267010a047462485db0e160a745ec42a38472053c121c2430d52494a133c08504ce381c2e185db0bce1c2c5eb8b9d053b1a8c18d4267810a099c5d1826b0419099e04285c30bb6179c38583d717ad08360428bdb188a083431b422b8aee006a0d7c239029e02141488235142a27444f183750b9613d4131412b941a06bc61f8bd5010a04ac57741af80ae30fa056cc49015a2852095c20b05ba05bc2ec91370b523b2c342865f0ce63a54133829d054631ac012812a82df0b7410587010e1619bc340822b0545053e0428a0118322b94105816f1682015c0a7416f810a2f1c50082dd182608e46308e971e521a145c6836f0ce605f498a8368829f2f1c60980850472208c1638c150e021c2c16986810d46080c187911901ea0cfc5c6411d84720214148813b1741036e12192530c8a16ec2d987a6810b08e40b7814f010a306460980db023a4df41b7938709ba48fc0d78cbe823b02145c6816f029e0214163811d0e010b1e2ed8c188513066c1348eba823b1a0460c8ae52232080c169811c81b702146098bc7183205bc0a78239010e2d042bd85c90bb21c0437f86930d12040c5c683710c5e40842a387fd01b610fa081c17d0ccd02160b7814f047202140818c3f17b60a245aa8af704e22e8c36f817d24ae0b246244289820605bc5ed8085051208e2081c16f010a08e403d814f05aa080c33d8103058d0b562ed90370a3d0b2648a80f52592072c96382030d0219ec34f8ea4858f2bbc4a28a0c84df176c2e583750e021c2c0e586930d4624541ca82d902d617ac96d41f385ea176c9688e3f03e61c2a042c23905ce30e403d80850207167c76385a3086a040c370414f847209bc60c82e7188a09bc5ed814f04723064144caf70512079c5d142b7a23e19fc88282f5056219ec13482d906b619ac0b581cb12290a2660c8c3f047205f492b937d122a03d41b781cb072e1a7c340830f042228520a7c26f187e30645ed823916aa0a240be9257122a03d40e58af7258e) (ReplayFast.packedGroup 6 0x14c425408181a613fc442808710f2426438086ff0dca40b42ca808080db027c2ac855b00da220a04fc8850bb61c2c35186ff205a21e404f887719da13d47a2409f90f6009c43f409d893a493204dc379010d025e17e86d0809f013c08b404d91da0134145409380a6143a046ca6306ea29d2013c00f0772009c24e83c5077e004439982350c66023415d83328123118c30a408d889610f421a843907e201e66dd872280831f944d0898d042a270a013c027011a0244020807b0126337c14f4041804e023404d82ab012606142cf81e5012211ec24480a5012e01ec66f828700f2004c0208187040e0d9404f809d0152412a04ec4dd013a02a61df800e813f0cd42b8409d83920d941b7809f013a0c849c381fd0b2a28b204fc36506de04049c381fd0b2a262a04ed38713fd01060c281e503ba0e3c937859b06921e842db8b3107660ee408282cd209612fc0e484290476010204dc0270912029404b82870b4a0ab4292809b071e07a43d0409b804e0234049807b0122337c04b80a50912169415680792092061414381dd030e081c1b292b10622149411181e90af241640fa8273083a0cdc1af4097804e0234049818500f6024466f828700f20774009827904ea011c1b182a700460ea41dd83b30772454c25f85a5012e49bc2eb86210a8a344204bc5a524f215e2049c4d90b7a251c2aa4027886a0244267843d012e0bac37a859f038e0aec98b836901260d243af80870e8e006401381fc812f025c21c8091099e026c838874881370ab413c8022812f024421c8435003a36ec3bd40918026112c918800e811b0a1c22c8ec7033a0ea2042c22f003102062a580330b020dbc72f887680db4804410806d03e202043a4821f0d424b7c15285a508a240fc041c029094a016a040c82100da45141a7886110f2220411385690d4209dc43b83750b9636c430d8fb080db0d3c43085c3104209a443c872b207622042b485d91faa3c1c38086ff0e160974349902d0d461a8413b887706ea4964676912f1e8a4cc417d90211f62068423782e1057a0e343c381c31ca9013e5e2837f171501364bb83d912ad010e03d82890561010604e816510c500ce1ba863a8057021c1a4802583fa2ccc01240278e3e0952012c81d1f61006679d8019080a00aa00ccf3b00560e840a5847b0f763ce4854804119ae00647518081004a0244013804d02861d5c8cf82e320ba136c79f83fb1161009e015847b1e7a010466b87bb1e7202dc7a0845b0a52010c6f0802701023cdc03480251c7206c402780331e4a0af42ef81570f0e3ccc44487df06220a5488b852523c9013e0208cd7016e3d040408f3700d23c8c96a82c3068e4bfa019cf41005611ec79e80191d4600cc2ef8f328067028c8f382a70c724654787402b80323a8c06680191d4600cc79d8159234e00647518d83010a00aa023c3611f4500ce71c8f3501023cdc0218de1004a335c0138047009e00cc0f0404f99ae3cd40368414808f335c71c8f3500323a8c25a8f3d0376011c1d68414808f010c6f0802701023cdc79a8465004a011c79c80b71c75011e00c81d11d4500ce35686b120be18340418cc28033026c04b809b0f763cd426f8019208a335c0658f3f008e020479b839d208a335c05980330136119c0d38069011a187487d86b707c210c42ca8f40808f3d0415e80a880333cec0558e79013e06f400c8d1b19ad00660408f370136119c0218de1004a006401980270166013c30186a70d4a011c15a80a708e63d0479a839d0f72165c218409f8136010c6f080251c72027c66b80270166013c30183db0191027e79d8417039602c46c18457013e045a055cf3b0136010c6f0802501b2062c0aa8cd70c82410487581471c723204064409b9e763cf4657809b015602b4015841525e6360a056cf3d08ea026c00c8495015632bc79a84571b0602b48df8147016102b666b806d87f201b2055cf3d0136010c6f08025003202ec66b80270166013c30290f7015a11d424a8457015502b60568f3c8177026c00c805c815b020479b8caf1e6a11941ce80ad0d7e3ce405d873a815b1adc040842f1e6d026e1f980811e6e32bc79a839d08ca010c6f08025082e107c20e8f3919ae3cfc05d8027009e180c353846307b902460218de101aa035c05f408582b21e3a040c0811b0600ac0568f3a81030e8c79d80431bc2009422a804119ae009c04d83f3082e3ce405b804f0c0a18a404083cd097a03dc06b80d90109020679d809b083a006422a80810dae1d240488f3b013610740678f3f0032115403f84791e7a3a7c2318551011d024679d809b083a006422a80810dae1d2403f83a3260e112474f817b0121026e00c845500fe0e8c1e383df080d010600c80411e7502462658479008600640cb8091037609dc26485e280573cec01580190083107c02e402b80863784015802519ae010404d40cf880a415a020cf3919ae0fcc20a83fb1e7e42a42a1853f074212fc26384a9008216fa056c4510159033606681431e7503360db801903bd02c60218de10056009471c80d71a3a02c204fce39008641043dd81631e6a027c42040b1808637843098776815b11c400c80dc81571ddc6c140a98b423c9204dc48101564772021c043001d01be45d88bf0ab622f2036c59d1e7d010e2578f3a804b3cec0218ea30262076c054809b1b06)) (q (ReplayFast.packedGroup 6 0x6320b8c111010e062c3ac817103261c04065419382a60194033869324b206363e88027105105c608880870baa140c81d8573048a153c0f1877d09221eec3278171073e16920c5c06900ce161a0b8c111000a01a403390670fc23dca0b2c1110b92171c3de4163996a1e8a0acc7ab196a1f420abc7c9078a1f2a0a9c15702b21fac0a9879e82b3080c3a5811105ce0b4a0abc11102b21fc4002816302ae1faa0b1d083107248720acc74b0222019403381570fd602cc3c1879f1c2e1f0c08187e882af04b43a5415384221da20a7c601225d04463b0883502a61e5408887dd020621140a7869f0dca487400783df1079053e0a787c102221f749be836f0fea0cfc848873d01fe003a088c7f50f5e054c3ca806500ce32d40888e170d2603d4101869f0f9a205a0a9c83500ca019c3d781530fba385c105877e82a70a4411a8816829f1ebc0a7879502a61f74007881703ee20d20aac1bf07c5054e3fa8271102d053e3fa814f0fba0dc409f877e829f0a4409d88170dbe20d20a6cfa91d720e4c7bf414783321cd40dd82be824b356429a87471abd04469238cb481bf01bc0308515010e02b68d6879d0e921aa42c5406f801e01bc8e386ff205a02b403080b314ce2c9406f835316dd037e03e808702721bfc037813d165622a403e808702721a24056806f02222b3c06f836f0f6102b60378061179101be030808700fa003c0378139168a01f4043800f00c202cc2738a83027a292c45b406f80fa003c0308087016601bc2ad8147015a2c4c52a813d069a049444b8a8d0222107472a40ada1321bfc816823680df003c030808700fa02cc03780ad028f2d0c5418b8f027a0dc497888b6815b01bc2e385d90dfe40b40078061010e01f4059805315122e545a4813d070202b2037c00f00c2021c03e80b30a2a1cfc09e814700a62e545a4838100dd051e0298c1c8287191435741418a2a089a059c00f0282050c059811301961c0437f86e5205a051c5678243093a034c120805315a5051e059811302862b22059c143016601845b7814300c22b2410a8b82828702cc0a1805700c248e412f86ff171e40b42a4911a8287170c2ec86ff205a1c043728823028202cc007805304be2ae455e8ac10486127410980d2828302cc03e81131212097c48340b3828201f408980b28283003c148813b0272050402b855b001e014c0308c2482830a440078823027604e4930938706de094c5744139893a128c3998016825f02940a641198c8a088a049d147056502061dd81e8808b05e42044007914a001c02288a3113a495444b4007913e229402288a3109e001c44e80db112d001e0038081114a0114451812f0e021b544388093001e228408c88968127327c049412f800e020437f902d1136221c2f48894800f226c4528057000e089206ad243071200a2040c5db114901e62e4907b0e06384412d85d880e301e4263404580e21b542bd800525c601c4022808110e60354096c3df001d035603880451092020604080d510aa15ec00d88b9037e17ea06ac8bb010315ec0028081001e0f1442c826f1155020604082e7025e213a040c89f004e2322038c5c30af600146db4045801e15ec002804510aa0f140408858808b15ec038800f06a21b943498045025a0f7c06a88aa825b15ec002808080e31b942bd8005025a032c37f902d0272213c0228899093a084c1ef88a1113e17540384139852215ec09d8855025f009c42b412d8af6021a022c005118222743498045001e1b4c446859511960f7c2ea8071119104ae0368853003622d405f89450125047621e829f2481024e436811d10d2024c6b8886a812721b408e886910ce024c02b805300f9024e433886d00da047443484fd0406024c08e886910da219c03085d500e2211a08ec86707be211a08bc49d258a48fc0be811707464a8c333928c822f495c11a4101839e048206fc5c9062d02ae055840a81bb0c0436e40d788f20c1a06ac17106ea09ac30884dd217e05ac11e84d681a3049472540cf819e27c2066c5c923e60ddc10180cc819f269c4ff89f3078a033c46e89df017e208c4c985c303e6273410d91f113f9033e02b89bb00c202fc34886c2819b1b0c2fe40cb80ae176a064cc99031102fe05f8b8517f2009c60340bf95c20d445df8375181e10042e180571c9a393c2fe820304d20b6414982ad14f502ee3498592816f0de43fb4083904209dc32292010d4215cc409870f01061952059c90d004e2442058c2eb0339027e5d488a502222c8203cc09f097a217425e809f00da01e405888a5115e0dd40eb88be816312f404f83c311a201b445780b1042221b2058c8c709be421c44982cb119901e625e809f119a12f404f83c311a222bc03684c109561c644638237114a329c962817d027611e42228078813f027c1e18057097a02c428c85dd0dfe40b4059855b00a6231444885e9115902ce461888f0bd222aa058c09f0786015c25e807d10b1027e1e184bd013e230c05885db0dfe40b44558859044a08dc1b7889f26fa2322058c09f097a176c1e186ff1186223c13f88aa813f12f404f80610bb61bfc81680ad916e229c2f4888a8157009c06f409f877e176c37f902d097a215404f84bd116e08941b7937d1171027e45b88a7046e225a040c26d00db003c43d888500da0f14440406d80da2214040888310fa) (q (ReplayFast.packedGroup 6 0xf4023836b02f203c407480e304e6026c02e8069006200140af81291f99026e17683a7055d011e026852701ce0e0c1c282fd0dae0aa4023801b0a7a41cc377832f04e603cc0d584af00bf017c0ed806481030bf402680670012149c22586d7262e0d9400d8275054a0aa403f808101ce05fc29e807f12b9020600f80810322062204bc04d0dae025c12582fd0c31025e02686d7012e4a143af83650dce0e845984097809a1b5c070834101de0b9c4b8407fa01a06d2028c2c10e66026a01ec18504c100262d98507001201fc28185b90b760d9413a803d0ae201441b385fb030a025c074938b06920ff4494403d80fe16ec004836504ea140c28385b30b7215c401e8051810e1e8404b403d809a1b5c0fe83ed007a1e841a2938b069201447c8895680ff16ec00480fd06cd002622580090a0601fc03390a880ff026423e85a30916122400d852300fe0aca004c5bb0a0616cc2dc844b009a1b5c95584d301361bd42d2800906f2031429182b28013021c004409b812a0e1404d8009849e0022091c68102462432092c4bf02c1048e88c892e809b1494026406980ba07740344111804e02ac2258433057613aa018c7e706f600c40ee83270c9101360c985770ae6167c156801b05664aec97982d3215201340fe410f85ce0552045ce9d19ea11bc1bb82f30d461a1c2ff8395072e384483a80b9034e022a07ec17907c501461a4805081c3032428185d505fa16fc00785d10dde087431640c9825a33142e8903b043a140c06480cb0e021a0488c85d506160bc432789328193140c00784c30baa015c2b983bd08ee0b5c93084e9202e3f4418e840e818f0bf43d080210c9d02d65298b8b017e044c55b40018002043a053c001243100d60008034811700040454089800217b2042c0010c4901b600086aa80d314ec0af800680cf0f0c007406580aa001c02b8fcc80a301440fe4063808618043e6405196ba021450d404584fa06049224007915e001c466401d85ce0802009c0f50085001e0098007004e22fa009c86d00da0dd417a8ca110ea22fc0eb885c80232e2c18d8bc480134e2c80e81fc80030444000870101960444000870100110006000811101960004088800982ca1772000c0090002058c3c0811101661d141ef87aa8013002400081710e8a040c3d4400983160006008800102c61a4c00483c502b1002600080130d2632d400440138d2632d40888681061638442d685a90f66055c02b903902b100460008693196a1f22004c2110ecd0006337806300ce004c000800904060a843c440098002004c088866f00c6019c169881119561e22000c01302c600041e282268003058c1dc868102c6044406480130daa05c403180450b5a0bcc00e82850dde00241e280a7077e015c008805100020c2428d882880a305c400e8285078a1bbc0328069018e11546e783091ced00260b8801d050a008c17980090112019403480f501fa038c070830f00a2437c888883f08aa39d433e8cad1d0204dc05a405182e20a1401180e30a6e019403181a51aba16241a68d6302464bac3ac832902490076028812b08aa1184071801d004504ae0b8806500d2019c73d859101c61aa2053c12b022101460288455014d04ae03087be814f01a40338eed061237aa028c06300ce35d41848000803b05c400e8513084d01160b18171008a16e42508426808b058c340830d01ea0f14064801302e212c402282850046014422a80a7018e05cc0a4834e818f05c4142802308aa029c1b0817901d2031c241812b0b660bfa095c58b02e1029e0a9806500d23a1497e836102f205b40a6405182e20a14011828300ca01a403180511b4a357421b836102fe36b40538da10c8e177c6d4405182e20a140118681061a03d425880c900a205cc0d281490b1205741a6405182e20a14011817900a2031e08880610ea90146088868106161a4c02b818d10461d8a022c163077e004c37f8171032e1184022817100c601a40338d8f086e1a0418680f50962396c1e283bf002240fc204806700c611847238d510c1236446c58681061a05fc0ce8d6903ba031c0ad805118de04d4095419d80ce018c6c5819d096a13ac6ca419d80c6019c0fc8c8918dd065e0b8811100ca01a4033845522b239ec2c88f7125fa13ec28586a91d5a1d6432b817901d217147b791111c8a16c467584b303f103261dc87328027054c38586a30d0205c413e81970832121c0b8801302a638cc13e8203061e0c2c07a82f1248a488c61e836f072e072c93180c8832f05c43408111101e040c287820306160bc492281850dd9058e3498171032e20240b187cb0026206a0c5c69302a60194033818a832f1e2c337815300c6019c3d1829b0ee1062e92c879a82e3065c40a8171022200140c5419782e2044400281970317361c90e4171831605c40cbc06500ce054c088808701961c0434992590fb2009c418418b8222054c043817100ca019c06587010d2649643ec82fd1076001416988310eba08ac0be937d037e04ec745832503a905c608880051b0e062c3ac81711022044404385d5000a01a403180670a0640ec2b98245033a0bf40cb83311ee636e4154921e833b0444002806900ce43347b9880b1d9200a20cbc5030ae640ec08880870baa0014034806705fa454c327840b03e23dca0c9c3c5001d06360a980672662) (ReplayFast.packedGroup 6 0x8404a801d00872eac1738b90803b0254033801d000215ec00f80cb0e021a0404b9119223e080c07a826505a6010a04bc09500ce2c041738ae8812b000400f80918b86015c8f84021803a00042bd800900410206088807b01620bf4763853d25b6024c0ba83851785008617e801f01961bfc81687010dca000478a80570b8600848f88c5a8043019c17e80010af6007c0108c4b09d208941b78365262e09d40ba8c2300f6112c29e4021803e019c029800e803b00042bd8067003a04ec52d401d94da007c06586ff205a2a5c6764001801e007401080010102007c03380b314da015c5428f5706de094a040c13b00cd0006010801d003e00045368113159d000600f80670042014c00e85c301021e3452d8a9d000228ea040c01f01660086048801d003e032c010808081230f7c03340818e021a0454d8be517562c04737911905ea01da010c06707be317403383df003e312c112836f04a6308a00ec067001e0204048801d00d200845f4406980f60efc03889cb00d2131c32282c48043019c5d781e701a500761df801d07720082048c081179602540488c26812b2f2c00f80cb0dfe40b45c8823718350246322801f00ae09f43fb823f1569020609680668067176c38586a30dfe40b438086930502393c2e58ced225e00cc0d682c3017211bc1724043803e019c00285db25a2393438080f504061a4c0218c22806f141401b401f9852007c5d88beb06ea019c0408aa103ae2c1a040cb07003e2ec45f58375027e288200fcc3f00ce007c1dc802d0182144c2c6401f80ce020409d82e7003e008603d8733012204447638092803f04ec03d80b10042007c1968489075205d448a819b0eca0ee4759409180960f2a040c13b091a4d241d980aa80ab015415b40778e161a8c38086931e8a44bc647933080e7254c3fb406792fe019c00783c512b9019e4888979128a2392031c31100fa018c4a140658f5a2dda031c31106ee01f448c405f86ee35e42ff895480bb35e405d868a802f127400b405581ea018a028c2fd248a489c0bc86a88023004402880be8023004402a808701961c04002807300ba034a02ac051017e004406f805100aa004405f890b00bb251406740558022014402a805d00be003a00ec27d0039017e00880bf00ca015c005806700f6272c038806900bd01c617586ea80bf01ec263805f058a168c049405f898e4d2421e805e80d303fc2534067817e00443c28a3514fa02d453285c30001019636f83b90182007453c405f869e104a02ec0510159015605980be80a3006c25c800e809f38cc012401198162b8c008802717f500460278a7f00a202fc10a8b8b22321a0434f8011019d014600d8956809f2fec5e280271716255c0f38ae2808f0c0c334403d898a030a01bc1511f3d00c6004808701960b4c3808203024500ae3409119121900960128009009a1b5c0438349005636bc89192850b4a2ccc3668faf1ec23ecc7d4857d0a1900ae0048349010e009402686d707122ccc7d7938b021e1554015805f00620fcc1e0804909a500c602683490062017403b88ec806302648ed402b803207f41c48b331f6214b47d9402589d2002402686d70056028414781c7038a07040dd80a3012a00c4148810f004a001404380c904920d1463985b30a4e460c1d382af0b4613643268f7d00ba12fc0f685ce804b13a40158009009a1b5c05081c7038a028c0188037007a09240128c730d9a0a7a012c5d706924aac012403d809a1b5c281864f0f761754057403789d200ac0878009009a1b5c05081c7012a00c401b85030c9e17545998349048e23b403b805d083e3eb201bc02b014600dc1f791cf003e17ea01bc04d0056169416c80a303fa1b5c00480a1051e092427481c7038a070404a84dd01220d2463984d90c9a3df402e8d99009d00ae0188009009a1b5c84b84e909e20eb4052847b1992043c12480370b7216cc26491fd068a00aa01bc04d075a13c42d286d700120294274810f08f200c4293864f224e170422c820312ca0014486810d125d00c600490970c8e011c01890cf006e0d3c004804d0252019402a82ce806f16ec2db86988063011c2748647009a16ec2938009006200dc02e803d017a13341de800e807b059c8dc815e806f17ec07280eb1b6500c601881fb069100c602e810f06920c7c26683bd0249002601e804d001213a4023805100621544087834f012207f40028ec1006e3f343b7807080bf0ef44b8405180a2002201ec009008e00f2028c051060a17ec04b4051809a1b5c15d8343075a11ec6648618808f06ec32384e9021e077201ec00909d200f42fd8305094a061415d84c8807b002427480270c8e321c026809d007a035c6e185a509b2412c0c28773030a013429380e7077a041409284bf02d249bc1958323018d00f6274809d19a20a7a018c04d08f60d0c2db83050bf611dc8544009809a00242938067012e00c423b85b70baa15441d0814b237602942d282a50b3500c60048067012e01348548031010e00f402383bd069212fc1a581fc808f013429387230e66039c07890a4807b00c4043804d00ce42a422586d71e1e2d8c01e8047071e1d34058914d0b49011e7878050807b0ef400d89708063019c026800908960bf40408031077a0e948a9832f064a006c25f81050756017a018c38505fa013429386d701ce)))) (q (q (ReplayFast.packedGroup 6 0x2c0028009002a097c56880751c9900560058a5d002a2afa01ac00b1726097c5e640158e021a04005816f1cde2dda004c035002a00fc7198008807f00540368035002a00fc46f40358016239c005811513d2000491c86ff205a0054005848f19ea0dbc9be89c2802b002c00a89d7006a1bfc8168a17046e27a201ac00b019640ac01a801e802b014c096805d00c2005406587010d02236488c82030985018609688e080bb014c09688d900ba2e1c361405d8bb61c04340911904060f0416940539356014c1ef88d480a7002c4d7403f806e04ea012c037010d002e012805d001600fc029807d0a1e015c06582030e021b548418bc900e62f42029c00f007e037c022c2fd002e000201fc00b001e009401f805300d6042c5e7403f80fa0094005850f0406015c5b78e4d1591002e03580250bb61bfc81680450af6002c03085db09c20bd403b8e4c801700fc0358025001e24bc0058d711729011601f806b0bb61bfc81687010daa009400780452106080c287800b04be2e3c8ba8902808b307c11b8b96807f011403580870bb61bfc81687010dca0094007803f0116098c04184dd085a48c44ae800b011d022e012800f010e00fc2ed87010daa0dbc98b808b2106080c287809182fa0002045c001258a258a01fc08b06de00fc98b408b84c613742254083844a307a022c05d01be191400082fd008901ae02b80de80c308dc573402580c201ac02e80250106015c27e82030116024433d802712f90246007808b0106018402b84fd0406251402e806b004a032c38586a30e021b5416c80910772145c79684fb012a0944514409585fa0dac1b28c3d06de198c1ca879717e50246158827900970ee4025408b81220182035c06101961c0436a805725c6020c4a280251426018406587010d02020c02e80570daa1a4c01284fd011600046b8806b0baa261a045c013012900960308083004a032c380805704062a1a012c05d001e0094156805d00c2003c045802507a609ec04b92010136000204bc45505650096045805d00c202a417680970d4209f405b80250cae10dc244847c81470ac413285a304f603e41964097800210f404b409da402026621e8000812b08444ed4083812a020c030805d013210f40138097812e480404dc1870aaa49249209253023a47f484b85b3014a15c41a24099812a244204bc27b02350256041800f011701a402e408380c2032c38086d501a6015c971407989a60002037c735000101ae1dc84cd00d6145a02ec05d00de02cc12f88f480df0174059806f11e5017600780b300a601e406f805700ba1b549718aa480f3020c059806f14aa020c12f80788107090c00040798166299a037c515016601bc0078001027201e447c406f827601ba03cc3bf0add01be0a0850f004e02cc47e40638002261462a8bf1161601e4037911b09be2dac38b82f30fda1a0434981cb258e03d499e8bb700c60d5a03fc2ad04ee0f92037c07918aa446c38e86a30e2e1a4c5858397039601bc5db8063050101be000806f070a05f415f8c4480f30dbc58e837716d601be9be800080db009c000406b89f60162032c14f0501018e5db868106da447a02fc0cb0029017638080cb01bd004e88c911f0406004a027c05d009e2f7a02ec00f07be24fa027cacd17c624fc05980df14d6032c380868100ba2f84027911900a22dca02ecbe301be032c38086d500ae420c566804f8422279201aca1b00de285a012c27d09da02da00ac00f004200543288086802b008401280151fd2021a012c021004a013402783c501a9008606f801f803e2f7c00f8b2d0b92177437f8063001e008445580ff0002045c032402182620d34263822c803f00841bb803505e648e4768883725821bfc3858133205a1a2400f40218042003c526805d16b240ac37f902d010e446c1b7892304a62d1a02ecab3052e2c6a010c02100c62d6481586ff205a0172010d2390dfe40b40108b5900bb021c88d836f0f62291a010c08700ba040c010405d802201742b0856d247201ac37f870b157e40b4045405d8a32021c2ec86ff205a0ddc84984dd0286000202dc1030001010e0318922806b409c37f902d05a1007e41b8f81005e0bcc2e485f10d463b4431a8377091e4b0404586e920ea11bc15e81a70a6208cc05c806d006a1be200ec55500b601fc3998342803306640c782ae80030074033801f0002021c00c8291006e2a4a00cc01d003e000400c8a9280430ddc03c40198042010c00f8001010e019c17383df1c6614141a480831632275407686270031008600f8043003a01741ba802100be01e61128c4a80bf017400f8001010e019c17383df135a020c55882291605017600e801f0002021c0338be516560b9c1ef89e7010623dc5f34043803a007c000808700ce00dc54d402186ea007c2e180211c9a393c2fe803b840626c2010c00106a20e24010803b003e158c4e0800106a20e24010803b003e158c00e8087143a0bd47cf807904d21a54998403b803a007c0008a9d18b62d8402680cd0692287c02f8259007500861ba82f5003a007c00080870a52208413493311c9e397434b869304061c7434f86c319da152c8978f4516be11bc0d380a700b9007600f80df0003007c00e80b300ce04b400e8001004209ac00f805717ca393c580402180020074148857b00ce04ec021401d80ce) (ReplayFast.packedGroup 6 0xd2022c0090f2d00d60048099053e026400480788057137c00f40158ffe002a000c079000200ac02280148033006400b4031809a00c4185402d803204ec00780910012012c02380350059006602d801880230f44008406187aa004202ac56b0021014e1ec801080031354000404b89b20002022c177000100d62228000804f0004013800b009a036c00b40278af60a4400b800f0026006a00bc0170326018200bc06100ce009c0028061001e01d403b8017077e00442b5821103d500c6026821500a100ae22180008033003c009c03100f6004c01384e908963b1c049804a802700c403d802b00160014009803f003200d2021c17b000100d6039805d006a00da01fc07b0016006402e80430e2e13940388001093a00fa021c3bf002201ec36a8001093a0ee40a384cd02f61c54971855d00fd00d688d87190e3a1a8c1ca8de50955006603d803500b20dd40838121046e0b640e587170d26006201ac2f500aa080c371401389fe00f402b804f0b9a137c01a807300261c5c700807f008644640ca911e808701ec33f8807092e000401fc3b9028e108c08440138d021a4c0094035a236382438c82690bde26f2018c031006a00ee039804d008200a4024805309be421c083803b1c1100d60188041009a012402984df06ee0bcc3f6868d00d6072c003817d211100c60268049008a01040148375046e047c090402b878a0f7c030400b808601b401f803500560dd4031803f006200d409d802b06ea00d4069813f0015018e0eb80d2800b0014031408b800a187a043c0051b69001e00280068107001404f4081800a023203fc00503f901f60028e0a80ef00144764075800a24da039c005166501c60028f2a80d700146144061800a259202fc0050f2501760028ba880b3001457f4057800a2df2029c005169901460028a8a809b00145754049800a3082021c005185d01060028bd2807f00144c5403d800a2b5a01bc005158900d60028bf68067001453a4031800a2aa2015c005177500a60028b98804b00145314021800a2c8200fc005153100760028a1a803700145214017800a245a006c00513dd002e0028a2c801312740004005801200a400582e705a60874002800d00360fcc1db801d24850026014800b000a007c004802100e219141248645044619ec051859f069e1a6a00ac6f500fd002e0128017001a007c004800b002a00ac5d98b0905ea0df46508bec805700540128017001a0024005913711ee1c0427c8abe802b005c00a800d003e00240058ab3163601045b385631c99009600b8015001a007c004800b06762a8a00bc015004a00a200ac029000a00dc06587010d02002400a802b002d00560658057001a0054004402b81961c2c35187010d02015c002857b0012002c18d8a3d0f2200ca010c035001b001400680291c6600da006c02b0042003400f8009007a089c1a48031257600fa018c00d005600f401080050692089c00f800900620d94126803f8fbe10843f7403d800a00840158fef007a0a0c7f08d9b2286310400483490b3e31b201ec02100563fbc3a6800506ca00c62dd858c80570084002827d00560bac332859a805704641e9402180520bf40028021050a0004389836f04c61374357402185fa00fc014400d80520014015802100a200ac01082fd000a007c2bc8009002215b411380310b66144c30c803d001a0d1407d8f6d028a1ae201ec02b0042007c01480050062144c28885b90af20024008856d008649b4354802d01ba00f2021c0290056008417e803f81220daa018c029000a00ac01082fd0b161634018803f0182003a01fc02b00420bf400f8579001200442b68029000a002c25184411bea31d478083251fa100c638980008057006c014c005006200a4015800b007e250c02180ca80674464102803280871bfc816800b0bed00ae0058042805338cc0028031009a322c36b92df24863e7c1d182a50b4a114481e8a2700510076024828d0056007498240318062014c005891280a7003c018800b11fe00c4113850f077e017c3808681003e15e40e4800b000a00241058e6f00a6009c78084e91e39014e1dc83bf00220fac5d98f1107b22e9a018c1930a1e3fa4002402b814248dc7cf401f806200ac0058053003e0014004800f00b2143c1a488210caa15d43af83870d35016602c802b044d016600286a10056002c0298a47000a142c2c6826900b248e43808693044a013c8108ba680b3002c29540538062014c17e802b0069014e002800f0a16175402c800080630274002402b800a40ec41091430ae648041d1903b104207c413b82a50b4a11c4228903f003a00a2002c005025a021c0658701000a00c402e82d3040640cc007802b125e014c4ae405d80ba003a018c193006101761e2800480a714941078183093a102c319829f075a127a002c00b000a00fc49a800b04be250a01fc00b12be009c4bc4017801629bc7378ad0800b021c01f800500a6002c17e801680a7021c17e8080802f003c00b8c22800b014c0108011007e002c0028061006a003c000805d174e12745da85390446108c5d94061806a014c01080cb0e161a8c01f800b000a19ec13282d900ba2ddc1189293113e03fc528405d8042032c37f902d0e021a4c340800b00262b4411b8afa80a700fc0058005006a0efc5eb826f173900fe043813b0196)) (q (ReplayFast.packedGroup 4 0x1b142d5851c800f003c03480128007005c008800d002a001c0f3800f077e013c029807f0006004a003c00d002e00b401d8017001a003c1e78013024e001c2ea92010a16108c2a682230aea167c20382b2800f003c00b800d0026012400e813d000e01040808014803b01fc0298048802b005c0168021002a003c02e807f003a014a010c017005a015c007800d002201cc1c48021004603fc0439087040609940144023869a020c0684015802e00b402b800d001e0014014803f002e00b40078003005100360028017005a004400a8215001a015c01c800f00ba014c03f8087210e0084014800908460ee402282c500460ebc26380430be500e6007801d877e00a2006c011000a005410a91190cfe40b417a800f003a005401c8011000a08540f58055001900e60088005042a003c1df80410063003c88c867f205a0bd400ec3751ba632840b5801d005f17342f284dd00dd005600b802d002200140408033004a005400f401b86fe019426e816b00dd005617a8039001e048408382371c1204040e680b90e2e1a043499119223e282c018802f01b20efc07b80610c56182a008c011004e006a008c017005a00dc01e8375001e01640028039009a0484083911b077e02e40e682db0e2e014c0308011010a1b9403f86bb000610bc00a40038006) (q (ReplayFast.packedGroup 3 0x1241ba80090b9a006c00582d904060ab4000826909ba3ac2006c00300a2005c00680030099003601680070006001410a80310051002e88384ab02d61c6401740078082000e00b802d000e009c0058003007a016401b807d046e137c38b87190d261b242d793308017001c013800c800f002c003800d805a003c09780348017001c034800e800f001c007800b0026001427f802d0006003402e80250116021c371851d0d8e16ba006c37505ea13fc007846b00be007c01586e30b9a006c0908e090e52084410482170172126c24c80890cee3812003c02d00ae0bd40278003000a137c0038033042a0c2c342867f0db2) (ReplayFast.packedGroup 0 0x2e003c1ef8017001e003400980270032001c00180050052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34716 : (runProg 6 (evenMask 217) (s34716,get4 s34716 0) p34716).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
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
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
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
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h48 h63 h64 h66 h69 h84 h90 h98 h107 h119 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u34 := (R u98 Z1712 98)
  have u110 := (R u46 Z2348 46)
  have u112 := (R u48 Z2454 48)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have u45 := (R u62 (R u48 (R u46 Z2351 46) 48) 62)
  have u42 := (R u62 (R u48 (R u46 Z2360 46) 48) 62)
  have u38 := (R u62 (R u48 (R u46 Z2362 46) 48) 62)
  have u14 := (R u62 (R u48 (R u46 Z2364 46) 48) 62)
  have good : Claims4 f s34716 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4494,(R Z7832 u119 119),(R u1 Z4 1)⟩,⟨Z859,(R (R (R Z5138 u38 38) u42 42) u84 84),Z859,Z859⟩,⟨(R (R Z1844 u34 34) u44 44),(R (R Z5672 u45 45) u107 107),(R (R Z1844 u34 34) u44 44),(R (R Z1844 u34 34) u44 44)⟩,⟨Z3341,(R Z7134 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R Z4793 u90 90),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1062,(R (R Z5258 u38 38) u42 42),Z1062,Z1062⟩,⟨(R u48 Z2035 48),Z6731,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3564,Z7347,Z3564,Z3564⟩⟩,⟨⟨(R (R Z487 u66 66) u90 90),(R Z4933 u14 14),(R (R Z487 u66 66) u90 90),(R (R Z487 u66 66) u90 90)⟩,⟨(R u121 Z1277 121),(R (R Z5391 u45 45) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2518 57),(R Z6843 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3859,(R Z7526 u28 28),Z3859,Z3859⟩⟩,⟨⟨Z638,(R Z5042 u14 14),Z638,Z638⟩,⟨Z1574,(R Z5523 u107 107),Z1574,Z1574⟩,⟨(R (R Z2741 u54 54) u61 61),Z6960,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R Z4191 u90 90),(R Z7692 u28 28),(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4582 u42 42) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z913 u66 66) u84 84),(R (R (R Z5170 u45 45) u84 84) u124 124),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨(R u98 Z1860 98),(R (R (R Z5723 u38 38) u107 107) u124 124),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z3386,Z7179,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z330 71),Z4821,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5290 u45 45) u124 124),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2119 121),Z6757,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3616,Z7412,Z3616,Z3616⟩⟩,⟨⟨Z522,(R (R Z4958 u14 14) u45 45),Z522,Z522⟩,⟨Z1372,(R Z5429 u124 124),Z1372,Z1372⟩,⟨(R u98 Z2589 98),Z6875,(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3915,(R Z7566 u119 119),Z3915,Z3915⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5073 u84 84) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5547 u42 42),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R u120 Z2923 120),(R Z6992 u28 28),(R u120 Z2923 120),(R u120 Z2923 120)⟩,⟨(R Z4266 u90 90),Z7730,(R Z4266 u90 90),(R Z4266 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4702 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z956,(R Z5204 u90 90),Z956,Z956⟩,⟨Z1909,(R Z5774 u42 42),Z1909,Z1909⟩,⟨Z3445,Z7224,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4868 u45 45) u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1143 7),(R Z5335 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2290 u107 107) u112 112),Z6788,(R (R Z2290 u107 107) u112 112),(R (R Z2290 u107 107) u112 112)⟩,⟨Z3691,(R Z7451 u28 28),Z3691,Z3691⟩⟩,⟨⟨Z578,(R (R (R Z4983 u14 14) u45 45) u96 96),Z578,Z578⟩,⟨Z1391,(R (R Z5454 u38 38) u42 42),Z1391,Z1391⟩,⟨Z2643,Z6892,Z2643,Z2643⟩,⟨(R Z4054 u14 14),(R (R Z7596 u28 28) u119 119),(R Z4054 u14 14),(R Z4054 u14 14)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5094 u45 45) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u98 Z1750 98),(R Z5593 u96 96),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z3018,(R Z7032 u44 44),Z3018,Z3018⟩,⟨(R Z4363 u124 124),(R Z7756 u28 28),(R Z4363 u124 124),(R Z4363 u124 124)⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R Z4752 u84 84) u90 90),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z986,Z5231,Z986,Z986⟩,⟨(R u7 Z1986 7),(R Z5828 u45 45),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3515,Z7275,Z3515,Z3515⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4911 u14 14) u42 42) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1199,(R Z5357 u90 90),Z1199,Z1199⟩,⟨(R u48 Z2408 48),(R Z6814 u44 44),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3795,(R Z7491 u28 28),Z3795,Z3795⟩⟩,⟨⟨Z594,(R (R Z5007 u14 14) u38 38),Z594,Z594⟩,⟨Z1487,(R Z5483 u45 45),Z1487,Z1487⟩,⟨Z2674,Z6926,Z2674,Z2674⟩,⟨(R (R Z4115 u14 14) u124 124),(R Z7643 u28 28),(R (R Z4115 u14 14) u124 124),(R (R Z4115 u14 14) u124 124)⟩⟩,⟨⟨(R (R Z810 u96 96) u112 112),(R (R (R Z5116 u38 38) u84 84) u96 96),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1791,(R (R Z5621 u96 96) u107 107),Z1791,Z1791⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7097 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨(R (R Z4426 u38 38) u96 96),(R Z7787 u44 44),(R (R Z4426 u38 38) u96 96),(R (R Z4426 u38 38) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4515 u38 38) u42 42),Z7840,(R u1 Z12 1)⟩,⟨Z873,(R (R Z5144 u38 38) u84 84),Z873,Z873⟩,⟨(R u98 Z1848 98),(R Z5683 u45 45),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z3355,Z7153,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z308 7),(R Z4800 u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1072 u69 69),(R Z5263 u38 38),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u120 Z2059 120),(R Z6738 u28 28),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3572,(R Z7359 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z493,(R (R (R Z4939 u14 14) u90 90) u96 96),Z493,Z493⟩,⟨Z1296,(R Z5403 u90 90),Z1296,Z1296⟩,⟨(R u121 Z2542 121),(R (R Z6847 u28 28) u119 119),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3863,(R (R Z7530 u28 28) u119 119),Z3863,Z3863⟩⟩,⟨⟨(R Z647 u69 69),(R (R Z5049 u14 14) u124 124),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R Z1601 u96 96) u127 127),Z5528,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2764,Z6969,Z2764,Z2764⟩,⟨(R Z4211 u38 38),(R (R Z7696 u28 28) u119 119),(R Z4211 u38 38),(R Z4211 u38 38)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4627 u45 45),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z917,(R Z5183 u84 84),Z917,Z917⟩,⟨Z1864,(R (R (R Z5730 u38 38) u45 45) u124 124),Z1864,Z1864⟩,⟨Z3413,Z7195,Z3413,Z3413⟩⟩,⟨⟨Z334,(R (R Z4830 u45 45) u96 96),Z334,Z334⟩,⟨Z1108,(R Z5308 u124 124),Z1108,Z1108⟩,⟨(R u98 Z2164 98),Z6762,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3644,Z7420,Z3644,Z3644⟩⟩,⟨⟨(R Z541 u107 107),(R (R Z4964 u14 14) u124 124),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1376,(R (R Z5434 u96 96) u107 107),Z1376,Z1376⟩,⟨Z2613,(R (R Z6880 u44 44) u119 119),Z2613,Z2613⟩,⟨(R Z3986 u90 90),Z7581,(R Z3986 u90 90),(R Z3986 u90 90)⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5077 u38 38) u84 84) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1698 65),(R (R Z5557 u107 107) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2941 57),(R Z6998 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4283 u45 45) u90 90),(R Z7735 u28 28),(R (R Z4283 u45 45) u90 90),(R (R Z4283 u45 45) u90 90)⟩⟩⟩,⟨⟨⟨Z160,(R Z4734 u14 14),Z160,Z160⟩,⟨(R Z966 u84 84),(R Z5212 u42 42),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1920 u69 69),(R (R Z5784 u42 42) u124 124),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z3471,(R Z7244 u44 44),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z366 71),(R Z4877 u45 45),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5341 u38 38) u90 90) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z6792 u119 119),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3719,Z7469,Z3719,Z3719⟩⟩,⟨⟨Z582,(R (R (R Z4989 u14 14) u96 96) u124 124),Z582,Z582⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R Z5459 u38 38),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124)⟩,⟨Z2655,(R Z6897 u44 44),Z2655,Z2655⟩,⟨(R Z4066 u14 14),(R Z7614 u44 44),(R Z4066 u14 14),(R Z4066 u14 14)⟩⟩,⟨⟨Z754,(R (R Z5100 u84 84) u124 124),Z754,Z754⟩,⟨(R u98 (R Z1761 u66 66) 98),(R (R (R Z5599 u38 38) u96 96) u107 107),(R u98 (R Z1761 u66 66) 98),(R u98 (R Z1761 u66 66) 98)⟩,⟨(R u57 Z3022 57),Z7048,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4379 u38 38),(R (R Z7762 u28 28) u119 119),(R Z4379 u38 38),(R Z4379 u38 38)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4762 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,(R (R Z5237 u42 42) u96 96),Z1023,Z1023⟩,⟨(R u7 Z1993 7),Z6713,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3522,Z7285,Z3522,Z3522⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4916 u14 14) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1207 u56 56),(R (R (R Z5365 u38 38) u45 45) u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),(R Z6819 u28 28),(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,⟨Z3806,(R Z7500 u119 119),Z3806,Z3806⟩⟩,⟨⟨Z598,(R (R (R Z5013 u14 14) u42 42) u45 45),Z598,Z598⟩,⟨(R (R Z1497 u94 94) u125 125),Z5495,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2681,Z6934,Z2681,Z2681⟩,⟨(R (R Z4139 u84 84) u96 96),(R Z7656 u44 44),(R (R Z4139 u84 84) u96 96),(R (R Z4139 u84 84) u96 96)⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5121 u84 84) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1813 u107 107),(R (R Z5628 u45 45) u96 96),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z3317,Z7105,Z3317,Z3317⟩,⟨(R (R Z4439 u45 45) u96 96),(R (R Z7793 u44 44) u119 119),(R (R Z4439 u45 45) u96 96),(R (R Z4439 u45 45) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4531 u38 38),Z7846,(R u1 Z16 1)⟩,⟨Z879,(R (R Z5152 u42 42) u84 84),Z879,Z879⟩,⟨Z1852,(R Z5700 u124 124),Z1852,Z1852⟩,⟨Z3373,Z7161,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z317 7),Z4808,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1076,(R Z5271 u42 42),Z1076,Z1076⟩,⟨(R u120 Z2072 120),(R Z6744 u44 44),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3589,Z7385,Z3589,Z3589⟩⟩,⟨⟨Z503,(R (R (R Z4944 u14 14) u45 45) u90 90),Z503,Z503⟩,⟨Z1341,Z5419,Z1341,Z1341⟩,⟨(R u121 Z2550 121),Z6864,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3875,Z7550,Z3875,Z3875⟩⟩,⟨⟨Z683,(R (R Z5060 u84 84) u96 96),Z683,Z683⟩,⟨(R Z1605 u127 127),(R (R Z5534 u38 38) u45 45),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6977,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z4229,(R Z7714 u44 44),Z4229,Z4229⟩⟩⟩,⟨⟨⟨Z88,(R Z4635 u45 45),Z88,Z88⟩,⟨Z928,(R Z5194 u90 90),Z928,Z928⟩,⟨(R Z1897 u45 45),(R (R (R Z5753 u42 42) u45 45) u107 107),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z3422,Z7200,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z338 7),(R Z4841 u45 45),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5319 u45 45) u90 90),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z6775 u44 44),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3651,Z7439,Z3651,Z3651⟩⟩,⟨⟨Z546,(R (R Z4969 u14 14) u42 42),Z546,Z546⟩,⟨Z1381,(R Z5439 u96 96),Z1381,Z1381⟩,⟨Z2626,Z6884,Z2626,Z2626⟩,⟨Z4002,(R Z7587 u119 119),Z4002,Z4002⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5083 u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1704 65),(R (R Z5564 u45 45) u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7018 u44 44),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨Z4314,(R Z7739 u28 28),Z4314,Z4314⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4738 u14 14) u96 96),Z164,Z164⟩,⟨Z971,(R Z5222 u96 96),Z971,Z971⟩,⟨(R u98 Z1951 98),(R (R (R Z5794 u45 45) u107 107) u124 124),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z3498,(R (R Z7253 u28 28) u44 44),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z370 71),(R Z4892 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1167 71),(R (R Z5346 u90 90) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2339,Z6801,Z2339,Z2339⟩,⟨Z3763,Z7474,Z3763,Z3763⟩⟩,⟨⟨Z586,(R Z4996 u14 14),Z586,Z586⟩,⟨Z1447,(R Z5467 u42 42),Z1447,Z1447⟩,⟨(R Z2662 u119 119),Z6905,(R Z2662 u119 119),(R Z2662 u119 119)⟩,⟨(R (R Z4086 u14 14) u107 107),(R Z7627 u44 44),(R (R Z4086 u14 14) u107 107),(R (R Z4086 u14 14) u107 107)⟩⟩,⟨⟨(R u48 Z778 48),(R (R Z5105 u42 42) u84 84),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1767,(R (R Z5604 u38 38) u96 96),Z1767,Z1767⟩,⟨(R u57 Z3033 57),(R Z7072 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨Z4399,(R Z7766 u28 28),Z4399,Z4399⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4770,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1049,(R Z5242 u96 96),Z1049,Z1049⟩,⟨(R u71 Z2007 71),Z6720,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3530,Z7290,Z3530,Z3530⟩⟩,⟨⟨(R u65 Z431 65),(R Z4922 u14 14),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1235,(R (R Z5376 u42 42) u90 90),Z1235,Z1235⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z6832,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,⟨Z3824,(R Z7512 u28 28),Z3824,Z3824⟩⟩,⟨⟨(R Z625 u45 45),(R (R (R Z5019 u14 14) u42 42) u124 124),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1554,(R (R Z5511 u42 42) u96 96),Z1554,Z1554⟩,⟨(R Z2691 u56 56),Z6941,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨(R (R Z4151 u42 42) u84 84),Z7673,(R (R Z4151 u42 42) u84 84),(R (R Z4151 u42 42) u84 84)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5127 u38 38) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1817 u107 107),(R (R Z5641 u96 96) u124 124),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z3321,(R Z7118 u28 28),Z3321,Z3321⟩,⟨(R Z4455 u96 96),(R Z7823 u44 44),(R Z4455 u96 96),(R Z4455 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4554 u42 42) u107 107),(R (R Z7850 u44 44) u119 119),(R u65 Z26 65)⟩,⟨Z887,(R (R Z5160 u84 84) u107 107),Z887,Z887⟩,⟨(R u98 Z1856 98),(R (R (R Z5715 u38 38) u42 42) u124 124),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z3380,(R Z7167 u44 44),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z322 71),(R Z4816 u42 42),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1088,(R (R Z5283 u107 107) u124 124),Z1088,Z1088⟩,⟨(R u57 Z2097 57),Z6749,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3609,Z7400,Z3609,Z3609⟩⟩,⟨⟨Z515,(R Z4952 u14 14),Z515,Z515⟩,⟨(R Z1365 u28 28),(R Z5423 u45 45),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6869,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3883,(R Z7562 u44 44),Z3883,Z3883⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5067 u84 84),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5540 u38 38) u124 124),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u63 Z2839 63),Z6985,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨(R Z4258 u90 90),Z7725,(R Z4258 u90 90),(R Z4258 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4675,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z940,(R (R Z5198 u42 42) u90 90),Z940,Z940⟩,⟨Z1902,(R (R Z5762 u42 42) u45 45),Z1902,Z1902⟩,⟨Z3428,(R Z7217 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4851 u38 38) u45 45),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1135 7),(R (R Z5329 u38 38) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2210 u44 44),Z6782,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3668,(R Z7447 u28 28),Z3668,Z3668⟩⟩,⟨⟨Z557,(R (R Z4979 u14 14) u96 96),Z557,Z557⟩,⟨Z1387,(R Z5446 u45 45),Z1387,Z1387⟩,⟨Z2634,Z6888,Z2634,Z2634⟩,⟨(R Z4018 u45 45),(R Z7592 u28 28),(R Z4018 u45 45),(R Z4018 u45 45)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5089 u84 84) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u98 Z1743 98),(R Z5579 u124 124),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨(R u121 Z2961 121),Z7025,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4330 u42 42),(R Z7751 u28 28),(R Z4330 u42 42),(R Z4330 u42 42)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),(R Z4745 u14 14),(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨Z977,(R Z5226 u107 107),Z977,Z977⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5812 u107 107) u124 124),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z3505,(R Z7261 u44 44),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4907 u14 14) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1182,(R (R Z5352 u38 38) u90 90),Z1182,Z1182⟩,⟨(R (R Z2346 u110 110) u125 125),Z6809,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3780,(R Z7484 u44 44),Z3780,Z3780⟩⟩,⟨⟨Z590,(R (R (R Z5002 u14 14) u38 38) u42 42),Z590,Z590⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5475 u107 107),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2666,Z6919,Z2666,Z2666⟩,⟨(R Z4103 u14 14),(R Z7631 u119 119),(R Z4103 u14 14),(R Z4103 u14 14)⟩⟩,⟨⟨(R Z806 u112 112),(R Z5110 u84 84),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1773,(R (R Z5613 u42 42) u96 96),Z1773,Z1773⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7080,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨Z4407,Z7780,Z4407,Z4407⟩⟩⟩,⟨⟨⟨Z289,(R (R Z4786 u90 90) u96 96),Z289,Z289⟩,⟨Z1054,(R Z5250 u45 45),Z1054,Z1054⟩,⟨(R u71 Z2018 71),Z6726,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3547,(R Z7322 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z467,(R (R Z4926 u14 14) u38 38),Z467,Z467⟩,⟨(R u57 Z1248 57),(R (R (R Z5382 u45 45) u90 90) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u48 (R Z2479 u44 44) 48) u64 64),Z6836,(R (R u48 (R Z2479 u44 44) 48) u64 64),(R (R u48 (R Z2479 u44 44) 48) u64 64)⟩,⟨Z3835,(R Z7518 u44 44),Z3835,Z3835⟩⟩,⟨⟨Z631,(R (R Z5030 u14 14) u45 45),Z631,Z631⟩,⟨(R u63 Z1562 63),(R Z5516 u96 96),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R Z2716 u84 84) u124 124),(R Z6949 u28 28),(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩,⟨(R Z4167 u84 84),Z7685,(R Z4167 u84 84),(R Z4167 u84 84)⟩⟩,⟨⟨(R u65 Z851 65),(R Z5132 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1828,(R Z5657 u38 38),Z1828,Z1828⟩,⟨Z3326,(R Z7128 u28 28),Z3326,Z3326⟩,⟨(R Z4474 u42 42),(R Z7828 u44 44),(R Z4474 u42 42),(R Z4474 u42 42)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4495,Z7835,(R u1 Z5 1)⟩,⟨Z864,(R (R (R Z5140 u38 38) u45 45) u84 84),Z864,Z864⟩,⟨(R u98 Z1845 98),(R Z5674 u107 107),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z3351,(R Z7135 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z304 7),(R Z4794 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1064,(R (R Z5259 u38 38) u107 107),Z1064,Z1064⟩,⟨(R u48 Z2048 48),Z6733,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3566,(R Z7353 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R (R Z490 u66 66) u90 90),(R (R Z4935 u14 14) u124 124),(R (R Z490 u66 66) u90 90),(R (R Z490 u66 66) u90 90)⟩,⟨(R u121 Z1279 121),(R (R Z5392 u45 45) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2535 121),(R (R Z6844 u28 28) u44 44),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3860,(R (R Z7527 u28 28) u44 44),Z3860,Z3860⟩⟩,⟨⟨Z641,(R Z5043 u14 14),Z641,Z641⟩,⟨Z1590,(R Z5524 u45 45),Z1590,Z1590⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6961 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R Z4203 u96 96),(R (R Z7693 u28 28) u44 44),(R Z4203 u96 96),(R Z4203 u96 96)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R (R Z4590 u45 45) u107 107),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R (R (R Z914 u66 66) u84 84) u90 90),(R Z5178 u84 84),(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨Z1861,(R (R Z5726 u38 38) u45 45),Z1861,Z1861⟩,⟨Z3388,Z7182,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z331 71),Z4822,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5298,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2126 121),Z6759,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3619,(R Z7413 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z525,(R Z4960 u14 14),Z525,Z525⟩,⟨Z1373,(R Z5431 u96 96),Z1373,Z1373⟩,⟨(R u98 Z2596 98),Z6876,(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨(R Z3931 u38 38),(R Z7568 u28 28),(R Z3931 u38 38),(R Z3931 u38 38)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5074 u84 84) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z5549 u42 42) u124 124),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R u128 (R u120 Z2924 120) 128),(R Z6994 u28 28),(R u128 (R u120 Z2924 120) 128),(R u128 (R u120 Z2924 120) 128)⟩,⟨(R (R Z4275 u42 42) u90 90),(R Z7731 u119 119),(R (R Z4275 u42 42) u90 90),(R (R Z4275 u42 42) u90 90)⟩⟩⟩,⟨⟨⟨Z141,(R Z4703 u124 124),Z141,Z141⟩,⟨Z958,(R (R Z5206 u90 90) u124 124),Z958,Z958⟩,⟨Z1911,(R Z5775 u42 42),Z1911,Z1911⟩,⟨Z3446,Z7225,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z363 71),(R Z4870 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1145 7),(R Z5336 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2291 u107 107) u112 112) u124 124),(R Z6789 u44 44),(R (R (R Z2291 u107 107) u112 112) u124 124),(R (R (R Z2291 u107 107) u112 112) u124 124)⟩,⟨Z3696,(R (R Z7452 u28 28) u119 119),Z3696,Z3696⟩⟩,⟨⟨Z579,(R (R Z4985 u14 14) u96 96),Z579,Z579⟩,⟨Z1392,(R (R Z5455 u38 38) u107 107),Z1392,Z1392⟩,⟨Z2647,Z6894,Z2647,Z2647⟩,⟨(R (R Z4058 u14 14) u90 90),(R Z7601 u44 44),(R (R Z4058 u14 14) u90 90),(R (R Z4058 u14 14) u90 90)⟩⟩,⟨⟨(R u71 Z748 71),(R Z5096 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u98 Z1752 98),(R Z5594 u96 96),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7033 u44 44) u119 119),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,⟨(R Z4371 u96 96),(R Z7757 u28 28),(R Z4371 u96 96),(R Z4371 u96 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4753 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z989,(R Z5233 u124 124),Z989,Z989⟩,⟨(R u7 Z1987 7),(R (R Z5830 u45 45) u124 124),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3517,Z7276,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4912 u14 14) u84 84) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1203,(R (R Z5361 u90 90) u124 124),Z1203,Z1203⟩,⟨(R u63 (R u48 Z2411 48) 63),Z6815,(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,⟨Z3800,Z7494,Z3800,Z3800⟩⟩,⟨⟨Z595,(R (R Z5008 u14 14) u38 38),Z595,Z595⟩,⟨Z1490,(R Z5484 u45 45),Z1490,Z1490⟩,⟨Z2675,(R Z6931 u119 119),Z2675,Z2675⟩,⟨(R Z4123 u84 84),(R (R Z7648 u28 28) u44 44),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩,⟨⟨Z811,(R (R (R Z5117 u42 42) u84 84) u96 96),Z811,Z811⟩,⟨Z1794,(R (R (R Z5623 u96 96) u107 107) u124 124),Z1794,Z1794⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7100,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨(R (R Z4430 u42 42) u96 96),Z7789,(R (R Z4430 u42 42) u96 96),(R (R Z4430 u42 42) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4518 u38 38) u107 107),(R Z7843 u44 44),(R u1 Z13 1)⟩,⟨Z875,(R (R (R Z5146 u38 38) u84 84) u124 124),Z875,Z875⟩,⟨Z1849,(R (R Z5685 u45 45) u124 124),Z1849,Z1849⟩,⟨Z3357,(R Z7154 u44 44),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z314 7),(R Z4802 u38 38),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1073 u69 69),(R (R Z5266 u38 38) u124 124),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u120 Z2062 120),Z6741,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3574,(R Z7360 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z496,(R (R Z4940 u14 14) u90 90),Z496,Z496⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5406 u90 90) u124 124),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2544 121),(R Z6852 u44 44),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3864,(R Z7535 u44 44),Z3864,Z3864⟩⟩,⟨⟨(R Z651 u69 69),(R (R Z5052 u14 14) u124 124),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5530 u124 124),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R (R (R Z2766 u118 118) u119 119) u125 125),(R Z6972 u28 28),(R (R (R Z2766 u118 118) u119 119) u125 125),(R (R (R Z2766 u118 118) u119 119) u125 125)⟩,⟨(R Z4215 u42 42),(R Z7701 u44 44),(R Z4215 u42 42),(R Z4215 u42 42)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4630 u45 45),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z919,(R (R Z5185 u84 84) u124 124),Z919,Z919⟩,⟨Z1869,(R Z5738 u38 38),Z1869,Z1869⟩,⟨Z3415,Z7197,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z335 7),(R Z4832 u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1114,(R (R Z5314 u90 90) u96 96),Z1114,Z1114⟩,⟨Z2166,Z6764,Z2166,Z2166⟩,⟨Z3645,Z7421,Z3645,Z3645⟩⟩,⟨⟨(R Z543 u107 107),(R (R Z4966 u14 14) u96 96),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1377,(R (R Z5435 u45 45) u96 96),Z1377,Z1377⟩,⟨Z2619,Z6881,Z2619,Z2619⟩,⟨(R Z3987 u90 90),Z7583,(R Z3987 u90 90),(R Z3987 u90 90)⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5078 u42 42) u84 84) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1700 65),(R Z5560 u45 45),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2945 57),(R Z6999 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4291 u90 90),(R Z7736 u28 28),(R Z4291 u90 90),(R Z4291 u90 90)⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4735 u14 14) u90 90),Z161,Z161⟩,⟨(R Z967 u84 84),(R Z5214 u45 45),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1921 u69 69),(R (R Z5790 u45 45) u107 107),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z3489,(R Z7248 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z367 71),(R Z4878 u45 45),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5342 u42 42) u90 90) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2332,Z6795,Z2332,Z2332⟩,⟨Z3722,(R Z7470 u44 44),Z3722,Z3722⟩⟩,⟨⟨Z583,(R (R Z4991 u14 14) u38 38),Z583,Z583⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),(R Z5460 u38 38),(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,⟨Z2659,Z6898,Z2659,Z2659⟩,⟨(R (R Z4071 u14 14) u96 96),Z7615,(R (R Z4071 u14 14) u96 96),(R (R Z4071 u14 14) u96 96)⟩⟩,⟨⟨Z758,(R (R Z5102 u84 84) u96 96),Z758,Z758⟩,⟨(R u98 (R Z1762 u66 66) 98),(R (R (R Z5600 u38 38) u45 45) u96 96),(R u98 (R Z1762 u66 66) 98),(R u98 (R Z1762 u66 66) 98)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7049 u44 44),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,⟨(R Z4383 u42 42),(R (R Z7763 u28 28) u44 44),(R Z4383 u42 42),(R Z4383 u42 42)⟩⟩⟩,⟨⟨⟨Z247,(R Z4763 u84 84),Z247,Z247⟩,⟨Z1032,(R (R Z5238 u96 96) u107 107),Z1032,Z1032⟩,⟨(R u7 Z1995 7),Z6716,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3524,(R Z7287 u44 44),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4917 u14 14) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u120 Z1212 120),(R (R (R Z5371 u38 38) u90 90) u124 124),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2449 u107 107) u112 112),Z6823,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3818,(R Z7502 u28 28),Z3818,Z3818⟩⟩,⟨⟨Z599,(R (R Z5015 u14 14) u42 42),Z599,Z599⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5497 u124 124),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2682,Z6935,Z2682,Z2682⟩,⟨(R Z4142 u84 84),Z7657,(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5122 u84 84) u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1814,(R (R (R Z5630 u45 45) u96 96) u124 124),Z1814,Z1814⟩,⟨Z3318,Z7112,Z3318,Z3318⟩,⟨(R Z4447 u96 96),(R Z7795 u119 119),(R Z4447 u96 96),(R Z4447 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4535 u38 38),(R Z7847 u119 119),(R u1 Z17 1)⟩,⟨Z881,(R (R Z5153 u42 42) u84 84),Z881,Z881⟩,⟨Z1853,(R (R (R Z5709 u38 38) u42 42) u45 45),Z1853,Z1853⟩,⟨Z3375,(R Z7163 u44 44),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z319 71),(R Z4811 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1077,(R Z5273 u42 42),Z1077,Z1077⟩,⟨(R u120 Z2075 120),Z6745,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3591,(R Z7392 u44 44),Z3591,Z3591⟩⟩,⟨⟨Z506,(R (R Z4946 u14 14) u90 90),Z506,Z506⟩,⟨Z1358,(R Z5420 u38 38),Z1358,Z1358⟩,⟨(R u121 Z2551 121),(R Z6865 u44 44),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3880,(R Z7557 u44 44),Z3880,Z3880⟩⟩,⟨⟨Z689,(R Z5061 u84 84),Z689,Z689⟩,⟨Z1614,(R Z5536 u38 38),Z1614,Z1614⟩,⟨(R (R Z2771 u119 119) u125 125),(R Z6978 u44 44),(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩,⟨(R Z4245 u124 124),Z7715,(R Z4245 u124 124),(R Z4245 u124 124)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4642 u45 45) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z932,(R (R Z5195 u90 90) u96 96),Z932,Z932⟩,⟨Z1898,(R (R Z5755 u42 42) u107 107),Z1898,Z1898⟩,⟨Z3424,(R Z7205 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z339 7),Z4843,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5321 u90 90),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2204,Z6776,Z2204,Z2204⟩,⟨Z3656,Z7442,Z3656,Z3656⟩⟩,⟨⟨Z547,(R (R Z4971 u14 14) u45 45),Z547,Z547⟩,⟨Z1384,(R (R Z5441 u96 96) u124 124),Z1384,Z1384⟩,⟨Z2629,Z6885,Z2629,Z2629⟩,⟨(R Z4010 u42 42),(R Z7588 u28 28),(R Z4010 u42 42),(R Z4010 u42 42)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5084 u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u98 Z1739 98),Z5572,(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨(R u121 Z2955 121),Z7019,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4315,(R (R Z7740 u28 28) u119 119),Z4315,Z4315⟩⟩⟩,⟨⟨⟨Z165,(R Z4739 u14 14),Z165,Z165⟩,⟨Z973,Z5223,Z973,Z973⟩,⟨Z1954,(R Z5802 u107 107),Z1954,Z1954⟩,⟨Z3500,(R Z7254 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z386,(R (R Z4904 u14 14) u84 84),Z386,Z386⟩,⟨(R u71 Z1169 71),(R (R Z5347 u90 90) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6805 u119 119),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3764,(R Z7479 u44 44),Z3764,Z3764⟩⟩,⟨⟨Z587,(R Z4997 u14 14),Z587,Z587⟩,⟨Z1461,(R Z5469 u42 42),Z1461,Z1461⟩,⟨Z2663,Z6910,Z2663,Z2663⟩,⟨(R Z4098 u14 14),(R Z7628 u44 44),(R Z4098 u14 14),(R Z4098 u14 14)⟩⟩,⟨⟨(R Z779 u14 14),(R (R Z5106 u84 84) u107 107),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1768,(R (R (R Z5606 u38 38) u96 96) u124 124),Z1768,Z1768⟩,⟨(R u57 Z3034 57),Z7075,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨Z4402,(R (R Z7767 u28 28) u119 119),Z4402,Z4402⟩⟩⟩,⟨⟨⟨(R (R Z271 u14 14) u38 38),Z4778,(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨Z1050,(R Z5243 u96 96),Z1050,Z1050⟩,⟨(R u71 Z2010 71),(R Z6721 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3531,(R Z7292 u119 119),Z3531,Z3531⟩⟩,⟨⟨Z436,(R Z4923 u14 14),Z436,Z436⟩,⟨(R u57 Z1239 57),(R (R Z5377 u42 42) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u48 (R u46 Z2456 46) 48),Z6833,(R u48 (R u46 Z2456 46) 48),(R u48 (R u46 Z2456 46) 48)⟩,⟨Z3825,Z7513,Z3825,Z3825⟩⟩,⟨⟨Z626,(R (R (R Z5021 u14 14) u45 45) u107 107),Z626,Z626⟩,⟨Z1556,(R (R Z5512 u96 96) u107 107),Z1556,Z1556⟩,⟨(R u120 Z2693 120),Z6944,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨(R (R Z4154 u84 84) u107 107),Z7676,(R (R Z4154 u84 84) u107 107),(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5128 u42 42) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,(R Z5643 u96 96),Z1818,Z1818⟩,⟨Z3322,Z7121,Z3322,Z3322⟩,⟨(R (R Z4462 u96 96) u124 124),Z7824,(R (R Z4462 u96 96) u124 124),(R (R Z4462 u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4559 u42 42) u45 45),(R (R Z7851 u44 44) u119 119),(R u65 Z27 65)⟩,⟨Z888,(R (R (R Z5163 u84 84) u107 107) u124 124),Z888,Z888⟩,⟨(R u98 Z1857 98),(R (R (R Z5717 u38 38) u45 45) u107 107),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z3382,(R Z7168 u44 44),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z327 71),(R Z4817 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1097 u30 30),(R Z5286 u45 45),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u57 Z2099 57),Z6751,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3613,(R Z7401 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z518,(R (R Z4953 u14 14) u96 96),Z518,Z518⟩,⟨Z1368,Z5425,Z1368,Z1368⟩,⟨(R (R Z2584 u34 34) u58 58),(R Z6870 u44 44),(R (R Z2584 u34 34) u58 58),(R (R Z2584 u34 34) u58 58)⟩,⟨Z3884,(R (R Z7563 u44 44) u119 119),Z3884,Z3884⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5068 u84 84),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1659,(R (R Z5543 u42 42) u45 45),Z1659,Z1659⟩,⟨(R Z2848 u56 56),(R Z6988 u44 44),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨(R Z4259 u90 90),(R Z7727 u44 44),(R Z4259 u90 90),(R Z4259 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4679,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z942,(R (R Z5200 u45 45) u90 90),Z942,Z942⟩,⟨Z1903,(R (R Z5763 u42 42) u45 45),Z1903,Z1903⟩,⟨Z3430,Z7220,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z343 7),(R Z4853 u38 38),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1137 7),(R (R Z5330 u42 42) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2212 u44 44),(R Z6783 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3670,(R Z7448 u28 28),Z3670,Z3670⟩⟩,⟨⟨Z573,(R (R (R Z4980 u14 14) u38 38) u96 96),Z573,Z573⟩,⟨Z1388,Z5448,Z1388,Z1388⟩,⟨Z2635,Z6889,Z2635,Z2635⟩,⟨(R Z4042 u124 124),(R (R Z7593 u28 28) u44 44),(R Z4042 u124 124),(R Z4042 u124 124)⟩⟩,⟨⟨(R u71 Z740 71),(R Z5090 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u98 Z1744 98),(R Z5582 u124 124),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨(R u121 Z2962 121),Z7028,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4334 u107 107),(R Z7752 u28 28),(R Z4334 u107 107),(R Z4334 u107 107)⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4746 u14 14),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z980,(R Z5227 u45 45),Z980,Z980⟩,⟨Z1977,(R Z5823 u45 45),Z1977,Z1977⟩,⟨Z3506,Z7262,Z3506,Z3506⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4908 u14 14) u84 84) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1184,(R (R Z5353 u42 42) u90 90),Z1184,Z1184⟩,⟨(R Z2347 u125 125),Z6811,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3783,(R (R Z7485 u44 44) u119 119),Z3783,Z3783⟩⟩,⟨⟨Z591,(R (R (R Z5003 u14 14) u38 38) u107 107),Z591,Z591⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5477 u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2668,Z6920,Z2668,Z2668⟩,⟨(R Z4106 u14 14),(R Z7632 u119 119),(R Z4106 u14 14),(R Z4106 u14 14)⟩⟩,⟨⟨(R (R Z807 u96 96) u112 112),(R Z5111 u84 84),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨Z1787,(R (R (R Z5615 u42 42) u96 96) u124 124),Z1787,Z1787⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7085 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨(R Z4414 u124 124),(R Z7783 u44 44),(R Z4414 u124 124),(R Z4414 u124 124)⟩⟩⟩,⟨⟨⟨Z293,(R (R Z4788 u38 38) u90 90),Z293,Z293⟩,⟨Z1056,Z5252,Z1056,Z1056⟩,⟨(R u71 Z2021 71),(R Z6727 u44 44),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3550,Z7337,Z3550,Z3550⟩⟩,⟨⟨Z470,(R (R Z4927 u14 14) u42 42),Z470,Z470⟩,⟨(R u57 Z1254 57),(R (R Z5384 u90 90) u107 107),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2507,(R Z6839 u28 28),Z2507,Z2507⟩,⟨Z3837,Z7519,Z3837,Z3837⟩⟩,⟨⟨Z632,(R (R Z5031 u14 14) u45 45),Z632,Z632⟩,⟨(R u63 Z1563 63),(R Z5517 u96 96),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2719,Z6950,Z2719,Z2719⟩,⟨(R Z4170 u84 84),(R Z7688 u28 28),(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩,⟨⟨(R u65 Z853 65),(R Z5133 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1837,(R (R Z5661 u38 38) u124 124),Z1837,Z1837⟩,⟨Z3328,(R Z7130 u28 28),Z3328,Z3328⟩,⟨(R Z4478 u107 107),(R (R Z7829 u44 44) u119 119),(R Z4478 u107 107),(R Z4478 u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4498,(R Z7837 u44 44),(R u1 Z6 1)⟩,⟨Z866,(R (R Z5142 u38 38) u84 84),Z866,Z866⟩,⟨(R u98 Z1846 98),(R (R Z5678 u107 107) u124 124),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z3352,(R (R Z7136 u28 28) u119 119),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4797 u90 90) u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1067,(R (R Z5260 u38 38) u45 45),Z1067,Z1067⟩,⟨(R (R Z2053 u38 38) u56 56),Z6735,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨Z3568,(R Z7356 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R (R Z491 u66 66) u90 90),(R (R Z4937 u14 14) u90 90),(R (R Z491 u66 66) u90 90),(R (R Z491 u66 66) u90 90)⟩,⟨(R u121 Z1280 121),(R (R Z5393 u45 45) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2538 121),(R Z6845 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3861,(R Z7528 u28 28),Z3861,Z3861⟩⟩,⟨⟨Z644,(R (R Z5045 u14 14) u124 124),Z644,Z644⟩,⟨Z1591,Z5526,Z1591,Z1591⟩,⟨(R (R Z2744 u54 54) u61 61),Z6964,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z4205,(R Z7694 u28 28),Z4205,Z4205⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4614 u107 107) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z915 u66 66) u90 90),(R Z5179 u84 84),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨Z1862,(R (R Z5727 u38 38) u45 45),Z1862,Z1862⟩,⟨Z3390,Z7185,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z332 71),(R Z4824 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1103,Z5303,Z1103,Z1103⟩,⟨(R u121 Z2128 121),(R Z6760 u44 44),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3620,Z7416,Z3620,Z3620⟩⟩,⟨⟨Z531,(R Z4961 u14 14),Z531,Z531⟩,⟨Z1374,(R (R Z5432 u38 38) u96 96),Z1374,Z1374⟩,⟨(R u98 Z2602 98),(R Z6878 u44 44),(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨(R Z3939 u107 107),(R Z7578 u28 28),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5075 u84 84) u90 90) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z5551 u45 45) u107 107),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R u120 (R (R Z2927 u118 118) u119 119) 120),(R Z6995 u28 28),(R u120 (R (R Z2927 u118 118) u119 119) 120),(R u120 (R (R Z2927 u118 118) u119 119) 120)⟩,⟨(R (R Z4278 u90 90) u107 107),(R Z7732 u119 119),(R (R Z4278 u90 90) u107 107),(R (R Z4278 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨Z156,(R Z4715 u124 124),Z156,Z156⟩,⟨Z961,Z5208,Z961,Z961⟩,⟨Z1914,(R (R Z5777 u42 42) u124 124),Z1914,Z1914⟩,⟨Z3449,Z7232,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z364 71),(R Z4871 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1146 7),(R (R Z5338 u90 90) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2292 u107 107) u124 124),Z6790,(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,⟨Z3716,(R Z7457 u44 44),Z3716,Z3716⟩⟩,⟨⟨Z580,(R (R Z4986 u14 14) u96 96),Z580,Z580⟩,⟨Z1393,(R (R Z5456 u38 38) u45 45),Z1393,Z1393⟩,⟨Z2648,Z6895,Z2648,Z2648⟩,⟨(R (R Z4059 u14 14) u90 90),Z7603,(R (R Z4059 u14 14) u90 90),(R (R Z4059 u14 14) u90 90)⟩⟩,⟨⟨(R u71 Z749 71),(R Z5097 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u98 Z1755 98),(R (R Z5596 u96 96) u124 124),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u57 Z3020 57),Z7034,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z4374,(R (R Z7759 u28 28) u44 44),Z4374,Z4374⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4754 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z992 u28 28),(R Z5235 u96 96),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1990 7),(R (R Z5833 u45 45) u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3519,Z7278,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4913 u14 14) u45 45) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1205 u56 56),(R (R (R Z5363 u38 38) u42 42) u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u63 Z2418 63),Z6816,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3803,Z7496,Z3803,Z3803⟩⟩,⟨⟨Z596,(R (R (R Z5010 u14 14) u38 38) u124 124),Z596,Z596⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5486 u45 45) u124 124),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2676,Z6932,Z2676,Z2676⟩,⟨(R Z4131 u84 84),(R Z7649 u28 28),(R Z4131 u84 84),(R Z4131 u84 84)⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5118 u84 84) u96 96) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1797,(R (R Z5626 u45 45) u96 96),Z1797,Z1797⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7102,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨(R (R Z4434 u96 96) u107 107),(R Z7791 u44 44),(R (R Z4434 u96 96) u107 107),(R (R Z4434 u96 96) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4522 u38 38) u45 45),(R Z7844 u44 44),(R u1 Z14 1)⟩,⟨Z877,(R (R (R Z5149 u42 42) u45 45) u84 84),Z877,Z877⟩,⟨Z1850,Z5693,Z1850,Z1850⟩,⟨Z3359,Z7155,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z315 7),(R Z4805 u45 45),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1074 u69 69),(R (R Z5268 u42 42) u107 107),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u120 Z2068 120),Z6742,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3575,(R Z7366 u44 44),Z3575,Z3575⟩⟩,⟨⟨Z499,(R (R (R Z4941 u14 14) u38 38) u90 90),Z499,Z499⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5410 u90 90) u124 124),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2547 121),Z6853,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3866,(R Z7548 u44 44),Z3866,Z3866⟩⟩,⟨⟨Z679,(R Z5058 u84 84),Z679,Z679⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5532 u38 38) u42 42),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R (R (R Z2767 u118 118) u119 119) u125 125),Z6975,(R (R (R Z2767 u118 118) u119 119) u125 125),(R (R (R Z2767 u118 118) u119 119) u125 125)⟩,⟨(R Z4221 u45 45),Z7703,(R Z4221 u45 45),(R Z4221 u45 45)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4631 u45 45),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z922,(R (R Z5188 u84 84) u124 124),Z922,Z922⟩,⟨Z1871,(R (R Z5745 u38 38) u124 124),Z1871,Z1871⟩,⟨Z3417,(R Z7198 u44 44),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z336 7),(R Z4833 u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5316 u38 38) u90 90),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u98 Z2171 98),Z6773,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3647,Z7428,Z3647,Z3647⟩⟩,⟨⟨(R Z544 u107 107),(R Z4967 u14 14),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1378,(R Z5437 u96 96),Z1378,Z1378⟩,⟨Z2620,(R Z6882 u119 119),Z2620,Z2620⟩,⟨Z3994,(R Z7584 u44 44),Z3994,Z3994⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5080 u45 45) u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1701 65),(R Z5561 u45 45),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2946 57),(R (R Z7000 u28 28) u119 119),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z4306 u90 90) u124 124),(R (R Z7737 u28 28) u44 44),(R (R Z4306 u90 90) u124 124),(R (R Z4306 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨Z162,(R Z4736 u14 14),Z162,Z162⟩,⟨(R Z968 u84 84),Z5216,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1922 u69 69),(R (R Z5791 u45 45) u107 107),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z3491,(R Z7250 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4881 u45 45) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5343 u90 90) u96 96) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2334,(R Z6796 u28 28),Z2334,Z2334⟩,⟨Z3756,Z7471,Z3756,Z3756⟩⟩,⟨⟨Z584,(R (R Z4993 u14 14) u107 107),Z584,Z584⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R Z5462 u38 38) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨(R Z2660 u119 119),Z6899,(R Z2660 u119 119),(R Z2660 u119 119)⟩,⟨(R Z4074 u14 14),(R Z7623 u44 44),(R Z4074 u14 14),(R Z4074 u14 14)⟩⟩,⟨⟨(R u48 Z768 48),(R Z5103 u84 84),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R u98 (R Z1763 u66 66) 98),(R (R Z5602 u38 38) u96 96),(R u98 (R Z1763 u66 66) 98),(R u98 (R Z1763 u66 66) 98)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7051,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,⟨(R Z4386 u107 107),(R (R Z7764 u28 28) u44 44),(R Z4386 u107 107),(R Z4386 u107 107)⟩⟩⟩,⟨⟨⟨(R Z268 u14 14),(R (R Z4766 u84 84) u124 124),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1044,(R (R Z5239 u45 45) u96 96),Z1044,Z1044⟩,⟨(R u7 Z1996 7),Z6718,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3525,(R Z7288 u44 44),Z3525,Z3525⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4919 u14 14) u84 84) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u120 Z1224 120),(R (R (R Z5373 u42 42) u90 90) u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),Z6826,(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,⟨Z3821,Z7506,Z3821,Z3821⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z5016 u14 14) u42 42),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1499 u125 125),(R Z5509 u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2686,Z6939,Z2686,Z2686⟩,⟨(R (R Z4146 u38 38) u84 84),Z7658,(R (R Z4146 u38 38) u84 84),(R (R Z4146 u38 38) u84 84)⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5123 u84 84) u96 96),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1815 u107 107),(R Z5638 u96 96),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z3319,Z7115,Z3319,Z3319⟩,⟨(R Z4450 u96 96),(R Z7796 u119 119),(R Z4450 u96 96),(R Z4450 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4539 u38 38),(R Z7848 u119 119),(R u1 Z18 1)⟩,⟨Z882,(R (R (R Z5155 u42 42) u84 84) u124 124),Z882,Z882⟩,⟨Z1854,(R (R Z5711 u38 38) u42 42),Z1854,Z1854⟩,⟨Z3376,Z7165,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z320 71),(R Z4813 u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1079,(R (R Z5275 u42 42) u124 124),Z1079,Z1079⟩,⟨(R Z2078 u112 112),Z6746,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3593,(R (R Z7394 u44 44) u119 119),Z3593,Z3593⟩⟩,⟨⟨Z512,(R (R Z4948 u14 14) u90 90),Z512,Z512⟩,⟨(R Z1363 u28 28),(R Z5421 u42 42),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2560,Z6866,Z2560,Z2560⟩,⟨Z3881,Z7559,Z3881,Z3881⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z5062 u38 38) u84 84),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5537 u38 38),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u63 Z2836 63),Z6979,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨(R Z4247 u124 124),Z7716,(R Z4247 u124 124),(R Z4247 u124 124)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4643 u45 45) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z935,(R Z5196 u90 90),Z935,Z935⟩,⟨Z1899,(R (R Z5757 u42 42) u107 107),Z1899,Z1899⟩,⟨Z3425,Z7210,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z340 7),(R Z4847 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1129,(R Z5323 u90 90),Z1129,Z1129⟩,⟨Z2207,Z6779,Z2207,Z2207⟩,⟨Z3661,(R Z7444 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z548,(R Z4973 u14 14),Z548,Z548⟩,⟨Z1385,(R Z5444 u42 42),Z1385,Z1385⟩,⟨Z2632,Z6886,Z2632,Z2632⟩,⟨(R Z4014 u107 107),(R Z7590 u28 28),(R Z4014 u107 107),(R Z4014 u107 107)⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5086 u84 84) u90 90) u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u98 Z1740 98),Z5573,(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨(R u121 Z2956 121),Z7020,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4318 u96 96),(R Z7749 u28 28),(R Z4318 u96 96),(R Z4318 u96 96)⟩⟩⟩,⟨⟨⟨Z166,(R (R Z4740 u14 14) u38 38),Z166,Z166⟩,⟨Z974,(R Z5224 u38 38),Z974,Z974⟩,⟨(R u98 Z1957 98),(R (R Z5805 u107 107) u124 124),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z3501,(R Z7255 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z387,(R (R (R Z4905 u14 14) u84 84) u90 90),Z387,Z387⟩,⟨(R u71 Z1172 71),(R (R Z5348 u90 90) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6807,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3776,Z7481,Z3776,Z3776⟩⟩,⟨⟨Z588,(R Z4998 u14 14),Z588,Z588⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5471 u42 42) u124 124),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2664 u119 119),Z6912,(R Z2664 u119 119),(R Z2664 u119 119)⟩,⟨(R Z4099 u14 14),(R (R Z7629 u44 44) u119 119),(R Z4099 u14 14),(R Z4099 u14 14)⟩⟩,⟨⟨Z785,(R (R Z5107 u45 45) u84 84),Z785,Z785⟩,⟨Z1770,(R (R (R Z5609 u42 42) u45 45) u96 96),Z1770,Z1770⟩,⟨(R u121 Z3059 121),(R Z7078 u44 44),(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨Z4403,(R (R Z7768 u28 28) u119 119),Z4403,Z4403⟩⟩⟩,⟨⟨⟨Z287,(R Z4782 u124 124),Z287,Z287⟩,⟨Z1051,(R (R Z5245 u96 96) u124 124),Z1051,Z1051⟩,⟨(R u71 Z2012 71),Z6724,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3545,Z7301,Z3545,Z3545⟩⟩,⟨⟨Z440,(R (R Z4924 u14 14) u96 96),Z440,Z440⟩,⟨(R u57 Z1242 57),(R (R Z5378 u42 42) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u48 (R u46 Z2458 46) 48),Z6834,(R u48 (R u46 Z2458 46) 48),(R u48 (R u46 Z2458 46) 48)⟩,⟨Z3830,Z7515,Z3830,Z3830⟩⟩,⟨⟨Z628,(R (R Z5023 u14 14) u107 107),Z628,Z628⟩,⟨(R u63 Z1557 63),(R (R Z5513 u45 45) u96 96),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u120 Z2698 120),Z6947,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨(R (R Z4158 u45 45) u84 84),(R Z7682 u44 44),(R (R Z4158 u45 45) u84 84),(R (R Z4158 u45 45) u84 84)⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5129 u84 84) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1824,(R (R Z5645 u96 96) u124 124),Z1824,Z1824⟩,⟨Z3323,Z7123,Z3323,Z3323⟩,⟨(R (R Z4463 u96 96) u124 124),Z7825,(R (R Z4463 u96 96) u124 124),(R (R Z4463 u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4570 u42 42),(R Z7852 u119 119),(R u65 Z31 65)⟩,⟨Z897,(R (R Z5166 u45 45) u84 84),Z897,Z897⟩,⟨(R u98 Z1858 98),(R (R Z5720 u38 38) u107 107),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z3384,Z7170,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z328 71),(R Z4818 u45 45),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5287 u45 45),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2115 121),Z6753,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3614,Z7406,Z3614,Z3614⟩⟩,⟨⟨Z519,(R (R Z4955 u14 14) u38 38),Z519,Z519⟩,⟨Z1369,Z5426,Z1369,Z1369⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),Z6871,(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,⟨Z3886,Z7564,Z3886,Z3886⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5069 u84 84),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u1 Z1672 1),(R Z5545 u42 42),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u128 (R u120 Z2921 120) 128),Z6989,(R u128 (R u120 Z2921 120) 128),(R u128 (R u120 Z2921 120) 128)⟩,⟨(R (R Z4262 u90 90) u96 96),(R Z7728 u44 44),(R (R Z4262 u90 90) u96 96),(R (R Z4262 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4687 u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z943,(R Z5202 u90 90),Z943,Z943⟩,⟨Z1905,(R (R Z5764 u42 42) u45 45),Z1905,Z1905⟩,⟨Z3441,Z7222,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z344 7),(R Z4854 u38 38),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1139 7),(R (R Z5332 u45 45) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2283,Z6786,Z2283,Z2283⟩,⟨Z3689,(R (R Z7449 u28 28) u44 44),Z3689,Z3689⟩⟩,⟨⟨Z575,(R (R (R Z4981 u14 14) u42 42) u96 96),Z575,Z575⟩,⟨Z1389,Z5449,Z1389,Z1389⟩,⟨Z2637,Z6890,Z2637,Z2637⟩,⟨(R Z4043 u124 124),(R Z7594 u28 28),(R Z4043 u124 124),(R Z4043 u124 124)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5091 u38 38) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u98 Z1746 98),(R (R Z5589 u96 96) u107 107),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨(R u121 Z2963 121),Z7029,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4335 u107 107),(R (R Z7753 u28 28) u119 119),(R Z4335 u107 107),(R Z4335 u107 107)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z4749 u14 14) u124 124),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨Z982,Z5229,Z982,Z982⟩,⟨(R u7 Z1981 7),(R Z5824 u45 45),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3508,Z7273,Z3508,Z3508⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4909 u14 14) u84 84),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1193,(R (R Z5354 u90 90) u107 107),Z1193,Z1193⟩,⟨Z2401,Z6812,Z2401,Z2401⟩,⟨Z3787,Z7486,Z3787,Z3787⟩⟩,⟨⟨Z592,(R (R (R Z5004 u14 14) u38 38) u45 45),Z592,Z592⟩,⟨Z1484,(R (R Z5479 u107 107) u124 124),Z1484,Z1484⟩,⟨Z2669,(R Z6922 u28 28),Z2669,Z2669⟩,⟨(R Z4107 u14 14),(R Z7633 u28 28),(R Z4107 u14 14),(R Z4107 u14 14)⟩⟩,⟨⟨(R (R Z808 u96 96) u112 112),(R (R Z5113 u84 84) u124 124),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1788,(R (R (R Z5617 u45 45) u96 96) u107 107),Z1788,Z1788⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7090,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨(R Z4415 u124 124),Z7784,(R Z4415 u124 124),(R Z4415 u124 124)⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z4789 u42 42) u90 90),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1058,Z5253,Z1058,Z1058⟩,⟨(R Z2024 u119 119),Z6728,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z3551,Z7340,Z3551,Z3551⟩⟩,⟨⟨Z473,(R (R Z4929 u14 14) u45 45),Z473,Z473⟩,⟨(R u121 Z1274 121),(R (R Z5386 u90 90) u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2509 57),(R Z6841 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3854,(R Z7522 u28 28),Z3854,Z3854⟩⟩,⟨⟨Z635,(R (R Z5032 u14 14) u45 45),Z635,Z635⟩,⟨(R u63 Z1566 63),(R (R Z5519 u96 96) u124 124),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2735,Z6954,Z2735,Z2735⟩,⟨(R (R Z4182 u84 84) u124 124),(R Z7690 u28 28),(R (R Z4182 u84 84) u124 124),(R (R Z4182 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z854 65),(R Z5134 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1839 u34 34) u44 44),(R Z5667 u42 42),(R (R Z1839 u34 34) u44 44),(R (R Z1839 u34 34) u44 44)⟩,⟨Z3333,(R Z7132 u28 28),Z3333,Z3333⟩,⟨(R Z4482 u45 45),Z7830,(R Z4482 u45 45),(R Z4482 u45 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4506 u124 124),(R Z7838 u44 44),(R u1 Z7 1)⟩,⟨Z869,(R (R Z5143 u38 38) u84 84),Z869,Z869⟩,⟨(R u98 Z1847 98),(R Z5681 u45 45),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z3353,(R Z7141 u44 44),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z306 7),Z4799,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1070 u69 69),(R Z5262 u38 38),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2057,Z6737,Z2057,Z2057⟩,⟨Z3570,(R (R Z7358 u28 28) u44 44),Z3570,Z3570⟩⟩,⟨⟨(R (R Z492 u66 66) u90 90),(R (R Z4938 u14 14) u90 90),(R (R Z492 u66 66) u90 90),(R (R Z492 u66 66) u90 90)⟩,⟨(R Z1282 u90 90),(R (R (R Z5395 u45 45) u90 90) u124 124),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 Z2541 121),(R Z6846 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3862,(R Z7529 u28 28),Z3862,Z3862⟩⟩,⟨⟨(R Z646 u69 69),(R Z5047 u14 14),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1600 u96 96),Z5527,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R Z2745 u61 61),Z6966,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z4206,(R Z7695 u28 28),Z4206,Z4206⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4626 u45 45),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z916 u66 66) u84 84) u90 90),(R (R Z5181 u84 84) u124 124),(R (R (R Z916 u66 66) u84 84) u90 90),(R (R (R Z916 u66 66) u84 84) u90 90)⟩,⟨Z1863,(R (R Z5728 u38 38) u45 45),Z1863,Z1863⟩,⟨Z3412,(R Z7192 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4827 u38 38) u96 96),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1105,(R Z5305 u124 124),Z1105,Z1105⟩,⟨(R Z2131 u107 107),Z6761,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3642,Z7418,Z3642,Z3642⟩⟩,⟨⟨Z540,(R Z4962 u14 14),Z540,Z540⟩,⟨Z1375,(R (R Z5433 u42 42) u96 96),Z1375,Z1375⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z6879 u44 44),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨(R Z3974 u14 14),Z7579,(R Z3974 u14 14),(R Z3974 u14 14)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5076 u84 84) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5553 u107 107),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R u57 Z2939 57),(R (R Z6997 u28 28) u44 44),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z4282 u45 45) u90 90),(R Z7734 u28 28),(R (R Z4282 u45 45) u90 90),(R (R Z4282 u45 45) u90 90)⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4733 u14 14) u84 84),Z158,Z158⟩,⟨(R Z964 u84 84),(R Z5209 u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1919 u69 69),(R (R Z5781 u42 42) u124 124),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z3469,Z7243,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4874 u107 107) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1148 7),(R (R Z5340 u90 90) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2293 u107 107) u112 112) u124 124),Z6791,(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124)⟩,⟨Z3718,Z7459,Z3718,Z3718⟩⟩,⟨⟨Z581,(R (R Z4987 u14 14) u96 96),Z581,Z581⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z5458 u38 38),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨Z2649,Z6896,Z2649,Z2649⟩,⟨(R Z4062 u14 14),Z7613,(R Z4062 u14 14),(R Z4062 u14 14)⟩⟩,⟨⟨(R u71 Z751 71),(R Z5098 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u98 (R Z1760 u66 66) 98),(R (R (R Z5598 u38 38) u42 42) u96 96),(R u98 (R Z1760 u66 66) 98),(R u98 (R Z1760 u66 66) 98)⟩,⟨(R u57 Z3021 57),(R Z7043 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4378 u38 38),(R Z7761 u28 28),(R Z4378 u38 38),(R Z4378 u38 38)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4758 u42 42) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z996 u28 28),(R (R Z5236 u38 38) u96 96),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u7 Z1992 7),(R Z5855 u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3521,(R Z7283 u44 44),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4915 u14 14) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1206 u56 56),(R (R (R Z5364 u38 38) u90 90) u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u63 Z2420 63),(R Z6817 u119 119),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3805,(R Z7497 u44 44),Z3805,Z3805⟩⟩,⟨⟨Z597,(R (R (R Z5012 u14 14) u42 42) u107 107),Z597,Z597⟩,⟨(R (R Z1496 u94 94) u125 125),Z5494,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2680,Z6933,Z2680,Z2680⟩,⟨(R Z4135 u84 84),(R Z7650 u28 28),(R Z4135 u84 84),(R Z4135 u84 84)⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5119 u45 45) u84 84) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1803,(R (R Z5627 u45 45) u96 96),Z1803,Z1803⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7104,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨(R (R Z4438 u45 45) u96 96),(R Z7792 u44 44),(R (R Z4438 u45 45) u96 96),(R (R Z4438 u45 45) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4523 u38 38) u45 45),(R (R Z7845 u44 44) u119 119),(R u1 Z15 1)⟩,⟨Z878,(R (R Z5151 u42 42) u84 84),Z878,Z878⟩,⟨Z1851,(R Z5696 u124 124),Z1851,Z1851⟩,⟨Z3372,Z7158,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z316 7),Z4807,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1075 u69 69),(R (R Z5269 u42 42) u45 45),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z2069,Z6743,Z2069,Z2069⟩,⟨Z3579,Z7367,Z3579,Z3579⟩⟩,⟨⟨Z500,(R (R (R Z4942 u14 14) u42 42) u90 90),Z500,Z500⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5413 u90 90) u124 124),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2548 121),Z6854,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3868,Z7549,Z3868,Z3868⟩⟩,⟨⟨Z680,(R Z5059 u84 84),Z680,Z680⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5533 u38 38) u107 107),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R (R (R Z2769 u118 118) u119 119) u125 125),Z6976,(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R (R Z2769 u118 118) u119 119) u125 125)⟩,⟨(R Z4222 u45 45),Z7713,(R Z4222 u45 45),(R Z4222 u45 45)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4634 u45 45),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z926,(R Z5193 u90 90),Z926,Z926⟩,⟨(R (R Z1893 u38 38) u45 45),(R (R Z5748 u38 38) u124 124),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨Z3418,Z7199,Z3418,Z3418⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4836 u96 96) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5317 u42 42) u90 90),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u98 Z2177 98),Z6774,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3649,Z7437,Z3649,Z3649⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4968 u14 14) u38 38),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1379,(R Z5438 u96 96),Z1379,Z1379⟩,⟨Z2623,(R Z6883 u119 119),Z2623,Z2623⟩,⟨(R Z3998 u96 96),Z7585,(R Z3998 u96 96),(R Z3998 u96 96)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5082 u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1703 65),(R Z5562 u45 45),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2947 57),Z7016,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4307 u90 90) u124 124),(R Z7738 u28 28),(R (R Z4307 u90 90) u124 124),(R (R Z4307 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨Z163,(R Z4737 u14 14),Z163,Z163⟩,⟨Z969,Z5218,Z969,Z969⟩,⟨(R Z1923 u69 69),(R (R Z5792 u45 45) u107 107),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z3495,(R Z7252 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u71 Z369 71),Z4889,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5344 u45 45) u90 90) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2336,Z6799,Z2336,Z2336⟩,⟨Z3762,Z7472,Z3762,Z3762⟩⟩,⟨⟨Z585,(R (R Z4994 u14 14) u45 45),Z585,Z585⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R Z5465 u42 42) u45 45),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R Z2661 u119 119),(R Z6900 u119 119),(R Z2661 u119 119),(R Z2661 u119 119)⟩,⟨(R (R Z4082 u14 14) u42 42),Z7625,(R (R Z4082 u14 14) u42 42),(R (R Z4082 u14 14) u42 42)⟩⟩,⟨⟨(R u48 Z777 48),(R (R Z5104 u38 38) u84 84),(R u48 Z777 48),(R u48 Z777 48)⟩,⟨Z1765,(R (R Z5603 u38 38) u96 96),Z1765,Z1765⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7062,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,⟨(R Z4390 u45 45),(R (R (R Z7765 u28 28) u44 44) u119 119),(R Z4390 u45 45),(R Z4390 u45 45)⟩⟩⟩,⟨⟨⟨(R (R Z269 u14 14) u38 38),(R Z4768 u90 90),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1046,(R Z5241 u96 96),Z1046,Z1046⟩,⟨(R u7 Z1997 7),Z6719,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3528,(R (R Z7289 u44 44) u119 119),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4921 u14 14) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R (R Z5374 u42 42) u45 45) u90 90),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z6829 u28 28),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3823,(R Z7508 u44 44),Z3823,Z3823⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R (R Z5017 u14 14) u42 42),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨Z1553,(R (R Z5510 u38 38) u96 96),Z1553,Z1553⟩,⟨(R Z2689 u56 56),Z6940,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨(R (R Z4150 u42 42) u84 84),Z7667,(R (R Z4150 u42 42) u84 84),(R (R Z4150 u42 42) u84 84)⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5125 u84 84) u96 96) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1816 u107 107),(R Z5639 u96 96),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z3320,Z7116,Z3320,Z3320⟩,⟨(R Z4454 u96 96),(R Z7819 u44 44),(R Z4454 u96 96),(R Z4454 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4547 u38 38) u124 124),(R Z7849 u44 44),(R u65 Z25 65)⟩,⟨Z884,(R (R Z5159 u84 84) u107 107),Z884,Z884⟩,⟨(R u98 Z1855 98),(R (R Z5712 u38 38) u42 42),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨Z3378,(R Z7166 u119 119),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z321 71),(R Z4815 u38 38),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1082,(R (R Z5277 u45 45) u107 107),Z1082,Z1082⟩,⟨Z2083,(R Z6747 u119 119),Z2083,Z2083⟩,⟨Z3596,Z7398,Z3596,Z3596⟩⟩,⟨⟨Z514,(R (R (R Z4950 u14 14) u90 90) u124 124),Z514,Z514⟩,⟨(R Z1364 u28 28),(R Z5422 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2581 u34 34) u54 54) u58 58),Z6867,(R (R (R Z2581 u34 34) u54 54) u58 58),(R (R (R Z2581 u34 34) u54 54) u58 58)⟩,⟨Z3882,(R Z7561 u44 44),Z3882,Z3882⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5065 u45 45) u84 84),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5538 u38 38),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2838,Z6983,Z2838,Z2838⟩,⟨(R Z4254 u90 90),(R Z7723 u44 44),(R Z4254 u90 90),(R Z4254 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4674,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z938,(R (R Z5197 u38 38) u90 90),Z938,Z938⟩,⟨Z1900,(R (R (R Z5759 u42 42) u107 107) u124 124),Z1900,Z1900⟩,⟨Z3427,(R Z7211 u44 44),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4850 u38 38) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1132 7),(R Z5328 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2209,Z6780,Z2209,Z2209⟩,⟨Z3663,(R Z7446 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z551,(R (R Z4977 u14 14) u124 124),Z551,Z551⟩,⟨Z1386,(R Z5445 u107 107),Z1386,Z1386⟩,⟨Z2633,Z6887,Z2633,Z2633⟩,⟨(R Z4015 u107 107),(R Z7591 u28 28),(R Z4015 u107 107),(R Z4015 u107 107)⟩⟩,⟨⟨(R u71 Z736 71),(R Z5088 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u98 Z1741 98),(R Z5575 u124 124),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨(R u121 Z2957 121),(R Z7021 u119 119),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4322,(R (R Z7750 u28 28) u44 44),Z4322,Z4322⟩⟩⟩,⟨⟨⟨Z185,(R (R Z4743 u14 14) u45 45),Z185,Z185⟩,⟨Z976,(R Z5225 u42 42),Z976,Z976⟩,⟨(R u98 Z1963 98),(R (R Z5809 u107 107) u124 124),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z3503,(R (R Z7256 u28 28) u119 119),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4906 u14 14) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1177 u119 119),(R (R (R Z5350 u90 90) u96 96) u124 124),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6808 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3778,(R Z7483 u44 44),Z3778,Z3778⟩⟩,⟨⟨Z589,(R (R Z5000 u14 14) u124 124),Z589,Z589⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5473 u45 45) u107 107),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2665 u119 119),(R Z6913 u44 44),(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨(R Z4102 u14 14),Z7630,(R Z4102 u14 14),(R Z4102 u14 14)⟩⟩,⟨⟨Z795,(R Z5109 u84 84),Z795,Z795⟩,⟨Z1771,(R (R Z5611 u42 42) u96 96),Z1771,Z1771⟩,⟨(R (R (R Z3069 u107 107) u124 124) u127 127),Z7079,(R (R (R Z3069 u107 107) u124 124) u127 127),(R (R (R Z3069 u107 107) u124 124) u127 127)⟩,⟨Z4406,(R Z7778 u44 44),Z4406,Z4406⟩⟩⟩,⟨⟨⟨Z288,(R Z4785 u90 90),Z288,Z288⟩,⟨Z1053,(R Z5247 u38 38),Z1053,Z1053⟩,⟨(R u71 Z2016 71),Z6725,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3546,Z7314,Z3546,Z3546⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4925 u14 14),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u57 Z1245 57),(R (R (R Z5380 u42 42) u90 90) u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u48 Z2463 48),(R Z6835 u44 44),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3833,Z7517,Z3833,Z3833⟩⟩,⟨⟨Z629,(R (R (R Z5027 u14 14) u107 107) u124 124),Z629,Z629⟩,⟨(R u63 Z1560 63),(R Z5515 u96 96),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u120 Z2704 120),Z6948,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨(R Z4166 u84 84),(R Z7683 u44 44),(R Z4166 u84 84),(R Z4166 u84 84)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5130 u45 45) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1825,(R (R Z5648 u96 96) u124 124),Z1825,Z1825⟩,⟨Z3325,Z7126,Z3325,Z3325⟩,⟨(R Z4470 u38 38),(R Z7827 u44 44),(R Z4470 u38 38),(R Z4470 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4571 u42 42),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z911 u66 66) u84 84) u90 90),(R (R Z5167 u45 45) u84 84),(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,⟨(R u98 Z1859 98),(R (R Z5721 u38 38) u107 107),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z3385,(R Z7172 u119 119),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z329 71),Z4820,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5288 u45 45),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 Z2117 121),(R Z6754 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3615,Z7408,Z3615,Z3615⟩⟩,⟨⟨Z520,(R (R Z4956 u14 14) u42 42),Z520,Z520⟩,⟨Z1370,Z5427,Z1370,Z1370⟩,⟨(R (R (R Z2586 u34 34) u54 54) u58 58),(R Z6874 u44 44),(R (R (R Z2586 u34 34) u54 54) u58 58),(R (R (R Z2586 u34 34) u54 54) u58 58)⟩,⟨(R Z3903 u84 84),(R Z7565 u119 119),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩,⟨⟨Z705,(R (R Z5071 u84 84) u124 124),Z705,Z705⟩,⟨(R u1 Z1674 1),(R Z5546 u42 42),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u128 (R u120 Z2922 120) 128),Z6990,(R u128 (R u120 Z2922 120) 128),(R u128 (R u120 Z2922 120) 128)⟩,⟨(R (R Z4263 u90 90) u96 96),(R (R Z7729 u44 44) u119 119),(R (R Z4263 u90 90) u96 96),(R (R Z4263 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4695,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z954,(R Z5203 u90 90),Z954,Z954⟩,⟨Z1908,(R (R (R Z5766 u42 42) u45 45) u124 124),Z1908,Z1908⟩,⟨Z3443,(R Z7223 u44 44),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4857 u38 38) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1141 7),(R Z5334 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2289 u107 107) u112 112) u124 124),Z6787,(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R (R Z2289 u107 107) u112 112) u124 124)⟩,⟨Z3690,(R Z7450 u28 28),Z3690,Z3690⟩⟩,⟨⟨Z576,(R (R (R Z4982 u14 14) u96 96) u107 107),Z576,Z576⟩,⟨Z1390,(R Z5452 u124 124),Z1390,Z1390⟩,⟨Z2642,(R Z6891 u28 28),Z2642,Z2642⟩,⟨(R (R Z4050 u14 14) u84 84),(R Z7595 u28 28),(R (R Z4050 u14 14) u84 84),(R (R Z4050 u14 14) u84 84)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5092 u42 42) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u98 Z1749 98),(R Z5592 u96 96),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7031 u44 44),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨Z4347,(R (R Z7755 u28 28) u44 44),Z4347,Z4347⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R Z4751 u84 84),(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,⟨Z983,Z5230,Z983,Z983⟩,⟨(R u7 Z1984 7),(R (R Z5826 u45 45) u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3512,(R Z7274 u44 44),Z3512,Z3512⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4910 u14 14) u38 38) u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1194,(R (R Z5355 u45 45) u90 90),Z1194,Z1194⟩,⟨(R u63 (R u48 Z2407 48) 63),Z6813,(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3789,(R Z7488 u119 119),Z3789,Z3789⟩⟩,⟨⟨Z593,(R (R Z5006 u14 14) u38 38),Z593,Z593⟩,⟨Z1485,(R Z5482 u45 45),Z1485,Z1485⟩,⟨Z2670,Z6925,Z2670,Z2670⟩,⟨(R (R Z4114 u14 14) u124 124),(R Z7639 u44 44),(R (R Z4114 u14 14) u124 124),(R (R Z4114 u14 14) u124 124)⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z5115 u84 84) u96 96),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1790,(R (R Z5619 u96 96) u107 107),Z1790,Z1790⟩,⟨(R u63 Z3231 63),Z7096,(R u63 Z3231 63),(R u63 Z3231 63)⟩,⟨(R Z4422 u96 96),Z7785,(R Z4422 u96 96),(R Z4422 u96 96)⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z4791 u45 45) u90 90),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1060,(R Z5256 u124 124),Z1060,Z1060⟩,⟨Z2030,Z6729,Z2030,Z2030⟩,⟨Z3563,Z7341,Z3563,Z3563⟩⟩,⟨⟨Z479,(R Z4931 u14 14),Z479,Z479⟩,⟨(R u121 Z1276 121),(R (R (R Z5388 u90 90) u107 107) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2512 57),(R Z6842 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3858,(R Z7524 u28 28),Z3858,Z3858⟩⟩,⟨⟨Z637,(R (R (R Z5034 u14 14) u45 45) u124 124),Z637,Z637⟩,⟨(R u63 Z1569 63),(R Z5522 u42 42),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6955 u44 44),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R (R Z4183 u84 84) u124 124),(R Z7691 u28 28),(R (R Z4183 u84 84) u124 124),(R (R Z4183 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5136 u84 84) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1842 u34 34) u44 44),(R (R Z5670 u42 42) u124 124),(R (R Z1842 u34 34) u44 44),(R (R Z1842 u34 34) u44 44)⟩,⟨Z3339,(R (R Z7133 u28 28) u44 44),Z3339,Z3339⟩,⟨Z4490,(R Z7831 u119 119),Z4490,Z4490⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34716 ok34716)
