import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1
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
private def s31049 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 954848892238331932) (lf 90117) (lf 90117)) (node (lf 15369281669) (lf 954857686116761644) (lf 15369281669) (lf 15369281669)) (node (lf 6107619411) (lf 1130496974890811412) (lf 6107619411) (lf 6107619411)) (node (lf 131957436039342) (lf 1071971072872398928) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 774698310208405636) (lf 1008922871206674443) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 106114751783085) (lf 123157516992608) (lf 106114751783085) (lf 106114751783085)) (node (lf 14564384969) (lf 1130517867088445482) (lf 14564384969) (lf 14564384969)) (lf 1693419988264583256)) (node (node (lf 1286293) (lf 954868684588482588) (lf 1286293) (lf 1286293)) (node (lf 15235326147) (lf 8412697192288196706376) (lf 15235326147) (lf 15235326147)) (node (lf 1008928926440472734) (lf 1044949471886704648) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3162391)) (node (node (lf 18143888236557) (lf 136352327729192) (lf 18143888236557) (lf 18143888236557)) (node (lf 6107553867) (lf 1026940568922259546) (lf 6107553867) (lf 6107553867)) (node (lf 15638257831) (lf 7969903251635556663322) (lf 15638257831) (lf 15638257831)) (lf 3342681))) (node (node (node (lf 1597587) (lf 94565113888779) (lf 1597587) (lf 1597587)) (node (lf 22542605918217) (lf 9150593961442522431532) (lf 22542605918217) (lf 22542605918217)) (node (lf 102762974726248130400632852) (lf 138004279771158) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 132507057856689)) (node (node (lf 1140957193) (lf 1035951066443415563) (lf 1140957193) (lf 1140957193)) (node (lf 12282388643) (lf 1035937878343729224) (lf 12282388643) (lf 12282388643)) (node (lf 52232909905995) (lf 118759604789336) (lf 52232909905995) (lf 52232909905995)) (lf 2105595)) (node (node (lf 14429642899) (lf 8043735265026314502172) (lf 14429642899) (lf 14429642899)) (node (lf 125907571875973) (lf 9150666034429723279432) (lf 125907571875973) (lf 125907571875973)) (node (lf 123710025179297) (lf 828755799320117260) (lf 123710025179297) (lf 123710025179297)) (lf 3178789)) (node (node (lf 10805829787) (lf 1026938369496236072) (lf 10805829787) (lf 10805829787)) (node (lf 6241787917) (lf 8855473108646722584676) (lf 6241787917) (lf 6241787917)) (node (lf 136904835899593) (lf 8781415881189735350308) (lf 136904835899593) (lf 136904835899593)) (lf 3391845))) (node (node (node (lf 11074117765) (lf 126456051843083) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131661) (lf 12886392938) (lf 26941055131661) (lf 26941055131661)) (node (lf 12618104422856248672278) (lf 1130493677161185312) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 811091)) (node (node (lf 14026940553) (lf 136347495776267) (lf 14026940553) (lf 14026940553)) (node (lf 1107986125593821334) (lf 1117010368217940054) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6241869909) (lf 138004280246352) (lf 6241869909) (lf 6241869909)) (lf 17248821441)) (node (node (lf 14563860617) (lf 1008892085552283676) (lf 14563860617) (lf 14563860617)) (node (lf 15503909071) (lf 9150593983432754987092) (lf 15503909071) (lf 15503909071)) (node (lf 7181475939) (lf 1044953870201716748) (lf 7181475939) (lf 7181475939)) (lf 3178801)) (node (node (lf 15100813471) (lf 1117024657037197352) (lf 15100813471) (lf 15100813471)) (node (lf 1712335) (lf 1130488177992351752) (lf 1712335) (lf 1712335)) (node (lf 13355929156955920744490) (lf 127555698212902) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3408241))) (node (node (node (lf 1138699) (lf 125357211287563) (lf 1138699) (lf 1138699)) (node (lf 1062946280693907596) (lf 1117009268035223636) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 53332287348809) (lf 1130517866685792292) (lf 53332287348809) (lf 53332287348809)) (lf 958565)) (node (node (lf 14161207443) (lf 8412490002516081475612) (lf 14161207443) (lf 14161207443)) (node (lf 352283) (lf 131954281152618) (lf 352283) (lf 352283)) (node (lf 1826911) (lf 828753600028393480) (lf 1826911) (lf 1826911)) (lf 3326217)) (node (node (lf 972878685320429704) (lf 94565113888808) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 13490495625) (lf 8855446079352376918102) (lf 13490495625) (lf 13490495625)) (node (lf 128108474425509) (lf 8191291199919214952470) (lf 128108474425509) (lf 128108474425509)) (lf 3457357)) (node (node (lf 12013838499) (lf 1026926279700283436) (lf 12013838499) (lf 12013838499)) (node (lf 101553901350691461298454544) (lf 1130488178260787212) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1957999) (lf 936849889374634032) (lf 1957999) (lf 1957999)) (lf 3391869)))) (node (node (node (node (lf 286731) (lf 1116978478823964700) (lf 286731) (lf 286731)) (node (lf 10847144904496058220550) (lf 8265105209906579554348) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14698586323) (lf 1130534358286712852) (lf 14698586323) (lf 14698586323)) (node (lf 62129856946257) (lf 1071978769453793374) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1187979) (lf 1117009265149542484) (lf 1187979) (lf 1187979)) (node (lf 132504104607917) (lf 1080989267109216356) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101272277) (lf 101166881873968) (lf 15101272277) (lf 15101272277)) (lf 141303956185273)) (node (node (lf 1745045) (lf 1026926278626541596) (lf 1745045) (lf 1745045)) (node (lf 14161633475) (lf 8412724213885960978504) (lf 14161633475) (lf 14161633475)) (node (lf 53332690051153) (lf 828743704692031500) (lf 53332690051153) (lf 53332690051153)) (lf 3293463)) (node (node (lf 85837127663780156267462668) (lf 1026930672914726952) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 58829979639883) (lf 1080983764853407834) (lf 58829979639883) (lf 58829979639883)) (node (lf 135805726941351) (lf 828753601639006240) (lf 135805726941351) (lf 135805726941351)) (lf 3473755))) (node (node (node (lf 872488965) (lf 1116987274916986924) (lf 872488965) (lf 872488965)) (node (lf 1333088032240467976) (lf 1035922479409578028) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 117112149942421) (lf 1130494776270176282) (lf 117112149942421) (lf 117112149942421)) (lf 132506789224625)) (node (node (lf 2214731785) (lf 125351439925259) (lf 2214731785) (lf 2214731785)) (node (lf 12416491669) (lf 963886881375436884) (lf 12416491669) (lf 12416491669)) (node (lf 12765570287955625000986) (lf 130854232694894) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 2105565)) (node (node (lf 118208171532435) (lf 954848890023739420) (lf 118208171532435) (lf 118208171532435)) (node (lf 1026930679425286276) (lf 963886875604074580) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123709890961569) (lf 882806691430170636) (lf 123709890961569) (lf 123709890961569)) (lf 3227943)) (node (node (lf 14966579355) (lf 119853881704488) (lf 14966579355) (lf 14966579355)) (node (lf 12249124497688330010636) (lf 9150666049822886068324) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 1117020816129425608) (lf 7969903257133114802212) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3359079))) (node (node (node (lf 13221798021) (lf 136351656640523) (lf 13221798021) (lf 13221798021)) (node (lf 90673421184014633310388236) (lf 963880283634581576) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 16577667287) (lf 1130514567882424352) (lf 16577667287) (lf 16577667287)) (lf 2056439)) (node (node (lf 7674638256168252833928) (lf 105563585576988) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12953526455) (lf 119859653197914) (lf 12953526455) (lf 12953526455)) (node (lf 794717) (lf 1130534362850115672) (lf 794717) (lf 794717)) (lf 3195139)) (node (node (lf 14563942549) (lf 8855464061865049227292) (lf 14563942549) (lf 14563942549)) (node (lf 126458200178888) (lf 8855473099850629562452) (lf 126458200178888) (lf 126458200178888)) (node (lf 15369789635) (lf 8781343814799604269076) (lf 15369789635) (lf 15369789635)) (lf 3391803)) (node (node (lf 15100813469) (lf 963870387358842924) (lf 15100813469) (lf 15100813469)) (node (lf 14966972619) (lf 1130496974085505032) (lf 14966972619) (lf 14966972619)) (node (lf 7315742821) (lf 1044931881982099498) (lf 7315742821) (lf 7315742821)) (lf 3359091))) (node (node (node (lf 614411) (lf 131954281152523) (lf 614411) (lf 614411)) (node (lf 11879702695) (lf 1035945574254035030) (lf 11879702695) (lf 11879702695)) (node (lf 66526963769429) (lf 1130496976098770982) (lf 66526963769429) (lf 66526963769429)) (lf 8121147495)) (node (node (lf 1220629) (lf 9150359765465805717532) (lf 1220629) (lf 1220629)) (node (lf 4094009373) (lf 8265096218100487585864) (lf 4094009373) (lf 4094009373)) (node (lf 6510338127) (lf 828759097586614280) (lf 6510338127) (lf 6510338127)) (lf 3260685)) (node (node (lf 6107144219) (lf 109963377180712) (lf 6107144219) (lf 6107144219)) (node (lf 15638143177) (lf 8855464093750886432854) (lf 15638143177) (lf 15638143177)) (node (lf 1044961022799544484) (lf 7969714100451206758426) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3342673)) (node (node (lf 15235080355) (lf 1116998272247857196) (lf 15235080355) (lf 15235080355)) (node (lf 123709085524113) (lf 1130496974353940492) (lf 123709085524113) (lf 123709085524113)) (node (lf 7584211047) (lf 1071957878195994672) (lf 7584211047) (lf 7584211047)) (lf 3506557)))) (node (node (node (node (lf 1138821) (lf 7113867275) (lf 1138821) (lf 1138821)) (node (lf 127005875298467) (lf 8412697176895033917484) (lf 127005875298467) (lf 127005875298467)) (node (lf 14430134467) (lf 1130494776001740822) (lf 14430134467) (lf 14430134467)) (node (lf 13577312605488510795824) (lf 1044953873959813188) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1302667) (lf 117654858416139) (lf 1302667) (lf 1302667)) (node (lf 1080969475564880044) (lf 131953610063978) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 136904298930377) (lf 1130517867491098672) (lf 136904298930377) (lf 136904298930377)) (lf 1121531562716496056)) (node (node (lf 1237015) (lf 1116998271174115356) (lf 1237015) (lf 1237015)) (node (lf 6778593349) (lf 9150593976835685220424) (lf 6778593349) (lf 6778593349)) (node (lf 53332287299617) (lf 828747003226963980) (lf 53332287299617) (lf 53332287299617)) (lf 3473693)) (node (node (lf 86322065875085) (lf 1117002666804314152) (lf 86322065875085) (lf 86322065875085)) (node (lf 119860593516682) (lf 1026943867457142880) (lf 119860593516682) (lf 119860593516682)) (node (lf 132506789404901) (lf 972878685319921696) (lf 132506789404901) (lf 132506789404901)) (lf 3277151))) (node (node (node (lf 1409392645) (lf 116560447496276) (lf 1409392645) (lf 1409392645)) (node (lf 7181017131) (lf 9150666019036560490540) (lf 7181017131) (lf 7181017131)) (node (lf 990910679573217428) (lf 1130511268944838682) (lf 990910679573217428) (lf 990910679573217428)) (lf 8892402629997261095088)) (node (node (lf 5436088337) (lf 1117018061242564708) (lf 5436088337) (lf 5436088337)) (node (lf 11946721428) (lf 1035944475413495892) (lf 11946721428) (lf 11946721428)) (node (lf 122610245001371) (lf 1130534361507938372) (lf 122610245001371) (lf 122610245001371)) (lf 974943)) (node (node (lf 10805764245) (lf 8265105201110486532124) (lf 10805764245) (lf 10805764245)) (node (lf 14430052547) (lf 8412697198885266473044) (lf 14430052547) (lf 14430052547)) (node (lf 9445746397716005191888) (lf 127555697999884) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3162411)) (node (node (lf 53328528777233) (lf 1080987063388209192) (lf 53328528777233) (lf 53328528777233)) (node (lf 1695823) (lf 137997837049864) (lf 1695823) (lf 1695823)) (node (lf 61030211084331) (lf 8781415882289246978086) (lf 61030211084331) (lf 61030211084331)) (lf 3391851))) (node (node (node (lf 1122313) (lf 109964048818248) (lf 1122313) (lf 1122313)) (node (lf 97318390292645) (lf 109963377459272) (lf 97318390292645) (lf 97318390292645)) (node (lf 16577716439) (lf 1130525562998865952) (lf 16577716439) (lf 16577716439)) (lf 2056419)) (node (node (lf 1812127763) (lf 1026906483658653724) (lf 1812127763) (lf 1812127763)) (node (lf 16711688377) (lf 1035951072483262560) (lf 16711688377) (lf 16711688377)) (node (lf 761885) (lf 138004683096174) (lf 761885) (lf 761885)) (lf 3318163)) (node (node (lf 12416458889) (lf 9150666010240467468316) (lf 12416458889) (lf 12416458889)) (node (lf 44535120437257) (lf 9150666041026793046100) (lf 44535120437257) (lf 44535120437257)) (node (lf 1035953273856082082) (lf 936849887495585812) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3547567)) (node (node (lf 15101075617) (lf 100067101720620) (lf 15101075617) (lf 15101075617)) (node (lf 16040845519) (lf 1130514566271811592) (lf 16040845519) (lf 16040845519)) (node (lf 925805) (lf 127555698245674) (lf 925805) (lf 925805)) (lf 3408249))) (node (node (node (lf 1663115) (lf 954873077803057163) (lf 1663115) (lf 1663115)) (node (lf 16040452263) (lf 1008926175513018458) (lf 16040452263) (lf 16040452263)) (node (lf 123709622509781) (lf 1130517866820010022) (lf 123709622509781) (lf 123709622509781)) (lf 7986798679)) (node (node (lf 10182981046450943836164) (lf 963870386285101084) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 140750441873568) (lf 9150539933640156676168) (lf 140750441873568) (lf 140750441873568)) (node (lf 123710025162959) (lf 127555697967112) (lf 123710025162959) (lf 123710025162959)) (lf 3244303)) (node (node (lf 120407194820755) (lf 136351656640552) (lf 120407194820755) (lf 120407194820755)) (node (lf 128107132035269) (lf 9150621006130030886998) (lf 128107132035269) (lf 128107132035269)) (node (lf 1612353545167495266) (lf 7453250302382673575962) (lf 1612353545167495266) (lf 1612353545167495266)) (lf 3473749)) (node (node (lf 55528357437477) (lf 8265042159511796252716) (lf 55528357437477) (lf 55528357437477)) (node (lf 1008921229322158224) (lf 1130514566540247052) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7449960527) (lf 972885284000301124) (lf 7449960527) (lf 7449960527)) (lf 3408255)))) (node (node (node (node (lf 1204363) (lf 100067101212683) (lf 1204363) (lf 1204363)) (node (lf 126456052375714) (lf 9150566939844758159404) (lf 126456052375714) (lf 126456052375714)) (node (lf 8043744303020015894674) (lf 936831193717538838) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507192074417) (lf 1044953874765119568) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1695903) (lf 1035947767908483083) (lf 1695903) (lf 1695903)) (node (lf 1466419) (lf 963880284305670216) (lf 1466419) (lf 1466419)) (node (lf 9150593986187843240136) (lf 138004279984176) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 893021)) (node (node (lf 1252047976952643590) (lf 8265042150715703230492) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 125907571876035) (lf 1035937872572366920) (lf 125907571876035) (lf 125907571876035)) (node (lf 12986944727638820388896) (lf 828752500785184780) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3211553)) (node (node (lf 990879889489084564) (lf 116555346772008) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5436432397) (lf 8855473106447699329120) (lf 5436432397) (lf 5436432397)) (node (lf 132506789404873) (lf 1044926384021225508) (lf 132506789404873) (lf 132506789404873)) (lf 3440993))) (node (node (node (lf 10000343173) (lf 123157516910603) (lf 10000343173) (lf 10000343173)) (node (lf 94569476931722) (lf 119859653820506) (lf 94569476931722) (lf 94569476931722)) (node (lf 1761367) (lf 999883787524096026) (lf 1761367) (lf 1761367)) (lf 958563)) (node (node (lf 11879456909) (lf 1117019159478976523) (lf 11879456909) (lf 11879456909)) (node (lf 1107986675685277862) (lf 981902379396579414) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9224362949183415074970) (lf 138004280197194) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 17249018081)) (node (node (lf 10805764233) (lf 981870487788011548) (lf 10805764233) (lf 10805764233)) (node (lf 15503909065) (lf 8412724220483030745172) (lf 15503909065) (lf 15503909065)) (node (lf 9445746397715736690848) (lf 1044946173620207628) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3375405)) (node (node (lf 158336117121040) (lf 1117018059967332392) (lf 158336117121040) (lf 158336117121040)) (node (lf 6375989323) (lf 138003608412254) (lf 6375989323) (lf 6375989323)) (node (lf 58830516477995) (lf 909828290939273254) (lf 58830516477995) (lf 58830516477995)) (lf 3285391))) (node (node (node (lf 9740205152083120300038) (lf 119859653066759) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 97318390243469) (lf 1008922876978135124) (lf 97318390243469) (lf 97318390243469)) (node (lf 1777753) (lf 1130496975964553252) (lf 1777753) (lf 1777753)) (lf 1859763)) (node (node (lf 12013707411) (lf 864785696924467228) (lf 12013707411) (lf 12013707411)) (node (lf 499755) (lf 1117018064799334500) (lf 499755) (lf 499755)) (node (lf 15101305045) (lf 8191029983444245594120) (lf 15101305045) (lf 15101305045)) (lf 3211529)) (node (node (lf 828750302433935496) (lf 981879282806915112) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1477229061188648968) (lf 8855419057754612645974) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 13134604253569890156580) (lf 828753600967917590) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3342667)) (node (node (lf 2885984291) (lf 954868685662224428) (lf 2885984291) (lf 2885984291)) (node (lf 7583965257) (lf 1130525561388253192) (lf 7583965257) (lf 7583965257)) (node (lf 892973) (lf 1044946175633473578) (lf 892973) (lf 892973)) (lf 3506553))) (node (node (node (lf 80999653353768227677749252) (lf 1035937872303685643) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1369121227708629008) (lf 1080983769551077466) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 123709622509769) (lf 1130500274902138922) (lf 123709622509769) (lf 123709622509769)) (lf 16577781975)) (node (node (lf 14295408787) (lf 1035927980323160092) (lf 14295408787) (lf 14295408787)) (node (lf 5033730115) (lf 963880278534307912) (lf 5033730115) (lf 5033730115)) (node (lf 1008928926708973774) (lf 1044942874816839688) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3178773)) (node (node (lf 981870491076804746) (lf 119859653066792) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 128107132035209) (lf 8412724223781565628506) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108608643239) (lf 972878684917268506) (lf 128108608643239) (lf 128108608643239)) (lf 3424599)) (node (node (lf 15369281699) (lf 8043735273822407524396) (lf 15369281699) (lf 15369281699)) (node (lf 1080987069898621072) (lf 1130525561656688652) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 132507192058031) (lf 999910180299456586) (lf 132507192058031) (lf 132507192058031)) (lf 12214951943))))) (node (node (node (node (node (lf 155653) (lf 1008892087766876188) (lf 155653) (lf 155653)) (node (lf 1026915284114751620) (lf 8855392013067104190508) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5839151171) (lf 1130500273425743892) (lf 5839151171) (lf 5839151171)) (node (lf 1080995317645164718) (lf 999917876880851032) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 774704907479523466) (lf 1008922874092453972) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 132503030849709) (lf 1080987068085960800) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711885015) (lf 1130525563669954602) (lf 16711885015) (lf 16711885015)) (lf 206716307161204)) (node (node (lf 14295474325) (lf 963875883843239964) (lf 14295474325) (lf 14295474325)) (node (lf 1663171) (lf 981894677043822664) (lf 1663171) (lf 1663171)) (node (lf 1004422578034032798) (lf 1044953869933281288) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3211543)) (node (node (lf 15944730714125) (lf 954873077803057192) (lf 15944730714125) (lf 15944730714125)) (node (lf 7181295691) (lf 8855464095949909688410) (lf 7181295691) (lf 7181295691)) (node (lf 16040911075) (lf 7969930273233320935450) (lf 16040911075) (lf 16040911075)) (lf 3359067))) (node (node (node (lf 1597603) (lf 94567328989228) (lf 1597603) (lf 1597603)) (node (lf 26940786663433) (lf 1026915280154820652) (lf 26940786663433) (lf 26940786663433)) (node (lf 102762974726246480931749908) (lf 1130534358420930582) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 132507057660081)) (node (node (lf 2214731789) (lf 1117015860944044043) (lf 2214731789) (lf 2214731789)) (node (lf 12282388627) (lf 109964048547912) (lf 12282388627) (lf 12282388627)) (node (lf 52232909840411) (lf 138003608961118) (lf 52232909840411) (lf 52232909840411)) (lf 2056429)) (node (node (lf 12282224791) (lf 8265096193911231774748) (lf 12282224791) (lf 12282224791)) (node (lf 125908377182341) (lf 8265105231896812109908) (lf 125908377182341) (lf 125908377182341)) (node (lf 141302345490641) (lf 7969759128750899150860) (lf 141302345490641) (lf 141302345490641)) (lf 3195173)) (node (node (lf 10805829783) (lf 1080981565829988392) (lf 10805829783) (lf 10805829783)) (node (lf 7315431437) (lf 9150621013826612281444) (lf 7315431437) (lf 7315431437)) (node (lf 136905372803273) (lf 828759099465662500) (lf 136905372803273) (lf 136905372803273)) (lf 3424613))) (node (node (node (lf 13221601413) (lf 126456052146278) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 131954281726064) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564384979) (lf 1130494776672829472) (lf 14564384979) (lf 14564384979)) (lf 811059)) (node (node (lf 11879587985) (lf 136348770959466) (lf 11879587985) (lf 11879587985)) (node (lf 12953526455) (lf 1008926176184107098) (lf 12953526455) (lf 12953526455)) (node (lf 761947) (lf 1071971068376105040) (lf 761947) (lf 761947)) (lf 1157561459784024256)) (node (node (lf 14564139159) (lf 8855446047466539712540) (lf 14564139159) (lf 14564139159)) (node (lf 117661570236610) (lf 1026937270387376212) (lf 117661570236610) (lf 117661570236610)) (node (lf 6778806307) (lf 7674521155976508391444) (lf 6778806307) (lf 6778806307)) (lf 3244337)) (node (node (lf 123708011454623) (lf 105565331488812) (lf 123708011454623) (lf 123708011454623)) (node (lf 14966989007) (lf 1130491476527284232) (lf 14966989007) (lf 14966989007)) (node (lf 13355938164155175485482) (lf 1071957877524906022) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3441009))) (node (node (node (lf 106507) (lf 126456722931723) (lf 106507) (lf 106507)) (node (lf 1062944631225090188) (lf 981902378725490774) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 66526963769431) (lf 1130525563267301412) (lf 66526963769431) (lf 66526963769431)) (lf 958549)) (node (node (lf 12013756563) (lf 8486276978811053899804) (lf 12013756563) (lf 12013756563)) (node (lf 1414163271698956314) (lf 136352327729258) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 53332690034775) (lf 1044926382142177288) (lf 53332690034775) (lf 53332690034775)) (lf 3178765)) (node (node (lf 972878685320413320) (lf 1080958476085461032) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 14564335817) (lf 9150593984532266614870) (lf 14564335817) (lf 14564335817)) (node (lf 128108474179749) (lf 8191327228716233981974) (lf 128108474179749) (lf 128108474179749)) (lf 3490125)) (node (node (lf 15235063971) (lf 1035933478955040812) (lf 15235063971) (lf 15235063971)) (node (lf 123709085573321) (lf 1130491476795719692) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856929895) (lf 972878686393663536) (lf 62129856929895) (lf 62129856929895)) (lf 3416479)))) (node (node (node (node (lf 286739) (lf 94567328481320) (lf 286739) (lf 286739)) (node (lf 10847144904496058220550) (lf 8855401020266358947884) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14295916739) (lf 1130488178931875862) (lf 14295916739) (lf 14295916739)) (node (lf 62129856716849) (lf 130857454469230) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1302673) (lf 1008923973604081750) (lf 1302673) (lf 1302673)) (node (lf 132503030833297) (lf 1117018064128245860) (lf 132503030833297) (lf 132503030833297)) (node (lf 136903762026697) (lf 138001058758704) (lf 136903762026697) (lf 136903762026697)) (lf 1153058410315186392)) (node (node (lf 10537312389) (lf 1035933477881298972) (lf 10537312389) (lf 10537312389)) (node (lf 15235375299) (lf 8486511190180933402696) (lf 15235375299) (lf 15235375299)) (node (lf 53332690018385) (lf 5682272791614206427148) (lf 53332690018385) (lf 53332690018385)) (lf 3162395)) (node (node (lf 85837127663781805736230924) (lf 1035937872303685672) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 99740291233317385788735498) (lf 1117012562409242714) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911015) (lf 7674593220167616217120) (lf 16040911015) (lf 16040911015)) (lf 3490139))) (node (node (node (lf 1409359877) (lf 12886392843) (lf 1409359877) (lf 1409359877)) (node (lf 1333091880732491784) (lf 9150620983040286703660) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 119311307415701) (lf 1130496975293464602) (lf 119311307415701) (lf 119311307415701)) (lf 141303419117745)) (node (node (lf 3288473609) (lf 125353654567012) (lf 3288473609) (lf 3288473609)) (node (lf 12349489316) (lf 981901279884951636) (lf 12349489316) (lf 12349489316)) (node (lf 12765570287955624935450) (lf 138004682702958) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 1941725)) (node (node (lf 118209782145171) (lf 8855392004271011168284) (lf 118209782145171) (lf 118209782145171)) (node (lf 8412670170696942895236) (lf 8855401042256591503444) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123709890896033) (lf 909828289194442764) (lf 123709890896033) (lf 123709890896033)) (lf 3260711)) (node (node (lf 14966579351) (lf 1080983764853276712) (lf 14966579351) (lf 14966579351)) (node (lf 12249124504285802479628) (lf 1117019159479009382) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 1117024664621465800) (lf 8781623046772594769956) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3424615))) (node (node (node (lf 73735) (lf 136351656796280) (lf 73735) (lf 73735)) (node (lf 90673421238059478307651596) (lf 981894682144096328) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14564384919) (lf 936836691275677728) (lf 14564384919) (lf 14564384919)) (lf 2023651)) (node (node (lf 1204243) (lf 954848888546983964) (lf 1204243) (lf 1204243)) (node (lf 136902151184567) (lf 1080983770222166106) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510321693) (lf 138004280361054) (lf 6510321693) (lf 6510321693)) (lf 3227907)) (node (node (lf 12416360585) (lf 9150611967044938924060) (lf 12416360585) (lf 12416360585)) (node (lf 126458200178882) (lf 9150621005030519259220) (lf 126458200178882) (lf 126458200178882)) (node (lf 15369789603) (lf 828750302298767380) (lf 15369789603) (lf 15369789603)) (lf 3506491)) (node (node (lf 123708011454621) (lf 981884785868357676) (lf 123708011454621) (lf 123708011454621)) (node (lf 16040714443) (lf 1130500272620437512) (lf 16040714443) (lf 16040714443)) (node (lf 893035) (lf 936849888971980842) (lf 893035) (lf 893035)) (lf 3391859))) (node (node (node (lf 1155211) (lf 136352327729163) (lf 1155211) (lf 1155211)) (node (lf 16040468655) (lf 117659958853718) (lf 16040468655) (lf 16040468655)) (node (lf 66526426865737) (lf 1130500274633703462) (lf 66526426865737) (lf 66526426865737)) (lf 8121147479)) (node (node (lf 46731190509587) (lf 105565331357724) (lf 46731190509587) (lf 46731190509587)) (node (lf 106115288670369) (lf 8412670170690432434248) (lf 106115288670369) (lf 106115288670369)) (node (lf 6376087639) (lf 1044931879700398088) (lf 6376087639) (lf 6376087639)) (lf 3293453)) (node (node (lf 10404368996933625331722) (lf 119858981978152) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 14564270217) (lf 9150611998930776129622) (lf 14564270217) (lf 14564270217)) (node (lf 1062975421309026468) (lf 8781370839695903424538) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3375445)) (node (node (lf 12013887651) (lf 7822320301741961707564) (lf 12013887651) (lf 12013887651)) (node (lf 132505178546321) (lf 792710508083281932) (lf 132505178546321) (lf 132505178546321)) (node (lf 7584211023) (lf 1071984266475061296) (lf 7584211023) (lf 7584211023)) (lf 3539325)))) (node (node (node (node (lf 1204357) (lf 131950724382760) (lf 1204357) (lf 1204357)) (node (lf 127005875364007) (lf 8486484153190006341676) (lf 127005875364007) (lf 127005875364007)) (node (lf 14430134419) (lf 1130496975025029142) (lf 14430134419) (lf 14430134419)) (node (lf 1657386792527724592) (lf 7969930299621600002122) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 1433739) (lf 1117010363385823243) (lf 1433739) (lf 1433739)) (node (lf 1080961229026328720) (lf 136351656640618) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 15101272265) (lf 1130522265537675312) (lf 15101272265) (lf 15101272265)) (lf 1153058409375531192)) (node (node (lf 152833659912198) (lf 7822320292945868685340) (lf 152833659912198) (lf 152833659912198)) (node (lf 55531042054213) (lf 1026930673317609544) (lf 55531042054213) (lf 55531042054213)) (node (lf 12986944728738600517712) (lf 7969687071156861091852) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3490077)) (node (node (lf 88521223348365) (lf 963886874261880872) (lf 88521223348365) (lf 88521223348365)) (node (lf 981897982089117834) (lf 8855464099248444571744) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136904835916005) (lf 1071957877122252832) (lf 136904835916005) (lf 136904835916005)) (lf 3318163))) (node (node (node (lf 2483134469) (lf 117659959124054) (lf 2483134469) (lf 2483134469)) (node (lf 10994736873683535806474) (lf 109964049170504) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 972894631594852500) (lf 1130514567479771162) (lf 972894631594852500) (lf 972894631594852500)) (lf 9445818464107209818288)) (node (node (lf 5436219409) (lf 126450951569419) (lf 5436219409) (lf 5436219409)) (node (lf 12349374612) (lf 116561118314580) (lf 12349374612) (lf 12349374612)) (node (lf 9224371956933029675210) (lf 1130517869235929162) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 909407)) (node (node (lf 10134659209) (lf 963856089278496796) (lf 10134659209) (lf 10134659209)) (node (lf 15503794371) (lf 981901274113589332) (lf 15503794371) (lf 15503794371)) (node (lf 8302034753247350751392) (lf 1071957875780075532) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3195179)) (node (node (lf 158331889221648) (lf 1117015860944044072) (lf 158331889221648) (lf 158331889221648)) (node (lf 5436465227) (lf 137999447662624) (lf 5436465227) (lf 5436465227)) (node (lf 59930564976683) (lf 828759099599880230) (lf 59930564976683) (lf 59930564976683)) (lf 3441003))) (node (node (node (lf 9740061023700435124228) (lf 116561118134279) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 97318390292621) (lf 1080973873946427464) (lf 97318390292621) (lf 97318390292621)) (node (lf 14967038103) (lf 138004279853088) (lf 14967038103) (lf 14967038103)) (lf 2056403)) (node (node (lf 3422740499) (lf 1080949679992406044) (lf 3422740499) (lf 3422740499)) (node (lf 2039993) (lf 123158188081248) (lf 2039993) (lf 2039993)) (node (lf 15101305051) (lf 7231754255613330292744) (lf 15101305051) (lf 15101305051)) (lf 3482023)) (node (node (lf 14563942537) (lf 105564659351592) (lf 14563942537) (lf 14563942537)) (node (lf 48933166948361) (lf 8265123247394833252438) (lf 48933166948361) (lf 48933166948361)) (node (lf 1876069) (lf 972878684514615316) (lf 1876069) (lf 1876069)) (lf 3408201)) (node (node (lf 8265006124671624773776) (lf 1080963977670688812) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1712209) (lf 1130517864806744072) (lf 1712209) (lf 1712209)) (node (lf 7584194605) (lf 1071957877793341482) (lf 7584194605) (lf 7584194605)) (lf 3424633))) (node (node (node (lf 1155085) (lf 963880277192015879) (lf 1155085) (lf 1155085)) (node (lf 1071953480082866342) (lf 1026940574022533210) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 119311441764553) (lf 1130525563401519142) (lf 119311441764553) (lf 119311441764553)) (lf 16712130791)) (node (node (lf 1243039678052057092) (lf 981884784794615836) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 140750441808032) (lf 8043744296414825070664) (lf 140750441808032) (lf 140750441808032)) (node (lf 123710025162911) (lf 1071957875511640072) (lf 123710025162911) (lf 123710025162911)) (lf 3260687)) (node (node (lf 711654513434574986) (lf 109964048269352) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 114912455598217) (lf 1080981565830152278) (lf 114912455598217) (lf 114912455598217)) (node (lf 13208400242012121219110) (lf 1044928582373425178) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3490133)) (node (node (lf 10773096719422698307588) (lf 900814490588217388) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1080978823360086160) (lf 1130517865075179532) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 7449927759) (lf 127556503666756) (lf 7449927759) (lf 7449927759)) (lf 3441023)))) (node (node (node (node (lf 1335435) (lf 100067101990956) (lf 1335435) (lf 1335435)) (node (lf 126456052433063) (lf 8486511174787770613804) (lf 126456052433063) (lf 126456052433063)) (node (lf 1744981) (lf 1130517865746268182) (lf 1744981) (lf 1744981)) (node (lf 141303419363505) (lf 8781650092559614853200) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1695919) (lf 1117012562409111559) (lf 1695919) (lf 1695919)) (node (lf 1499315) (lf 981894682815184968) (lf 1499315) (lf 1499315)) (node (lf 1794139) (lf 1130534360165761072) (lf 1794139) (lf 1794139)) (lf 892989)) (node (node (lf 152837887811590) (lf 8412616103305648078876) (lf 152837887811590) (lf 152837887811590)) (node (lf 125908377182403) (lf 8855473093253559795784) (lf 125908377182403) (lf 125908377182403)) (node (lf 123710025212113) (lf 7969732107153134878732) (lf 123710025212113) (lf 123710025212113)) (lf 3244321)) (node (node (lf 990879889489084556) (lf 1080980466318344232) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5033730061) (lf 1080987063388291168) (lf 5033730061) (lf 5033730061)) (node (lf 136904835915977) (lf 828755800930730020) (lf 136904835915977) (lf 136904835915977)) (lf 3490145))) (node (node (node (lf 11074084997) (lf 123157517262944) (lf 11074084997) (lf 11074084997)) (node (lf 95668988559498) (lf 123158188703840) (lf 95668988559498) (lf 95668988559498)) (node (lf 52232775720983) (lf 1130525562596212762) (lf 52232775720983) (lf 52232775720983)) (lf 958515)) (node (node (lf 14026940557) (lf 1117019160754192486) (lf 14026940557) (lf 14026940557)) (node (lf 1107986675685277846) (lf 1008923977160851542) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 9224371956382669815962) (lf 1130534361910591562) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 17249018049)) (node (node (lf 12416458903) (lf 8855419025868775440412) (lf 12416458903) (lf 12416458903)) (node (lf 14430101699) (lf 8486511196778003169364) (lf 14430101699) (lf 14430101699)) (node (lf 9445746396616225063072) (lf 7969930265536739541004) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3391789)) (node (node (lf 106113677910173) (lf 1117019159478976552) (lf 106113677910173) (lf 106113677910173)) (node (lf 7449731147) (lf 1130480481410842632) (lf 7449731147) (lf 7449731147)) (node (lf 13355938164705535475786) (lf 936849888703545382) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3309935))) (node (node (node (lf 9731907717) (lf 119859653066763) (lf 9731907717) (lf 9731907717)) (node (lf 130303739076749) (lf 1026937275487649876) (lf 130303739076749) (lf 130303739076749)) (node (lf 53332287348821) (lf 1130500274499485732) (lf 53332287348821) (lf 53332287348821)) (lf 1728691)) (node (node (lf 14161191059) (lf 7822194192156302082076) (lf 14161191059) (lf 14161191059)) (node (lf 499739) (lf 126456722964582) (lf 499739) (lf 499739)) (node (lf 15101304989) (lf 8191047997842755108872) (lf 15101304989) (lf 15101304989)) (lf 3227913)) (node (node (lf 972865490509791368) (lf 1008900880973791272) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 14027399365) (lf 9150566962934502342742) (lf 14027399365) (lf 14027399365)) (node (lf 107598678076771388835266596) (lf 1044928582104989718) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375437)) (node (node (lf 2886000675) (lf 963875884916981804) (lf 2886000675) (lf 2886000675)) (node (lf 7584096337) (lf 138004279656456) (lf 7584096337) (lf 7584096337)) (node (lf 16175177957) (lf 8191291210914331230250) (lf 16175177957) (lf 16175177957)) (lf 3187075))) (node (node (node (lf 95118293049477) (lf 963886877818667092) (lf 95118293049477) (lf 95118293049477)) (node (lf 11216124826914660876304) (lf 1117012566570106970) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 136904298930391) (lf 138001058709546) (lf 136904298930391) (lf 136904298930391)) (lf 16577781943)) (node (node (lf 10537312403) (lf 100066027978780) (lf 10537312403) (lf 10537312403)) (node (lf 1614019) (lf 8855401035659521736776) (lf 1614019) (lf 1614019)) (node (lf 8265145767599913156766) (lf 7674755336560062316552) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3195157)) (node (node (lf 981871590588432522) (lf 125357211287592) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 128107668906121) (lf 1008926170412744794) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040927463) (lf 999900282681540634) (lf 16040927463) (lf 16040927463)) (lf 3490135)) (node (node (lf 11611185285) (lf 8265096202707324796972) (lf 11611185285) (lf 11611185285)) (node (lf 1728595) (lf 1130534357749841932) (lf 1728595) (lf 1728595)) (node (lf 131957436235982) (lf 127556906319946) (lf 131957436235982) (lf 131957436235982)) (lf 100066028249116))))) (node (node (node (node (node (lf 286725) (lf 1035913683047514123) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 9150539918246993887276) (lf 1368103) (lf 1368103)) (node (lf 5839151123) (lf 1130514567077117972) (lf 5839151123) (lf 5839151123)) (node (lf 131407076245678) (lf 127557845844056) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 774704907278172292) (lf 1035944469373550603) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 132504104607919) (lf 1117015865104990304) (lf 132504104607919) (lf 132504104607919)) (node (lf 123709622493385) (lf 138004279935018) (lf 123709622493385) (lf 123709622493385)) (lf 206716307144792)) (node (node (lf 1220741) (lf 981890282352754716) (lf 1220741) (lf 1220741)) (node (lf 1728707) (lf 8855419050058031251528) (lf 1728707) (lf 1728707)) (node (lf 1843297) (lf 8781623031379431981064) (lf 1843297) (lf 1843297)) (lf 3227927)) (node (node (lf 18143888187405) (lf 963880277192015912) (lf 18143888187405) (lf 18143888187405)) (node (lf 6107521091) (lf 9150612001129799385178) (lf 6107521091) (lf 6107521091)) (node (lf 15504007335) (lf 8191291202118238208026) (lf 15504007335) (lf 15504007335)) (lf 3391835))) (node (node (node (lf 873787397950750852) (lf 1080958476085461003) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 26940786647049) (lf 8855464070661142249516) (lf 26940786647049) (lf 26940786647049)) (node (lf 102762974726248130400518164) (lf 1130491477735243802) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 141303419314385)) (node (node (lf 3288473613) (lf 1117015862219309152) (lf 3288473613) (lf 3288473613)) (node (lf 12416606373) (lf 1080973874617516104) (lf 12416606373) (lf 12416606373)) (node (lf 50033349713947) (lf 15570763893) (lf 50033349713947) (lf 50033349713947)) (lf 2056413)) (node (node (lf 14429708439) (lf 8412670146501176623132) (lf 14429708439) (lf 14429708439)) (node (lf 1026937276696404162) (lf 8412679184486756958292) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 123710025113761) (lf 1044928581433901068) (lf 123710025113761) (lf 123710025113761)) (lf 3162407)) (node (node (lf 14966595743) (lf 1117010363385823272) (lf 14966595743) (lf 14966595743)) (node (lf 12249124504285802479684) (lf 1080989262411546724) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 1117024664621465828) (lf 1044931881579446308) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3457381))) (node (node (node (lf 11074183301) (lf 12214952042) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 136352328237176) (lf 26941055082509) (lf 26941055082509)) (node (lf 14967054551) (lf 1130496975696117792) (lf 14967054551) (lf 14967054551)) (lf 679987)) (node (node (lf 14027071633) (lf 1117024657037197323) (lf 14027071633) (lf 14027071633)) (node (lf 1515703) (lf 1026940574693621850) (lf 1515703) (lf 1515703)) (node (lf 6241869853) (lf 1130534362313244752) (lf 6241869853) (lf 6241869853)) (lf 3162371)) (node (node (lf 10805747849) (lf 9150593952646429409308) (lf 10805747849) (lf 10805747849)) (node (lf 126457663258818) (lf 8855464092651374805076) (lf 126457663258818) (lf 126457663258818)) (node (lf 7181492323) (lf 828747003763834900) (lf 7181492323) (lf 7181492323)) (lf 3309873)) (node (node (lf 10805813393) (lf 900819992575541292) (lf 10805813393) (lf 10805813393)) (node (lf 16040730831) (lf 1130493675550572552) (lf 16040730831) (lf 16040730831)) (node (lf 1941613) (lf 1071984265803972646) (lf 1941613) (lf 1941613)) (lf 3457393))) (node (node (node (lf 221195) (lf 12885770247) (lf 221195) (lf 221195)) (node (lf 1062946280693858444) (lf 1008923976489762902) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 66526426882121) (lf 138004279885860) (lf 66526426882121) (lf 66526426882121)) (lf 2023543)) (node (node (lf 14161240211) (lf 774704904928591900) (lf 14161240211) (lf 14161240211)) (node (lf 499757) (lf 1117024661869101168) (lf 499757) (lf 499757)) (node (lf 6510338139) (lf 7969759126551875895304) (lf 6510338139) (lf 6510338139)) (lf 3195149)) (node (node (lf 1269787) (lf 1116987273641295912) (lf 1269787) (lf 1269787)) (node (lf 15638077641) (lf 8486529212276024311894) (lf 15638077641) (lf 15638077641)) (node (lf 1062977070778040516) (lf 8781623039076013375510) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3178833)) (node (node (lf 11476983971) (lf 105564659859500) (lf 11476983971) (lf 11476983971)) (node (lf 132506252353743) (lf 1130493675819008012) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584211051) (lf 999900284157935664) (lf 7584211051) (lf 7584211051)) (lf 3441021)))) (node (node (node (node (lf 548899) (lf 12885229579) (lf 548899) (lf 548899)) (node (lf 1324114368224616454) (lf 9150548925446248644652) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 14295916691) (lf 1130491477466808342) (lf 14295916691) (lf 14295916691)) (node (lf 1657386792662171728) (lf 7969930296323065118788) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1433745) (lf 1035945568885194763) (lf 1433745) (lf 1433745)) (node (lf 132504104607889) (lf 126456051875942) (lf 132504104607889) (lf 132504104607889)) (node (lf 14564368585) (lf 1130514568956166192) (lf 14564368585) (lf 14564368585)) (lf 1153058410315186360)) (node (node (lf 14295474325) (lf 105563586117660) (lf 14295474325) (lf 14295474325)) (node (lf 1613893) (lf 1008916274808094792) (lf 1613893) (lf 1613893)) (node (lf 53332690018337) (lf 7674521151578461880332) (lf 53332690018337) (lf 53332690018337)) (lf 3195163)) (node (node (lf 88521223397525) (lf 109958276907048) (lf 88521223397525) (lf 88521223397525)) (node (lf 981897982089117834) (lf 9150666044325327929434) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577781927) (lf 828759099197227040) (lf 16577781927) (lf 16577781927)) (lf 3539291))) (node (node (node (lf 2483101701) (lf 12886392971) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 1080958476085968940) (lf 1400875) (lf 1400875)) (node (lf 121510330671253) (lf 1130500273828397082) (lf 121510330671253) (lf 121510330671253)) (lf 9445818464107210014928)) (node (node (lf 5435957257) (lf 1080989262411497483) (lf 5435957257) (lf 5435957257)) (node (lf 12349489300) (lf 1008922877649223764) (lf 12349489300) (lf 12349489300)) (node (lf 12765561280206010400794) (lf 1130514570298343492) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 140754267504860)) (node (node (lf 118209782210711) (lf 9150539909450900865052) (lf 118209782210711) (lf 118209782210711)) (node (lf 1026937276495052932) (lf 9150548947436481200212) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 141302345441489) (lf 936849886958714892) (lf 141302345441489) (lf 141302345441489)) (lf 3309863)) (node (node (lf 999887088878043286) (lf 1117012562409111592) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 12249124504285399777292) (lf 9150666050922397696102) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 1117024664621449416) (lf 1071984265669754916) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3457383))) (node (node (node (lf 188423) (lf 109964048269319) (lf 188423) (lf 188423)) (node (lf 90673421238057828838834188) (lf 1008916279908368456) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14967038163) (lf 1130517866417356832) (lf 14967038163) (lf 14967038163)) (lf 2023635)) (node (node (lf 1543675923) (lf 981870486713860124) (lf 1543675923) (lf 1543675923)) (node (lf 16711622839) (lf 1117012567241195610) (lf 16711622839) (lf 16711622839)) (node (lf 761941) (lf 1071978764957499486) (lf 761941) (lf 761941)) (lf 3260675)) (node (node (lf 14563844233) (lf 9150620974244193681436) (lf 14563844233) (lf 14563844233)) (node (lf 1646665) (lf 1080980466318524500) (lf 1646665) (lf 1646665)) (node (lf 15504007363) (lf 828753600833699860) (lf 15504007363) (lf 15504007363)) (lf 3522875)) (node (node (lf 12953329809) (lf 1008906383632629804) (lf 12953329809) (lf 12953329809)) (node (lf 1827023) (lf 138001058430984) (lf 1827023) (lf 1827023)) (node (lf 7315742765) (lf 972878685991010346) (lf 7315742765) (lf 7315742765)) (lf 3252619))) (node (node (node (lf 1269899) (lf 136352327884920) (lf 1269899) (lf 1269899)) (node (lf 11745452199) (lf 1080981570527821910) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769417) (lf 138001058676774) (lf 66526963769417) (lf 66526963769417)) (lf 974951)) (node (node (lf 46731190509573) (lf 900819991501799452) (lf 46731190509573) (lf 46731190509573)) (node (lf 106115221553312) (lf 954873079279550536) (lf 106115221553312) (lf 106115221553312)) (node (lf 12913153249393756520526) (lf 936849886690279432) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3162383)) (node (node (lf 120407194837147) (lf 125356540198952) (lf 120407194837147) (lf 120407194837147)) (node (lf 15638012041) (lf 1035945569153761366) (lf 15638012041) (lf 15638012041)) (node (lf 1062977070777794724) (lf 828753601236353050) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3391829)) (node (node (lf 15235113123) (lf 7896107278036934131756) (lf 15235113123) (lf 15235113123)) (node (lf 132506252353681) (lf 1130500272888872972) (lf 132506252353681) (lf 132506252353681)) (node (lf 7449960551) (lf 909834889216999492) (lf 7449960551) (lf 7449960551)) (lf 3359103)))) (node (node (node (node (lf 1335429) (lf 136347495235595) (lf 1335429) (lf 1335429)) (node (lf 100067236438178) (lf 981879283881033772) (lf 100067236438178) (lf 100067236438178)) (node (lf 14698569923) (lf 1130500273559961622) (lf 14698569923) (lf 14698569923)) (node (lf 132507192107185) (lf 8191291228506517274698) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1695883) (lf 1117010364661170262) (lf 1695883) (lf 1695883)) (node (lf 1080969475564880016) (lf 1117024661198012528) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 16711950553) (lf 999895882152001584) (lf 16711950553) (lf 16711950553)) (lf 2056411)) (node (node (lf 1252047976952643590) (lf 7896107269240841109532) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 6778691653) (lf 8855464086054305038408) (lf 6778691653) (lf 6778691653)) (node (lf 12986944728738600517664) (lf 8781343810401557757964) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3522845)) (node (node (lf 121506572181645) (lf 1008922871206674472) (lf 121506572181645) (lf 121506572181645)) (node (lf 5436432453) (lf 9150612004428334268512) (lf 5436432453) (lf 5436432453)) (node (lf 128108608659657) (lf 8191327234213792120864) (lf 128108608659657) (lf 128108608659657)) (lf 3342687))) (node (node (node (lf 4630683653) (lf 119858981978119) (lf 4630683653) (lf 4630683653)) (node (lf 783720904639398026) (lf 116561118937172) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 990909030104334484) (lf 936833392740794394) (lf 990909030104334484) (lf 990909030104334484)) (lf 9445818464106941382832)) (node (node (lf 9731940489) (lf 126453166194790) (lf 9731940489) (lf 9731940489)) (node (lf 135802102669479) (lf 1080980471687282772) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675162) (lf 1130522267282505802) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 210014640652382)) (node (node (lf 12416376981) (lf 8265123215508996046876) (lf 12416376981) (lf 12416376981)) (node (lf 14430101705) (lf 8855419056655101018196) (lf 14430101705) (lf 14430101705)) (node (lf 9445746397716005191840) (lf 7969876222341210996748) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3260715)) (node (node (lf 1297089471455658000) (lf 1035953265466703912) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 6376005711) (lf 138000118751274) (lf 6376005711) (lf 6376005711)) (node (lf 61030076801099) (lf 1044931881713664038) (lf 61030076801099) (lf 61030076801099)) (lf 3457387))) (node (node (node (lf 9740205138888510980100) (lf 116561118134283) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 95119232770189) (lf 1117002670965456968) (lf 95119232770189) (lf 95119232770189)) (node (lf 16577650839) (lf 1130534359092019232) (lf 16577650839) (lf 16577650839)) (lf 2056371)) (node (node (lf 10134659219) (lf 1116978477548240924) (lf 10134659219) (lf 10134659219)) (node (lf 16711688377) (lf 1117015865776078944) (lf 16711688377) (lf 16711688377)) (node (lf 14832853205) (lf 7453115184498247565320) (lf 14832853205) (lf 14832853205)) (lf 3514795)) (node (node (lf 14564139169) (lf 954857684640038952) (lf 14564139169) (lf 14564139169)) (node (lf 48933703852041) (lf 8412697199984778100822) (lf 48933703852041) (lf 48933703852041)) (node (lf 13134604257418382426180) (lf 7674539171474529533974) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3457353)) (node (node (lf 1335331) (lf 1116992774689718316) (lf 1335331) (lf 1335331)) (node (lf 53331750412361) (lf 1130522262853320712) (lf 53331750412361) (lf 53331750412361)) (node (lf 893029) (lf 7969876238833885413418) (lf 893029) (lf 893029)) (lf 3449251))) (node (node (node (lf 1946263557) (lf 1008916274136809479) (lf 1946263557) (lf 1946263557)) (node (lf 1450033) (lf 1035947773277290586) (lf 1450033) (lf 1450033)) (node (lf 136903762043093) (lf 138004279902246) (lf 136903762043093) (lf 136903762043093)) (lf 16712130775)) (node (node (lf 1243039678521843716) (lf 1008906382558887964) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 1153027619828400288) (lf 8265105225299742343240) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 122610245099727) (lf 7453367386077380771848) (lf 122610245099727) (lf 122610245099727)) (lf 3293455)) (node (node (lf 8043492070650799079562) (lf 116561118134312) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 128106595131529) (lf 1117010363385987158) (lf 128106595131529) (lf 128106595131529)) (node (lf 1612353544697692198) (lf 909828290133966874) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3359063)) (node (node (lf 11611185315) (lf 9150485875051465343020) (lf 11611185315) (lf 11611185315)) (node (lf 1080987069898670224) (lf 1130522263121756172) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 13503521126143666995278) (lf 1071964475802632260) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3473791)))) (node (node (node (node (lf 1597579) (lf 105564659351563) (lf 1597579) (lf 1597579)) (node (lf 1035927981531652258) (lf 1008900881645305900) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 48933972254741) (lf 1130522263792844822) (lf 48933972254741) (lf 48933972254741)) (lf 132507191877809)) (node (node (lf 927837191354318986) (lf 1117012562409111563) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1466531) (lf 1008916280579457096) (lf 1466531) (lf 1466531)) (node (lf 52233044189259) (lf 138002266783818) (lf 52233044189259) (lf 52233044189259)) (lf 761917)) (node (node (lf 1252047976952643590) (lf 900805694495195164) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 125908377215173) (lf 1080973869248757832) (lf 125908377215173) (lf 125908377215173)) (node (lf 123710025212065) (lf 1044925282898968588) (lf 123710025212065) (lf 123710025212065)) (lf 3277089)) (node (node (lf 990878240020267148) (lf 1117009263874179112) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 7315529797) (lf 1117015860944126048) (lf 7315529797) (lf 7315529797)) (node (lf 136905372803301) (lf 7969759141945038684196) (lf 136905372803301) (lf 136905372803301)) (lf 3514795))) (node (node (node (lf 13221568645) (lf 125356540198923) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 125357211959396) (lf 1417261) (lf 1417261)) (node (lf 12618104422856315822162) (lf 138004279803930) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 974947)) (node (node (lf 10805715081) (lf 131948912394251) (lf 10805715081) (lf 10805715081)) (node (lf 9076626847213796245654) (lf 1026938375670366294) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810525) (lf 999913474338046032) (lf 1810525) (lf 1810525)) (lf 17248952545)) (node (node (lf 14563942551) (lf 9150566931048665137180) (lf 14563942551) (lf 14563942551)) (node (lf 15503843523) (lf 1008922871877861460) (lf 15503843523) (lf 15503843523)) (node (lf 1859683) (lf 8191291194421656813580) (lf 1859683) (lf 1859683)) (lf 3457325)) (node (node (lf 123705863954589) (lf 131948912394280) (lf 123705863954589) (lf 123705863954589)) (node (lf 7449862223) (lf 1130484879457419272) (lf 7449862223) (lf 7449862223)) (node (lf 13355938164705535475754) (lf 972878685722574886) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3342703))) (node (node (node (lf 13490069641) (lf 123158187999239) (lf 13490069641) (lf 13490069641)) (node (lf 792728653582860428) (lf 1035944474742407252) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48934106603593) (lf 138001058660388) (lf 48934106603593) (lf 48934106603593)) (lf 1126035161941164210)) (node (node (lf 10403111059) (lf 8043555121041219354652) (lf 10403111059) (lf 10403111059)) (node (lf 417835) (lf 1080990367291932774) (lf 417835) (lf 417835)) (node (lf 14832803997) (lf 828752500516749320) (lf 14832803997) (lf 14832803997)) (lf 3260681)) (node (node (lf 972878685320429716) (lf 1026915279751708712) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 14564270277) (lf 8412724221582542372950) (lf 14564270277) (lf 14564270277)) (node (lf 13134604257418382180388) (lf 936849887629803542) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3391821)) (node (node (lf 11208532131) (lf 981890283426496556) (lf 11208532131) (lf 11208532131)) (node (lf 7583965201) (lf 1130534357481406472) (lf 7583965201) (lf 7583965201)) (node (lf 16175177901) (lf 1044957170749915178) (lf 16175177901) (lf 16175177901)) (lf 3219847))) (node (node (node (lf 6346382602072256233604) (lf 981901273039798279) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1369155862660481040) (lf 1026943872557416544) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 15101272279) (lf 1130511270018580522) (lf 15101272279) (lf 15101272279)) (lf 16577650871)) (node (node (lf 117108525670547) (lf 1116992773615976476) (lf 117108525670547) (lf 117108525670547)) (node (lf 13624713411) (lf 9150548940839411433544) (lf 13624713411) (lf 13624713411)) (node (lf 1008928926708973726) (lf 7969903241739952013320) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3227925)) (node (node (lf 1286173) (lf 12885770280) (lf 1286173) (lf 1286173)) (node (lf 8560262142083443753096) (lf 8855446081551400173658) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 131407277777063) (lf 127555698114586) (lf 131407277777063) (lf 131407277777063)) (lf 3178841)) (node (node (lf 15369347237) (lf 8412670155297269645356) (lf 15369347237) (lf 15369347237)) (node (lf 5839167571) (lf 1130491477332590612) (lf 5839167571) (lf 5839167571)) (node (lf 131957436235950) (lf 972891881070067792) (lf 131957436235950) (lf 131957436235950)) (lf 105563585478663))))) (node (node (node (node (node (lf 548869) (lf 1116978477548142603) (lf 548869) (lf 548869)) (node (lf 1324080283297005574) (lf 8043744281021662281772) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 14430150867) (lf 1130517865612050452) (lf 14430150867) (lf 14430150867)) (node (lf 1974385) (lf 1071975470918910040) (lf 1974385) (lf 1974385))) (node (node (lf 1216014781417340934) (lf 1117009263874179083) (lf 1216014781417340934) (lf 1216014781417340934)) (node (lf 106114751766673) (lf 125356540248164) (lf 106114751766673) (lf 106114751766673)) (node (lf 136904298930389) (lf 1130534359763107882) (lf 136904298930389) (lf 136904298930389)) (lf 141303956185305)) (node (node (lf 14295408773) (lf 1008911880117026844) (lf 14295408773) (lf 14295408773)) (node (lf 1859779) (lf 9150566955237920948296) (lf 1859779) (lf 1859779)) (node (lf 53332690051161) (lf 1071984263790706696) (lf 53332690051161) (lf 53332690051161)) (lf 3277079)) (node (node (lf 85837127663781805736280076) (lf 1008916274136809512) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7181393995) (lf 8855473103149164445786) (lf 7181393995) (lf 7181393995)) (node (lf 16577847527) (lf 8191327230915257237530) (lf 16577847527) (lf 16577847527)) (lf 3440987))) (node (node (node (lf 1089541) (lf 1116987273641295883) (lf 1089541) (lf 1089541)) (node (lf 1333091880732508196) (lf 9150611975841031946284) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 119311307530437) (lf 1130493676758532122) (lf 119311307530437) (lf 119311307530437)) (lf 141303419314353)) (node (node (lf 5435957261) (lf 1035953265466703883) (lf 5435957261) (lf 5435957261)) (node (lf 12013838485) (lf 1117002671636545608) (lf 12013838485) (lf 12013838485)) (node (lf 12765570287955625001034) (lf 16846225592) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 2105581)) (node (node (lf 14429905047) (lf 8486457122796149047324) (lf 14429905047) (lf 14429905047)) (node (lf 954873085387358340) (lf 8486466160781729382484) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 123709890961617) (lf 1044931879968833548) (lf 123709890961617) (lf 123709890961617)) (lf 3211559)) (node (node (lf 10671579287) (lf 1008926169741606952) (lf 10671579287) (lf 10671579287)) (node (lf 12249052440094292082700) (lf 1117018059967381604) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 1080992019110461640) (lf 127555698196516) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3506533))) (node (node (node (lf 13221666949) (lf 131953610285168) (lf 13221666949) (lf 13221666949)) (node (lf 90673421238059478307651620) (lf 954873084379824200) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 122610110881943) (lf 1130500274231050272) (lf 122610110881943) (lf 122610110881943)) (lf 13651122103079349665842)) (node (node (lf 14027202705) (lf 774704900767809564) (lf 14027202705) (lf 14027202705)) (node (lf 16711622839) (lf 1035947773948379226) (lf 16711622839) (lf 16711622839)) (node (lf 6510321749) (lf 1130525566756962392) (lf 6510321749) (lf 6510321749)) (lf 3187075)) (node (node (lf 12416458901) (lf 1026906484061798428) (lf 12416458901) (lf 12416458901)) (node (lf 126458200129730) (lf 9150611997831264501844) (lf 126458200129730) (lf 126458200129730)) (node (lf 15504023779) (lf 7969687075554907602964) (lf 15504023779) (lf 15504023779)) (lf 3359035)) (node (node (lf 12953329821) (lf 954863188104085548) (lf 12953329821) (lf 12953329821)) (node (lf 1695947) (lf 1130494775062216712) (lf 1695947) (lf 1695947)) (node (lf 7584194667) (lf 828759099868315690) (lf 7584194667) (lf 7584194667)) (lf 3482023))) (node (node (node (lf 352267) (lf 12885770251) (lf 352267) (lf 352267)) (node (lf 11879702699) (lf 1026938374999277654) (lf 11879702699) (lf 11879702699)) (node (lf 53332287332425) (lf 1130534359360454692) (lf 53332287332425) (lf 53332287332425)) (lf 991351)) (node (node (lf 7748434236364146507923) (lf 8855211860285916020764) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 499741) (lf 7896161336625625464904) (lf 499741) (lf 499741)) (node (lf 6510338135) (lf 8781415865796572561416) (lf 6510338135) (lf 6510338135)) (lf 3244301)) (node (node (lf 50029725442067) (lf 12886392872) (lf 50029725442067) (lf 50029725442067)) (node (lf 14027399305) (lf 1026938369899003990) (lf 14027399305) (lf 14027399305)) (node (lf 1062977070778040484) (lf 828750302701420570) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3244369)) (node (node (lf 12013854883) (lf 1080969475228827692) (lf 12013854883) (lf 12013854883)) (node (lf 132506252353737) (lf 1130494775330652172) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856929871) (lf 127555698294832) (lf 62129856929871) (lf 62129856929871)) (lf 3473789)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126450682626059) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1324114368157466630) (lf 8265123224305089069100) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 14698602707) (lf 1130493676490096662) (lf 14698602707) (lf 14698602707)) (node (lf 1657386792662171696) (lf 1044949475913236548) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1695889) (lf 117654858416135) (lf 1695889) (lf 1695889)) (node (lf 864788446912544912) (lf 1117019163639873638) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16711885013) (lf 936845487368699952) (lf 16711885013) (lf 16711885013)) (lf 1153058410315055288)) (node (node (lf 14295408773) (lf 1080969474155085852) (lf 14295408773) (lf 14295408773)) (node (lf 5704851525) (lf 8855446071655795523656) (lf 5704851525) (lf 5704851525)) (node (lf 53332689952801) (lf 6272586616372495335436) (lf 53332689952801) (lf 53332689952801)) (lf 3375389)) (node (node (lf 88521223397517) (lf 1080973869248479272) (lf 88521223397517) (lf 88521223397517)) (node (lf 113263322349706) (lf 8486529217773582450784) (lf 113263322349706) (lf 113263322349706)) (node (lf 9076870068535266394278) (lf 936849888300892192) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3244383))) (node (node (node (lf 4630585349) (lf 109963377729608) (lf 4630585349) (lf 4630585349)) (node (lf 3020251171) (lf 1116987273641803820) (lf 3020251171) (lf 3020251171)) (node (lf 990910679573217476) (lf 138001058578458) (lf 990910679573217476) (lf 990910679573217476)) (lf 9445818464107210014896)) (node (node (lf 3288604689) (lf 1117018059967332363) (lf 3288604689) (lf 3288604689)) (node (lf 101167016476820) (lf 1026937276158738516) (lf 101167016476820) (lf 101167016476820)) (node (lf 12765570287405265141786) (lf 1130522266879852612) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 974959)) (node (node (lf 963870386419851410) (lf 8043744272225569259548) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1026937276696404100) (lf 8265123246295321624660) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 123709622460577) (lf 972878683977744396) (lf 123709622460577) (lf 123709622460577)) (lf 3457321)) (node (node (lf 1318945) (lf 1026943867054456872) (lf 1318945) (lf 1318945)) (node (lf 12249124504285802430476) (lf 1117024657037197418) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 61030211084363) (lf 828755801064947750) (lf 61030211084363) (lf 61030211084363)) (lf 3359083))) (node (node (node (lf 319495) (lf 109964048269323) (lf 319495) (lf 319495)) (node (lf 90673421238059478307602444) (lf 1026930678417883208) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14430134423) (lf 1130522264463933472) (lf 14430134423) (lf 14430134423)) (lf 2023603)) (node (node (lf 1812111379) (lf 1008892084880736284) (lf 1812111379) (lf 1812111379)) (node (lf 1581241) (lf 1026943873228505184) (lf 1581241) (lf 1581241)) (node (lf 6241820701) (lf 1130534363252768862) (lf 6241820701) (lf 6241820701)) (lf 3285391)) (node (node (lf 14564139157) (lf 1116978477548781596) (lf 14564139157) (lf 14564139157)) (node (lf 48933703852101) (lf 1117009263874359380) (lf 48933703852101) (lf 48933703852101)) (node (lf 15504007331) (lf 7969759133148945661972) (lf 15504007331) (lf 15504007331)) (lf 3350935)) (node (node (lf 15100813457) (lf 1026920782142144556) (lf 15100813457) (lf 15100813457)) (node (lf 1958095) (lf 1130511267736879112) (lf 1958095) (lf 1958095)) (node (lf 7584194661) (lf 999900283755282474) (lf 7584194661) (lf 7584194661)) (lf 3375481))) (node (node (node (lf 1400971) (lf 954873077803057159) (lf 1400971) (lf 1400971)) (node (lf 16040452267) (lf 1117010367546851414) (lf 16040452267) (lf 16040452267)) (node (lf 12691900407449987498056) (lf 1130514568285077542) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 974935)) (node (node (lf 1243008891726479364) (lf 954863187030343708) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 140750441873584) (lf 8855392028460266979400) (lf 140750441873584) (lf 140750441873584)) (node (lf 123710025195735) (lf 972878683709308936) (lf 123710025195735) (lf 123710025195735)) (lf 3211535)) (node (node (lf 120407060603027) (lf 131953610063912) (lf 120407060603027) (lf 120407060603027)) (node (lf 119311039013061) (lf 8855473100950141190230) (lf 119311039013061) (lf 119311039013061)) (node (lf 1892455) (lf 828755800259641370) (lf 1892455) (lf 1892455)) (lf 3424597)) (node (node (lf 1351717) (lf 8043681230626878980140) (lf 1351717) (lf 1351717)) (node (lf 1080987069898670280) (lf 101164465954828) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 61030076833871) (lf 936856486981271620) (lf 61030076833871) (lf 61030076833871)) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 136348770959400) (lf 1597573) (lf 1597573)) (node (lf 126455515504802) (lf 8855419034664868462636) (lf 126455515504802) (lf 126455515504802)) (node (lf 14698569875) (lf 1130514567211335702) (lf 14698569875) (lf 14698569875)) (node (lf 132507192074449) (lf 1044957172897398858) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1433759) (lf 1008926172627337306) (lf 1433759) (lf 1433759)) (node (lf 1080969475564863632) (lf 954873085050912840) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16711885001) (lf 1130525564072607792) (lf 16711885001) (lf 16711885001)) (lf 958525)) (node (node (lf 152837887811602) (lf 8043681221830785957916) (lf 152837887811602) (lf 152837887811602)) (node (lf 117111478853827) (lf 9150611991234194735176) (lf 117111478853827) (lf 117111478853827)) (node (lf 12986944728738600452128) (lf 828750301761896460) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3178785)) (node (node (lf 720662262378037388) (lf 1026937269984591912) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 7315529803) (lf 1035951066711900256) (lf 7315529803) (lf 7315529803)) (node (lf 136905372803303) (lf 828753601907441700) (lf 136905372803303) (lf 136905372803303)) (lf 3408225))) (node (node (node (lf 9463472261) (lf 119858982379610) (lf 9463472261) (lf 9463472261)) (node (lf 95669055742090) (lf 117660630564950) (lf 95669055742090) (lf 95669055742090)) (node (lf 990910679573102740) (lf 1130517866014703642) (lf 990910679573102740) (lf 990910679573102740)) (lf 9445818463007429755056)) (node (node (lf 10805715085) (lf 1080990361923141643) (lf 10805715085) (lf 10805715085)) (node (lf 828762948696850582) (lf 1117009268706312276) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 9224371956933029609626) (lf 1130525565817438282) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 17249018097)) (node (node (lf 14563860629) (lf 8412697168098940895260) (lf 14563860629) (lf 14563860629)) (node (lf 15503843529) (lf 9150566961834990714964) (lf 15503843529) (lf 15503843529)) (node (lf 9445746397716005126304) (lf 7969903243938975268876) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3309867)) (node (node (lf 1297089471455658000) (lf 1080989262411497512) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 7449747535) (lf 138000521404464) (lf 7449747535) (lf 7449747535)) (node (lf 61030076604459) (lf 882806693175001126) (lf 61030076604459) (lf 61030076604459)) (lf 3506539))) (node (node (node (lf 79791760605864921497911300) (lf 117660629778443) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130303739125901) (lf 963886880704348244) (lf 130303739125901) (lf 130303739125901)) (node (lf 9076798002144061571222) (lf 1130494776941264932) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1859795)) (node (node (lf 10403094675) (lf 819749700650762268) (lf 10403094675) (lf 10403094675)) (node (lf 499763) (lf 125357211336804) (lf 499763) (lf 499763)) (node (lf 14832853149) (lf 7674476113383164837896) (lf 14832853149) (lf 14832853149)) (lf 3178761)) (node (node (lf 14564139145) (lf 963864884028997672) (lf 14564139145) (lf 14564139145)) (node (lf 1477229061658452036) (lf 981902373625217110) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 13134604257418382426148) (lf 1044919786011836438) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3195211)) (node (node (lf 2617548835) (lf 900825490133680172) (lf 2617548835) (lf 2617548835)) (node (lf 6510223433) (lf 999873891919446024) (lf 6510223433) (lf 6510223433)) (node (lf 7315693613) (lf 7969903260431649685546) (lf 7315693613) (lf 7315693613)) (lf 3473785))) (node (node (node (lf 3020136461) (lf 1026930672914726923) (lf 3020136461) (lf 3020136461)) (node (lf 62125695672361) (lf 119858982109274) (lf 62125695672361) (lf 62125695672361)) (node (lf 14564384981) (lf 1130534359494672422) (lf 14564384981) (lf 14564384981)) (lf 16712130743)) (node (node (lf 1220755) (lf 1026920781068402716) (lf 1220755) (lf 1220755)) (node (lf 1597507) (lf 8412679177889687191624) (lf 1597507) (lf 1597507)) (node (lf 122610245099679) (lf 7674728314962298044424) (lf 122610245099679) (lf 122610245099679)) (lf 3326223)) (node (node (lf 981871590655615114) (lf 117660629778472) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 128107668971721) (lf 9150666042126304673878) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257891) (lf 936849887898239002) (lf 15638257891) (lf 15638257891)) (lf 3408215)) (node (node (lf 125905692565667) (lf 7896161321232462676012) (lf 125905692565667) (lf 125905692565667)) (node (lf 8855446076609906933904) (lf 999876090942701580) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507192058063) (lf 936859785516154954) (lf 132507192058063) (lf 132507192058063)) (lf 3506559)))) (node (node (node (node (lf 1335443) (lf 1035922479140667403) (lf 1335443) (lf 1335443)) (node (lf 26940786663461) (lf 8855446056262632734764) (lf 26940786663461) (lf 26940786663461)) (node (lf 102762974726248130400632900) (lf 1130525562327777302) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 132507057856721)) (node (node (lf 1187857) (lf 1117012563684425818) (lf 1187857) (lf 1187857)) (node (lf 1466515) (lf 1026930679088971848) (lf 1466515) (lf 1466515)) (node (lf 51133398212635) (lf 138002669437008) (lf 51133398212635) (lf 51133398212635)) (lf 1711431637323710524)) (node (node (lf 12282159251) (lf 7896161312436369653788) (lf 12282159251) (lf 12282159251)) (node (lf 117111478853765) (lf 1117002666804592712) (lf 117111478853765) (lf 117111478853765)) (node (lf 123710025179345) (lf 828753600296828940) (lf 123710025179345) (lf 123710025179345)) (lf 3326241)) (node (node (lf 990879889489035404) (lf 1008923970718318632) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 5436383245) (lf 9150666047623862812768) (lf 5436383245) (lf 5436383245)) (node (lf 132506789388489) (lf 1044928583044513828) (lf 132506789388489) (lf 132506789388489)) (lf 3375461))) (node (node (node (lf 10000375941) (lf 125356540518500) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 126456723587174) (lf 26941055131685) (lf 26941055131685)) (node (lf 103367511432038939215151126) (lf 1130534358689366042) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 974931)) (node (node (lf 11879456905) (lf 136347495776263) (lf 11879456905) (lf 11879456905)) (node (lf 1107986675685179542) (lf 117660629942358) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 6510321755) (lf 1130525566220091472) (lf 6510321755) (lf 6510321755)) (lf 17248952513)) (node (node (lf 12416376969) (lf 8412724189696705167388) (lf 12416376969) (lf 12416376969)) (node (lf 15503909059) (lf 8855446078252865290324) (lf 15503909059) (lf 15503909059)) (node (lf 6913040483) (lf 8191327223218675843084) (lf 6913040483) (lf 6913040483)) (lf 3522861)) (node (node (lf 12953329823) (lf 136347495776296) (lf 12953329823) (lf 12953329823)) (node (lf 14027448523) (lf 1130485978969063432) (lf 14027448523) (lf 14027448523)) (node (lf 13355938164705535279146) (lf 999900283486847014) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3375473))) (node (node (node (lf 109960827576452) (lf 123158187999243) (lf 109960827576452) (lf 109960827576452)) (node (lf 1062946280693907620) (lf 1080980471016194132) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 66526426882133) (lf 1130514568150859812) (lf 66526426882133) (lf 66526426882133)) (lf 991349)) (node (node (lf 12013723795) (lf 8264916049926136627228) (lf 12013723795) (lf 12013723795)) (node (lf 417819) (lf 1117019164310962278) (lf 417819) (lf 417819)) (node (lf 1008927827197329564) (lf 1044925282630533128) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3293449)) (node (node (lf 972878684649324680) (lf 1035922479140667432) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 15638012101) (lf 1008923971389489238) (lf 15638012101) (lf 15638012101)) (node (lf 128108474425541) (lf 127555698081814) (lf 128108474425541) (lf 128108474425541)) (lf 3440973)) (node (node (lf 11476967587) (lf 1008911881190768684) (lf 11476967587) (lf 11476967587)) (node (lf 62128917192777) (lf 1130485979237498892) (lf 62128917192777) (lf 62128917192777)) (node (lf 15906676909) (lf 882806693846089776) (lf 15906676909) (lf 15906676909)) (lf 3375485))) (node (node (node (lf 702640716170477700) (lf 1008922871206674439) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1369155862660448272) (lf 1035951071812173920) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 136903762043081) (lf 1130514568553513002) (lf 136903762043081) (lf 136903762043081)) (lf 2039929)) (node (node (lf 14295408787) (lf 900825489059938332) (lf 14295408787) (lf 14295408787)) (node (lf 14161584323) (lf 8265123239698251857992) (lf 14161584323) (lf 14161584323)) (node (lf 1008928926708908190) (lf 8191291192222633558024) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3277077)) (node (node (lf 18143888236565) (lf 131954281152552) (lf 18143888236565) (lf 18143888236565)) (node (lf 1663051) (lf 9150593986731289870426) (lf 1663051) (lf 1663051)) (node (lf 16577798375) (lf 1071957876719599642) (lf 16577798375) (lf 16577798375)) (lf 3277145)) (node (node (lf 125905692565637) (lf 8486457131592242069548) (lf 125905692565637) (lf 125905692565637)) (node (lf 6107603027) (lf 1130494775867523092) (lf 6107603027) (lf 6107603027)) (node (lf 1080995317645164718) (lf 127557308973136) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 105563585478667))))))
set_option maxRecDepth 524288 in
private def p31049 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e847db82c51db6195432482ba8e931f8c3a44fbd809602a40d981131e4f3c9c38d43e38d4a1a5435084f90a060f8c29d46eb8f261baa7ddcc271f7302e412c828e9f6f3e841628c2e9e9b01ac05c82591e993ed60e8853a9f6707bc1584fb183ca09b411d4faf9db602640d48601183e3eb63598c229f5709a410a4fa98d063e9e34f87d10fc61f82397c7c70e5d3e86520869514ee21147d081c7037e07440bb8a8109ca30ec7d2c3cd09fd3e8e0098037033e05e27d0ca410d423e0a780cf01036d3e7e3dc86f29f3b0bbc0a382f29f371a840a2814b05e13e6609a8f9782620bc27cac61d0c011b5636a87729f2709a43e24f918cce1a0a7c7c2cf05553e363f887858fc61e127c5c36507e51f4e3ea87d29f131bd40434f8781d20ab23b6c7e30ed93e1608082ac9f070b3c1784f81809e3b741038f4318553dfe0368239046e007c04b8ec49efb06847894edb834e3b6a7bdc06d0d2a035c0c881788df71bec3ee86d89ef330ac2db8c329ed70f1404e4f6587723d927a3c22518ad3c2605a8f469da3022c0488ed08be7013c379872b010e17cc10747338466021c78487328e631f6c3984be59ed62f945f44f7787760edc1d88f5f17e232cc1b38f75806e3b227b9c6951d0e31fa7b8c7cd0e513dbe0898c129edb02ac0528bba978b087c1118bc49ed709141208c589ed31c6c36dc7cd0db53d5602782231ea93d9e34a83bb1ecb3a1c6374f63809a021c792811c9ec302cc04347478fde1d1a7afc6951ebb01c41c84f5b815e02ac5e14f5995b617a456e4be5847e2f927abca910bd22a327aac02b00a53d4e3ee86e49daf3b5c13d4e3d8d2a3cca3e4c6470d3e38f43e44f519e7232fa7a7cf3917f13bb62ab86471dda1e7a7a6c04100f91c9e3938f4b8fba1cca791cf230e513ce61e68f389e930294122827a9e8f01ac01b807c9e7f0efc79f4f458de2021a7a1c1d504753d060ed82089e7f01ac34a83909e731a5479c4f3d803e08ea79dcf13188d3ce622985029e6f1a541dd8f359d0e323276dc06d1db53cce7438c329e6303447944f2f80a6000c0894f2d8076398a3a2c0b3076e1d1213ec27d010d3c8679083b717a53cae03883bf01393ca636780869e4f1f343824add95c217b456e4f258e0a3c8e3e686f08d9f1b3c3794f219e3a2f4c3a2c0870c1609f637a827d0da31b443a24f1f80ca019c6154f1d816602ac5e94f1b8fb61c0278cc0531da7021c76986d69e2f0d6c1944f158e561b3e367870702253bd677a87249dc31a543638ed9198a3b3c7704f13831e3bf2788c7db0e493c3e3ee870c9e1b0994785c1df04753c263ee86ee9e0f1c5c0da4f05815e3c0e0d98f01810e3bfe76987169dfb1a5477dc06d02ed3be6045828e9def044c02987011deb1f6c36b4ef3836603bc778c7191ddf1f7437d4eed8fde1f22775c0b119893ba60a88bdc9dcf1fc4772c7e30f613b8e39680870da21bd276dc6951db53b867268cce9dbf01b476d4edd83b6081a76dc0dd02f53b6613c8ed7810e3b563a08ed38fb61bb2363c695016609e43a086c70dda021c1d98ecc9da300fc03e4ecf8d2a0ee4766ce8719751f160ee82148da71b4c3e24ecb807a393a764c0b500bd3b1e3528653063a10ba762c6951d8701b40bd4ec188da0f7c74741e783ce07a432e4ebf8b361a2a36ac6d50fb13af609382bc9d7719a43404eb9838a067a75bc1af05e93aa614d82ac8a2f1a7c28b8ea90fc13ad633b82c70d1d3ace33b86bb05961a3a74bc6b71d2d3ac673880249d5f145433183fd0f321dbc2104ead85a60ab2755c5130eda3aa63f187969d4f101c23b8ea589ba040c2184ea3859e3a8608482ac9d3f19d42418e9d8d763a6e168868e8edf1f543b747838fde1e0a74cc7830fde1f3a74bc5970d153a56061828e9d270fb429d4e918b461a2a3bac7ef0ee90a16146828501391fb613682348f7f1ad430687ed0fde1efa747c68107f3144c3e987d50f310fbe1f7808f07f13a362b286ab085d3a2e331845d07fa107a744c01300420c9a743c071078e0c0c1c94e858d721a4a741c6b90d7a16b2740c7250fb61d0273fc3450cf20d0a73ec7b90e0d39ee1e38e79868a15de2bb857f0cb939de04a80249ceb19842ae8e738d3e1e8c3ea87e49ce307840f1865c9cdf19e41e383449cdb0f1c1a14e6b8c5a18dc13583d1013939a6325865708ad399e35d86929ccb19cc3484e6386f2017a730c4910d25397e1e183f69cbb02fc02f4e5b86ea017a72cc0f71caf07d40124e5584d6180a1c6c071078e0e32291c5230a361ab2729c4570cf23942724c07105fa3922728c3c106b613f617d834489f313f404c84f89c8b0f047224e4f81820dcc02f4e4d834a14941e184fe9c970f041b383449c930efc1c64e4787820d9c1a14e4586ce0fda721c4110826196c1558e41840207e40124e3f89860e1c2e584a70d3e1e0c71ec7ef0fbd38ee13782369c73197c34185571c6f1f443d0c7e30f41091e1238e358d3e1cf43e387e69c67196c32681a7057538c63f787ec9c5f1934716c6b9059a38ae24a868e81cb03940ba4e299c522cfc22f8b609c53118c2348b2a9c4f0ba44f34e25881610340124e2383ca09b410e4e21897e138c20084a6874b174426483a49c3f387c23184651539387e54c846d1575387670e8a4908da299270ec46308ca2932340c65f0d01) (ReplayFast.packedGroup 6 0x12c110802d00a5179e2f98f7d015206bc04b80910d4225ac11085e7046e1ba40688fbd02fa06042f782f305c22fa47a68c588dd3002404b8091046e022c7df8c2d187a30ac1498619187e16dc71e45e78be602a44b582211efa044432a86490582002404c80970d2a179c7df8c2d184e09442f782890c0230fc7438f788bcf02a44b58221035e026404b804b0d2a1a8403280d11f923ef438387b90bde1bcc1798289010e180417081690e6a29dc2f38a788be700240548097185203442f98fbd17ce05f40bf8bff1da21ba43a1c2e118d11ba611e804b1fbe09546358c57044a00b413c80530db61d0a2f9c009185201940548097012206040d9871d05c21ee463486e9046e08f401480788bdf002404c808b012e024434a8f7d0bde30b47df85f3184e094414a8c3d0c3230fc1c88f788be702a4110896a8bdf3df42f780a9009601947e487010e0e1f6c3dc86d70de61cac2f98bed1f5e00a411080529efb02a477bc22312d517ce0258fc90e0e1ee438087db0dc617bc05482e112d602a4045809700960884147823d0be6019404b809103aa001411d8be9030201e22f9c0650e56026404b820f0ade18142f98735990e094463345ef8152022c04b804b1dee01947e487070f721bcc39587351efa088c1108faf1fbe0a3c14a8fb9047a316463281db0c3208cc043820f0bde319a7d7c099012e316c0ed8087041e3cdc2b7860519353df6054896a9def02a44b58009012e088c1108fbb1859002604c809701221a540d080091dee3ebc621900518d23dfc11d823d003e008c0bc839302fa31bc03490011efa06cc7de871d1fa61ee45ff86e91ef601e45f34faf8132025c7e7900b1fd23fdc7d74fe980ce01a47b94faf9f9e06840258faf188a02a40438ef703423f3c62280a91fd93ebe7d78ef700963fa40018f289fd33ebc77b809100961a547f4817901963ca27f5c6f3010d3ebe0d0805101523d6c0508faf188d3fa60d080511fd63fa47f5817d20163bdc0d0804b010e1bb4378900f0fb61f3480687170e0a090408d9011188d3fae0be900b00963fac7d78087201f3bdc0d0804b0dda1bc43ed87cd0e2e1c14089811b019a403c808c4e70369403e5f18f7b17f93ebe0b28fbf0342026404b80a9015a31345f18f3f1f5e31227f5c17d0342012c35286a100e602840cf900d047a090c04386ed0fb61c5c0bb8feb05520bc2806c0a1009601e437287dd1fb1402e7e78ef7034206a40258c51190602a4033900b010e3fb637686f10fb61f3438b87051fd9402e0d48695200e40267438cb6a00f026404b83bb1fe2333a802c00902ca3efc04c80971ffe31bc2db8c770c0a400e2bd8c74a00300a40158be71ef62ffa7ffc6951d0d3d9634a8f649fef0ef47678ff18b1618127d7c5b71f2a31527d6c50f07c13bde76d81a9183e00246088c211f5a026404b857d0c0900260d081a91db6026404b804b0012303460f80a91fde3bdc7f880870de21f343948f430442303c1288c1303b6083c2b786051f593d0e04b80911dba081c7a18c129def3b6c00481a1181a02a432a8649040a0b0402586a105e63054111882b1f5d00260d0805100123bdc7f4c0a91eb6311a77bc00902ca3efc0d081a90132025c025896b044608846238c5b1fd21ee4383871d1fd9314e04b80911dba081c7a18c4492d7012c78a87930e5a081c00580051ded00260d480970122012c629896b00123c543c9872d1dba081c797cf4319053c5602586df0e123cba4b5cc530342025c02580a901422f8c7bd8fdf17fa31140668f151db900266298099012e012c4b587b90de61cac103820d001215bc04386051feb0ef4767496b92d63fdc7fa4f239e4608327fac1a10132025c7fa496b98a63b6c32a8649040a0b0434a896a9ffb3a1c6244ff78e3a1c1c048804b0d2a044c08d80cb09c605e40be81b498a7025c0458fff052a06841108c5303523fdc7fe8c6318ca1acc30c8c669fff06841108c530352026404b8ff71ffa31646318f7f051218043598c669ffb06a41288c83190a3ff430c8ffa9ffb094404c80970c023fee3598c869ff331141288c4098a7022c04b80a9014202b46208c5317c6313412c862905253fde0b28fbf034206a404c809700963fa43dc87070e3a3fb46288ff598a61acc7ed8c549fdb02440258695022606cc0658fec9dff021c77f81b89f5f3b6c0d48c1f1fde025c04386ed0fb61d0413f86071f5d3fce60d8f9518453fc6033806318263f7c5ef4fef8d2a0ee47438c169fdb05f40bc4feb836631027f4c1db00ce1bcc3958087041e15bc2f786051d9e333a39bc7930e6d3f9e30c85fc98b7316c63c8f0b80de3c2a7eec2e10d6630f47ee8c3e9fcb09ac3024fe39fc230fa128c1df04a13f861708c869fbf01ac12982369fbb09ac7edc6190c013f6637780869faf09ac3164fd58056012c054817f00aa1bec0774f7d815202846218f7d17cd3f4e06780cd18523b6c6084fd185c231e27e7c06f1f613f3605c828e84a301bc12882389f973da40d94fc981a2044a7e3c4bf0802138c2544fc581860684762801f1db601b432a8649058209a410b809d0bee0a52113cf91044e3f0e39787d69f3f3e7c0434f918cbe3e422fbc5f70d421a8c7e1417780da1a9434a8269051e022c05c81771d8a035c0cf4fc3878218b27e0c6a304ca098c133823a9f7f)) (q (ReplayFast.packedGroup 6 0x3ffe2da87c88d9300241e08ee082cf01bc37787dd0d921bb43ed86e31eca019402582671fbe08dc11d8bf9047a07540148079070a059c0074f659ffe08342518c638d6632ea0dec04b1f6208ec63981df037a318a79fc0ab01422fb2770c6a300de08dc11d809d03be3cfa106c20d00ca002435182e1190601bc7d8826f046e3b8411d8c73196e07540ef8c63044240247b28cbea013012c05683b30bce15bc1e78604841b128c03280090d460b847e9806f1f6209bc11b823b03aa077c770820d1ecb0f04300809d0c3a3cfe05d82649dc301bc137823b00461a541e58392841b012c6598c6f18be0f3c05683b5044218142b785e6837b021c110802d0de21b6c02b4009812e0264004820d0156028405681bd185a2f8461b8f3f1f2a3d920dec2e1012e02640de8ff11dc206947e78f80a00b3fcc65d4ffd99062fa464084a31e7e31fa7fdcc790c3a3202770c20d015206f47e786ea841b06f404c80970d2a08347438ff11ec90836170820c800f001c02a420d841a06f47fd81ab1f9e3c7c7704ffb841a06f47fccfcf1fef0b847c046f78dee021a7f9c6b3196d3f761708fdc9fdf308c1dd8c169fbb3f3c7f88f1f9ee60eec6434ee1801206f47e78f1f0096021c37887cd0e0a3b827edc2e11fa53b3634a8ecc9fa73dcc2518c829f77022c04880829f031bd46434c01988a05fc6004f65837a3f3c0048f439f7e3de461f4f2f8b6e0e2a771c2df05b61f22770cfc918253a0621c8e3d81a20452632c6b3192d2ffe34a90088deb1acc64146e98dda021a106c1bd0132025c7f841bd8012026404b8091009608340de81a30dd218043038bff1852310c6398f6500ca02a437a8c6b04fa08f411b87428deb2ffc37a86e897ff026404b86e90c0a15bc0de81a3041a0024048804b17fe30ec6288065015231947408ee1192e3fb40ea81db1c793b8604c80970c021a5430e8cbf1dab3a1c1d98cb69d9f1c946654e81810e1bc43e68729012e02442f38f411e5d38f611d8c8297ff026404b86e90c0a15bc0de81a300120244025869518ca2ffc61280a9184231d411d802303aa0e4c2f38069186531d678f8c2b03b6179a610c69507723cca5ffcc650132025c37486050ade18040de81a300961a540328bff184231d42f383b91ff931d605580ad188e18746264c21812e02440ea81db1fa52ffe054806518ca026404b86e90c0a15bc300804b17fe075c2f383b518ea1c9430e8cc097ff02a40328c650132025c37486010c0e012c5ff8c75184232660438ed504fd31d604c80970c0a02441dc8c0f1fda07540ed823b1ee531961118221184300243748c21185a314e3928c3c9843026404b86e90c0a2ffc607c57b19312ffe3928c6504a21c861708c848deb1c9463a46e98dd2083400480970122012c37a8c77187e333c7678065010e1bb43ed872117fe321c11d823703aa077c11e8c67044200b40f94bff80120b8461f46f58dd2083400486b318e630ec37a8fae8f970eec80446f5801230ec0328099012e024402586950476008c0ea81df0726318c65b8221005a0eec2f380870ade1bb43ed86d70f951ba60de81a30012025c05480ab014230947408c468bcf3b8c10441bd837a083460f8fef1822179c0048c0b00ca026404b804b0dd2308c30286010ade2ffc104872d0f261bd404380ab015a305430e8c1a97ff088c60a872518411ba60de820d0d66307a106c1bd035630441068223182a00246058221181e094437447258132025c7ed46e985c2304a2f3c097012207540ed823b1825083602581bd035600246058c11034a303405480650132025c04886951e861cb439287930fb61bd43a0808705c2304c11d8237004608f41c98279182e30541dd83b31fe506f632a86490222179c37482c1037a2ffc6298e3d04193a065f18fdf0dd70b84622420d822200240d686eb01a2026404b809100960b840e1820d040e15bc0ea860504763fea0e1c6950e5a1e4c384811d09ce13ac62b81c314e1317634a83bb1ff91bae00481ad1946325c17586eb18ad314e2f386e90222195432482c1037a2ffc02580ab18b2314c71e8c5d199d38f60de8e3d17fd31760328faf0132025c0488695047608dc011823d07263b641dd8cb698a7012c0de80ab18b22ffc0328009012e024462986b31dc23f8c62dc23d046d316604c80970c0a18042b786071d0208325ffc0090132025c0488bff1f021c943ed87410d6630fc300860718b230b4055827e98b3026404b86010012186461e41bd801202641118221037a2ffc6168c2704a23f7461541bd8442088c62c8221044606947dd809705c2316c62e82eb18ae05a427288eb037a28ea62ecc7b04a231727f6c099012e1814300856f0c0e0824740ce8104fd3f4e11d8c448f970d141a680568c8f1f8c3e5864698a7012c629872d0f261c247e446eb80ca025c048804b05c205a4641823b046e3f7c0ea823d17f2081c050802900f21bac3964fbb8446088464b8c6304a23ebe1708c829c7b012c0d28fc90e0e1ee43958c530446088462ccc4705c23fe25ffcc3b034a3092374c5e7188606946398f65012e044432a86490582002461480650132024402586950dd231dc300860717fe31a411d8237004608f41c98c6f0946315c1448c6b015609f262bc69514712ffe00482e118511ba62f38c43034a17ce3598c728bdf) (ReplayFast.packedGroup 6 0x21c37887cd0e52088c76e400598e60f3c08d800700ca012c04386ed0fb61d048118c69000a088c1a68c7d0c0e09fa63ec3cf0c0202341f94c73823600346388c8100de09bc0dec237047a405208dc00d000e3244032804b201a021c37887cd0e0a0f0408d8c9a801b1a540de83b7076600347668e8705c23f7a632c6951e6906f6032800900961a540de8c651f9e021c37887cd0e0a31cc3598f2298e731f46328fcf1fc13196032804b010e1bc43e687050dda1f6c3a08c651daa182c359827f0446404c6394ed59daa01bc63e80650096021c37687db0dae31940de8c770446009c02b834d06aa0d446648cb105f60d0c386c43908961b24611402780ca012c04386ef0fba1c340b38027000600a40b5901517f605f411e80849dab3ebc1708734837b06f47e78c7d02ca0f3476a41bd98ca31f41e6809b012a3ebc11b823d037a4056032804b1fbb088c76c4faf98fa3fda76aced51f5d31960038c7d00ca012c64d80870de21f343828fdd0237319400486950a06114c21c811a9fbb001c1e68c6498fb0f4c0038c7d079e3f7263ec2e1000e1a841e986a3202a18dc80683cf204600142bd834d06a20d1417d8c7ca04700247b2501585c20f3c2fd860104de15ec642500d800e00241e78f651fa13fce3058c009fc7319464d4fdd8d421a8c806400580ca012c04386f10f9a1ca437687db0dae31a41118057000a081a600c695171217b45c34007800e09a460083b11fb93d461e68f511f2b1acc7d74f51879e0f046624cc18a1e225a600cc01000e019402580870de21f343828cc11f9e002434a8f239f5e140c1708e3d8872012c2298e3d18253306032804b010e33046008f51000d3b563598fe299831acc8124c1b96f6139c5ab4c01800e3f3c1e780650096021c81286b305c20f3464147cb8a1e06e230ecf23010d17be1358f94800f001c0b380090d2a195432485ef0762187427f8c010a0a3ce416087cb0be229da3e5c695198a4054726870118aa1f6c811461d8d2a18747fa87cb199d18761d8869504d61804743861d197e0ee465945ef8bde001c1e680650096002404386ed0fb61c5c34a84ff0a0a140c21c84e10d92306c7268f39037230322f7c0070bde330476a82e100123cbe3598cbf1906031c6634ed580ca012c8128086998309ac66045ef800e0f3c1e08cbf0d663312003c007001217bc1db83b318023b322f7c00707a6002435286950d4217bc28184ff088a0b8429d87350186331e03782670139300634a8e8705c232622f7c3cd000f001c006c695076a3b52003c00718020194025808705c21a54743800d0bdd3006004826b0c021864390875780de08dc145c28b0139001e1d8816700ca012c34a83cf010e1bbc3ee87571d0e4094003800d1e5e3fca006c6b3196e320c106839917f1001e0258167079e0ec40328087204a002437787dd0e1a06f40038355069a1bc43e6872905ee00346008439068e15bc1074c0187621b243598c1f198e112c09e8c00837b31cc3598c76800f1a5474386ef0fba1d5c00390250762026c04a816700ca1acc0de8cb71e5e320a003c6ed0fb61b5c003502585c217ba600c6550c92300409781430571300604d809500ca007c06580d5047605ac1708c00a0471c5c0dc4e818d2a0e4e038839282cf059c74080a901560284056902105c2407a810c695188e3934648501f8d2a40747268c45041a2f8a80ecbf3041a320280dcc87041a2fea80cc6a10d460f4c1db8ecd201b09c480686009d030b8474050179ed206e27f8c2711fe1405634a8009079a140c21c804b201f38f48074f5184d23fc260dcf5118354046025856f0bce088c607500f9e72308a364c0650d913306300861d0c323302003c04b000d4036302857d0c6d1ec63d887e31f7b1fc435a4f7d87860f446624e8182ce1a54740839180e20f241c84e8182ce002434a8fdf1f7a3a041db83bb1e3e3ce4659806f1f623fbc7268f6718923df48068c8c9d03059c032800900961a5404386f10f9a1c148078fcf1e720f347408c12a01f059c39a900f02ce019402580870de21f3438290112027002402586951e720f346088e819d02140a808c06f0096021c37887cd0e0a1bb43ed874100121a54808809b0a0610e479c811b0446404c11c823d04f1404e37887cd0e52012c0ea82068237012c08d8c14a02301bc00486a50d2a1a8435182370476077c13283cd0a0613fc04e8ee1088a02dc29d500f80de059c004900d84ce402e35286950d420f3428184ff013a111406380c30a751cd603280090d2a3ce41e68735182540261e185029f7b059c7ef80090d2a32ec80483b31e7233146118e4d01a231540b48fbca013019400486951e720f3461187358a06034421c8f628bdf1bb43ed86d7190e01bc7d88c770bde1cd27efc3d11fbe3f3c1388ffb8c0a15f46424fdf80120f4464c8f391eca31a463c8ef718253e2e34a83d10a0610e40328f391eca1b246094f658d421a8c13786010c0a15ec770863699331a541e88503087213fc03286a50d4209d413586010c3a3ce4222853b018602740378c7f1ff6304c1d986c981a23d8a0b3c6951d0e3d940b380ab0142325c5fc8faf041b099c7ef41679eca32dc7b281671f9e3eba0b3cf651f5e3d94639820d199e0eec032804b010e059c64b82231932181c3058cbf19961b24046809b1f15))) (q (q (ReplayFast.packedGroup 6 0x3f3c791869500da00240bd80d70196008408c87351db6012c0288069000a021c1d883b907760ecc6678cc5040f140c726844502b500160028fbf1f9e06f402586f10f9a1c1410385b71edd128604d8342840f1bc43e687050dda1f6c36b804b181200ac02a8115069a10e46688581068d047608c800d040e1cd476d811d17e6319208ec00d0232081c0368edb0e6a1a54004817b003e032c08e80051f7e1284116861d0be60ee41dd838907661c34662461d9efe08f4034869500da00240bd80cb1dfa05f439a8edb0096021c37686f10fb61f3437186d70e0a1874395900100f22f9c02982551e8d1cae034804b047a3f7230ec04b02263052250c69500da00240bd80d70196008477e817d1db63cbc6588ed4840f001461f8f23185a30cc61480690776088c055806f000a3efc02580870de21f34394861d040e178c0ea8c7c837b3b74611411d813608ec0de400d879e3fc408c83cf094201b476d80091dfa1cd434a817b01ae2ffc13780cb009600342818439023a31a46088c6f00ce045438087070fb61ee436b86f30e56021a08ec3cf0d2a00240068503087213fc08c84a100da3b6c77e873502f6035c5ff826f01960084009801f0d4a1a84351811d0bf625ac1118445068a0f9c31b853b0b3e3c4c0e5826104062f944a9496b991a305403483451ec60f9c1d98c90823b0f3c34a8009001a140c21c8119094201b476d8efd0e6a05ec06b8bff04de032c025856f12d6088c6038f4100ce076c39690110f261b7c384872b023a305a395c6550c920b0408c80051f7e1a5435083b307121cac62b8e4d05e525ae08c8c0e801b04641e784a100da3b6c004869502f6008400690031815003608c83cf094201b476d80091dfa1cd434a817b01ae2ffc13780cb004200341118c07181630044b58c16981717ec32486a10d46194c1a2834b08ae0da41b186369803076c033804b0ade40447a083b90e5a307c3c98f14801b04646468c15001a01a47b18c0108720d2a5ffc0090d421a8c3028601013a2ffc2bd863697ff1a945ff4c0792d6304a600cc79001a076c80844a1800a002434a8c2d186630a405582230942140c229896b1815128600280091eca30ac0348c2d015630ec6108c72893b128424e87c897ff031405d819e97e731bc77b8c168e6b002405480ab1e763cfa395cbf318e2301c7aa8c908233300400486951dc204647e782690e6a3d7479141198d2a3a1c6008ee1000a3efc004804b0d2a38f40368edb1dfa05ec39a817d0042032c06b826717fe140c21c8cb1199216dc6378c17180a076c222802b196a046438087070fb61ee437c872b01e2083c20e856f195a0d141af8cb899933cbc63f4cb18d2a0024281804b1812321c63b802b03b6111478f8cc90e021c1c3ed87b90df21cac078820f083a15bc658834506be33425ffc2671daa2ffc797c69500da00240bd80cb1db600147df804b00d20eec2db8c1302261c1c3dc86f3010e02a40508c451e262fa276ac69500da00240bd80cb1db6012c6438ccf1e3e019c7fa87070f721bcc76a80869c7b00140048c3f1e4601bc133900b1c793c962db8c809dab02a40508ed48e6b1a9434a87349e4700147a14ee1800a3b8404d80951802002434a8f231db605ec00f80cb04763a1c0de83c117e53c8e1e08c3697ff1acc5ff4ee1980202b404d809500121a547708edb02f6007c065823b1d0e06f61d880051f7e012c0de8067010e1bc43e687051e3e16dc0898c169e3f012c0898c22837b0ec404d8095009606f403480871e4a3dba770c0051f7e1a5461f8e871ef230cc106839917c13b762db8c129dab31547898bfa9c7b1acc61d4c018bde09ac00280090d4a1a541e78e3d079e00147668ff104d60f3c30086191802001400486550c920a1462b82c11db630f2766c06d00d601c45f08399186538f661b873580da3bf40bd80d70e6a0272600c695079e3a1c13586010c3232e400283871f7d2fce0028009015202840568c4d17e63c4c61b47358172030c0cf45ef878a17ba0dec00500121a546198c7f1e7a05ea002c2e10009009e09d82c0800b001405580ad004e02a40de90211fc506f600280a1015202b480f80272036002479780050156028405683c119220b8480e4027800a02b40558009037a0f142f782e1004d06f600280ad014202ac04f800919222fcc135806b02cf0f3c04e400d991a0ee464b40079e720b02002c2e1000a001c0b380090d2a195432486a1037a3fd42f9800d0e1a0eec78f806f1f622ffc72682f31e720b0462b470d8d2a1a846438ccf00de3ec47268c7705e6088c4bc400d800a003434a8cc507763a1c65945f39e6e326a0dec005000e002408d8f7306fe0ee47ef8c8282370ec47b24027992231e41378ee0800b0b84013800d00ca012c0028fcf010e1bc43e6870500121a546438f510236140c7ca411b990e38f47ca4027801a001417082711f9e32041e28ffa800b0b84032804b000a021c37887cd0e0a009c63b90130be5009e00680650096001404386ed0fb61d0408d800702ce088c600873500de06f430e809b0ade009c2f4827e804f046c11180650096021c37687db0dae009c728805719620d341a983490e1a332239ac005190e1cd47ca4c018d421a8c3198cc50c3a15bc2f48c00837b01bc0de811a98fb08e411e8ed6800b0b840024c738096) (ReplayFast.packedGroup 6 0x195432486a10ca602640d181a50c0a1804160856f022e0494390863702a6115c7234125834a068c0028bc717b22f145df804f041203440e1411b8d460034003806f04de08dc11d81df04ca029c05b8166814f001c137806f0476077c0ea8237047a003403280a718de323462f8c49009e087c0578ed91fda046a053c6a1001a1a8c003806f04de08dc11d81df03aa005411e80a7011602643028601024a06ac08b812d18162f7a096c005178e3d6c5e2804f1fd9045e2b781d50046005400286a10d462f2c6358c151816013c068820f0c6e1cb4723879308721c2408b412581161a841798023002a019435181ad025a1bfc6058637024a391a37fc00517b20ee437f412d8116008c00a80050d421a8c5e58c971816128c31b8c57025a391a053c6a300de09bc11b823b03be099411e8065000a046c05383d1013a02d437f8bca814f1a841798065014e1bfc05a81668dff00145e38f5b178a013c76c40a7800a1a9434a86a11796311c64b80b5094602741e28537014e3242003c6f5000e1bfc0d2800d05c21d0a37fc0070132025c300860501161f2437f82e10e192f7e5ff86368e4300dc605470d8356026404b86010e1a185c64246ff800e026404b86010dfe185c39047c98d42003417986a3023a1f2401b8c0b17be18da605c59900bd1b3e350800d05e62f7c3674007800e1bd2604c1511939301e27f850308fa14ec5ffc36700bd1bd61708c7e800f003437a800705c22ffa600c15119452ffe34a8e4d0e87320c2518725000a05445e440078e86003437a804f17be0b8434a83c509fe141428186a105e631e462280af000e19543248c57024e0b02003c0650caa19240b481b70e3a1ee437980870712001c5204bf380ca1a5463c8be9188a06040528be5836e2434482871d07123e7a5efc6a1001a0bcc08e87c905c22f7a5f0c6550c92325c546c4a315192f7e03986a105e60f4c32a86491ffa2a3662b872514eb04fc16047c98d4a066c170869517d2311464187578302128c48246f5801a047437a875705c21f224b5c3b31ec11f2663c8c8101661f2247dc6c91e9e2f7a3e4c3b31f151d5e1708c8309460544392c6550c921a8415c82ef18ad1bd600686a50d2a1a8417986f507a213fc281847d0a751bd617086ce8dc70ecc04380b30162311a367c6a10d4a14dc34a8c45190632040ddc4a3014f143c561400d801a024404b80a71866314c7a1820d04762f8400a800517820e6c1cc8c311c9e30da053c00d012e024400280a717a20b8463f823b0eae32e2053c1bb001a025c04886a50caa194432486e305821b3c0d28725041a08ec0cd8023014e1bd4002869517862eec0c088fb070e23ca053c00d012e0244392823b041a08b432a86490dc60b040dd8651014d1c9600686cf034a1b8c0dd808b023a1f241b3849d0caa192416086a503360b8434a8c87176a2fa4622818111e6081c47d46cf8caa192437182c10376003404b80910ca23fdc116820d0476008c36786b10deb1d5c2c78e4a8d9f194432480a7814e1d5c2c786ce8dc706ec0068097012206ac37186b106ce1bd400a823b1fed1bd6045805e8dc700340d581a30376022c04b80910d421a8c35881230dea08ec09f875705e218b414a41bb801a1c9465c800d0132025c30080910d4a195432486e3058206ec10682370512315c4b581a50336315c0b488ea92d7128c76741bb8dc600342f781bb0f931bfc170870c8e570ce429d84f88e1b069404580050d4a1a543508bc9190231146098037076602c4364843909f2017c249853a8377195432486e3058217bc00681ad0dfe06ec7ed8c568377026404b860103760a247dd46ff85c232041cc8be88dc7003404c80970c021c942f780910caa19240d586e3041a08dc14480a7027e0ae462b84a319951b8e00681ab0bde068c37186f585c21a8435285370d2a32046228fd31906143c53846e38246003208ec00505c22f22006c11d001a01bc133823b002a083411686550c92402c37a86ff017e1b8c04e82c10e561d5c80286cf8d421a8c316870d0d9e17b47ab4757817e005439ac36d00bd1cae05f833700bd1c36662839920351bfe00280a717a11bd606383c101391b8e006806f04ce08ec00f80150caa192405f813f013a0ae4097833500bd1b3e34a8a75070e2a3216dc2df05b61abc3e446b1800a2f7430ec6b317b1047600683cf04ce1d5c30040a7800a2f4c1cc8bba801b04747a182e1023a3d0c00680050d2a2f2463f8c13190e02fc1dd86f5079a140c21c86c9014e39341b38c4501462fa424ec03700bd029e34a83cd0a06111427f800517921a943508c810a76029c5f4803700d602fc0e4807e840f0b7c16d84a5093e1abc2da85af0f910476002826b0bde047410342dd8d620b6416e849c823b0034170826b0caa192416080050d2a2f2463f80bf079e02744228387106d0036006811d05c23d0a08ec5ef04d6001408e8207978230dc05f83cf1d9a027208ec2e1001904660028bc301622f4a006c00d1e723e02006c005179204e42f78c8104d600145e480bf185631fc35286950d42311405883cf1932027429b8c8309463302004c7b90dfd001634a8e87001a04747e78f230d2a01b4004817b01ae032c08c87351db6012c0288005182e31fc033861d010e0ec480c8ff51966081c65b461d80961b3a002c00d023a)) (q (ReplayFast.packedGroup 6 0x7520d6c26b000e3b6c32a86490582003405f86a10d4606b410482f1051e098c7bd8037046f05741b5805e8413003432a814b056106b60038edb0caa192416081651f421a840d682f103ab32740ddc38718ad06b6006803b0bde09ac05f81651f4201b435286950ca6052c0ab82cf08620a3c62b8fb9033e05e40fe8021065a0e1c6598bf1073e32b208cc04d009e3042006c1651f4201b40028bc717a200345ee85b71792099c11d801f1d8a06a430e400d80d2013c002826b0bde2f4c08c83b3010e1bc43e68729001a083c0ea81db04762f22006c26b000a15bc2fe861917b5001e0038fcf001a045c7a1400d85c2003208ec1a30139046e0028bdb04d215f47f3400d800e00340028fcf1792054463d400d800e3f3c37a800d000e047408d81ad05c206ea103c1dd040506ee06086a105e63f3c6438367093a31145da86a50d2a066c0dd8be883870ecc1dd8cc4835b001c00686a105e63f3c08d82e10d421a8c319869518f2321c5da8c810c162b841038aca824b3bac62a400d800e049408e8269001a0f0c05f836700be004400b900b1c8e13cc1f8400d800e049408d811d017e1a84351800d0c5a0f3439a836d0b02059e00b8344825b00547d5400d817e09a47e786a50d2a1a84351829505260bc40068263006e017c16481570e56086a08ecfcf023904960038ff90237001c08bc3cf1fe100361648f92800f00340038c2f000a05445e0400d800e30a40278c3300d200346168fb70d420bcc61280af022e046c7a18c3f00de0eec04386ed0fb61d0409681251db209fc11e85e3047207542f3412d987e30b432a86490d421a8c3198c370c16290c16081ab1e71046e0578c29009e3edc32a864902360ecc1c48c3718ae04941608c591e71046e034811b015e013c13e823d025a30ac0378e3a825b08c47db411b87a2181c2fd857b1879045e0068007185230b461280af186601a40278c3b1842021c37687db0e821c5c0028bc10236049413f8607025a3d0c0378117187904b602783c50c0217ec137856f18e904960028bc10182087c6138f2d1879046e61d8c25015e1f2c61b411781821a8c1bc8f2d00be005401b82650471029e1378604804f00ec02f4007800a045c0538007001a1a843518695022e009c72686330caa19240b3811b024a04b415c8a430c16327a096c065001a001c08b8695004e393408d83bb035a04b2092c125191504b608b812d05c231ea08dc11b1955059e35086951c9a0194177811b0776059c0d6c12502a201bc0028bc71e3a2f4c02780870c163c84376823d0fb608e43a081df178a09fa0b3c6a105de04b60a8811c804f045c0138005014d009e0968117001a00140138c0117b1009e32a864909461c940138c56825b1a8400682ef022e001c0a886b0824b00140a88bca823700147744117800e003403286550c921a8417981170122025c08d8c6f191a32ec624804f015e318c65b81ab0582290417085f10bca31fc62d827c8237045c04b80910d42003417980070caa192408d81ab058204b411b812504aa06b45d9816718a906b611e86550c920b0462b8065035a02bc520838903860b6c608804d04110b6e520804f0413179413e41c398ee319c027821f1db106b632a864905822edc64d816798ae127c25282db148104b632a864905821a841798fd10dd6315c24f84a5015e29041c481bd1fc216dc2da85af176a1b243378ee282371a8400682f3000a046c5f08bca822f1a8400682f3000e01940028695022e2f446378c8d1976312402780af0dea318c65b812d00e6059c27f81c30e3a1ee43798f77010d059e1d88208825b323462480af00ca1a9434a8bf1033604940c0809b121a13fc2f885051e01045e350800d05e6001c03280050d4a1a5408b812d0236059c0d68c431786315401b80b5180e013c62e806f01360f0c11b8c4d047a0954059860b1882087c76b42db8b6a16bc16d41ad80ca1a5405781ad18ee3d9c1e684ff03861c743dc86f3010e013479c8c10835b02bc0328695009e06b41dd80870dda1f6c38b8209038613fa104c04f00de026c1e18237047a09543a28ed9043e31820d6c04f015e019434a81ad09fe140c21c81c30e361f34382900e838714140dc41ad809e01bc04d8f7d046e08f412a86c7043e319a0b3c4e10d4a1a540cd8125013613fc28185050872059c62a8c5d17c602943648f391819059e03280af035a2f9c0c087fd02cd06b6032804f02ce06045fd83bb11f5059e34a8be482370034003811b0d6202d401b8bff0ca219240b387350b1d046e35082f30d4a066c358811b18aa1acc628411b8d2a06b408d8bb917f206ee0c08905040e24320d6c695199e1d5c5fd41678d420bcc35286a30c6614dc0b38c5518a231342518ff282cf1a84351863302ce046c56e860b197d059e34a8cc50376333a096c6a105e6001435286951796311c2f9811b192e04b401b80b5079a301a096c69517da028c092809b0a0610e43648f391829049603786a31e1a08da08dc6550c922a3208bc00d000e09cc08b811d023601ac05a83cd0139046e00680070d420bcc352819b05c21a8c1308695190e2ed46348c4517d2013c0c08bf3120a236448684bf094a173417282df0d5e3ffa08bc2e10d9d001e003811a814f30245e840078d460034003806f04de08dc11d81df04ca029c05b81d50046) (ReplayFast.packedGroup 6 0x64c05b807e8ec70f9c31b47618b9e17ca3aec2fb06be0caa3acc04101011d5e739855a8eab02dc04047518df203ba3a7c0bb01010c0618082ff0cb9096e020825b01011d360be807e8e8b187438585128e870db401342bf818a0fc215bc2b70c9e0afa3a0ce6f08ad1cfe1818e7a8e7b041472c473b876a3eb2396c0cf1fa9015e025805680a7012c02940558096015202cc04b00b1156633085588ab719842ad423380ce08ca0b5c06502d501e603180788417013c105420f809e083a08ac04d02290e961ed83a4884b198c21244238cc6108a210c66308410e2e034838a8d07197c34146858cbe1a1220fc663083d1cae713890e8abb19842ae45558cc215522abc6610aad1ca63ea87aa8e4b1f543bc47238faa1e8a2f9c7e30be51c863f1875c8e3b1f8c39d45b98f9a16e237ec7cd0df91ba63ed86e88b6b1f6c2da47158ea21d32389c7510e7d1c363a887148e171e743cd47098f3a1e2a383c79d0ef51c163ce87728e031e743b146ff8f3a1c4a37ac7c70f691bce3e387ac8de31f1c3b046ef8f8e1d52376c7c70f491bae3f787ae8dcb1fbc3d446e38e9e1ef2367c74f0f291b363a787808d971d3c3b446c98f261eea363c7b90f211b163dc877e8d631ee438e46af8fba1c8a34fc7eb0d3d18763f4869e8be71f8434f45f18fbe1a7a2f7c7e70d3d179e3f2869e801f1b3400745b98d96003a2dac6c5001d07ce054804b03e5044e02681128b6701bc3f644bb8d6e3a4225cc0c11c8902160358084810301ac040438f80e20e3a11dc06f047508d60378234847301bc11c44b58d2a12d225bc695096d12ce34a84b8894b1a54259407f80d601fa03ec06b00f9020e035808281cb01b4072417580da05d20b9c06d02e505e60368178893f1a5425d449d8ce63a5a1f1c3031cd90e2601d8e5c85bf03047964005800a2f7216ec00517a90b6e0028bd284ff00145e7427d800a2f2211bc005177908360028bba84131c6c0d941f39f96014a0e1c7c70e7906f623f81bb8cea1a2a0d6c04f1f9105ee12281f282ef13fc280840f0971049606283f282331aa4177411789ce281a043c74f0eb100363ed870a800f021c64e8007001a021c0b286550c923b6c15d8fa10d420bbc0dd4087801a001c002811702a22f4403481a11dfa06340be8f131db6001434a8bcb177e3db45dd8bbd009a00c408c80790dca1f74377896b010e2f4c1dc8e4d17b10466002823d04823dfc5e441178d42003417980071db6001435286490ca6045c5e88c8d1892305c0a580af02ae32d408c81a9196e14d422b817a823332d476d8c17180a03340028bd1009a082462486a51dfa05f40cf81b3016a1c6c02f87cd0e0a045421c843b07c632da08bc00d02323f3c35082f3000e06b4104814b02ae045c0268177011606a402f81c3024a2ff46278c51019a10ec10641258c923b6c32984570d421a9429a8fcf035a06f4057812483870ee48034125809a01a40368695024a05e40be8f02837b324c64b817b8876143455d4125809a032c092811282ef001c00686a105e63f3c0d68117009a082403686a50d2a3bf40bd819f019602d402f81bd02ee070c106c1250229070e627843908760f8c62841bd876202741388367038505de0038efd02fa003435082f31f9e06b408b804d00d23c1400382090d4a3bf40cf80b500be01340068c030236049638387b906ce1bcc0bb411780d2003435082f3000e3b6c0de8125022e3fba0decfcf10ca045c0de41ad80d23b6c0028bcb1eb62efc5e1804d035a2ef4066820d03522f641dc8f28841b001476d8bbf009a01a434a8efd02fa06cc38d871d0f9a1ee438286f3022a021c21c83b10772140c5ec41ad800a2f245e58bb10d2a1a8c7bd80d717760984762824113ca27740d485b30b720b745ec4119800e3b6c08c86550c920b04350800d05e600143528653035a2f446468c49182e08240a580af180a046c0ab8701086232d43ed8a350e2e10740dc8cad0a22393c65941ad800e003476d86550c920b0435082f318ae05941c38fa082ef01a43718087192202bc62641259db6303460a80af010e1bb43ed8717037206cc60e850d02fa307c0d48efc82370334089400d801a09a40038edb00da1a5432a8649023606840bd801f1f56085c15d82eb0b023f1208dc00d1f9e001c76d81650caa192435086a3024a0bc415d81771f423e4c7d58263023600547bd80b9046d049600680071db605943248653058a3e847d5801f00463b140d4811b02ae115c7238007001a0b147d5801f1d8a06a43248edb0ca605947d0811b02ae115c036869502f21a943508537024a312460b8cb5196e143421d8a64824b05f47e78edb022e06f402681ad038601a40928f02823700347e7800517a22f2408d85b717b906b662285b718a9049609280b11e490036003800d1db6195432482c103423bf40c681651f4219540d682ac83ab00145e641ad85d6054462b8005070e2f42006c0071db6195432482c1035a1a8400682f103a9082601c827c83ab05940ea8fa0801b003432a814b04120834158427d80da1a9434a8fa2841b003401d83671cb90826006814b0caa0ac4350800d029602fc351803b059e082439a862c84131a9414a8297012e09640cf8efc835b09ac0038edb0caa1924160800d02ca3e8403686a50d2a06b4106823b003e05e40cf8f9b0296)))) (q (q (q (ReplayFast.packedGroup 6 0xfbc70643a790f2210444281251142131c40f8689114e0c4c2eb83a698bb17bc3698612874f01a403188b307ae0e9c5fd8bb88d1321e44208885024a228440f8467098e2f34613868918c2318c62e8c5f0ac9318e1ce88b900c6019c2ce88b7101e0f7c2e982770c26092438e87c098c30e7445c865118b21ab262fc04910f2210444281251142119c0348063064e0f5c17e8d370e9e384a62ec06900c6346c6d4856d18b7010c5e7c2fd064d1a261ce88b903de1a245e78c598d76218a344c1ef073a22e415982b10d1219543564bcf8d16192c2b3412590f221044428bcd073a22e403280690d722f3c5da88990d2a04943564c578cb215aa62ac7050c39049643c8841110a2f340348065179e2ed444c84cd073a22e435c80630b8a0c3c1d6875f0eb61dbc3758e8b1776223427787ed0a6214d41df8124989f1ae43564bcf873a22e435c8841110a2f3462288990d2a1e2437a8bcf18aa22da5e7c39d11721ae45e74c458f121bd41ce88b9189e0c3418988a717e2311462ac7890dea314e034806718a3301c4594c4f89821e1c3b7839d189e22e25e6c39d11721aa425e8c5111422f343c3876f061e313a628c4bd0d520e7445c806900c60f5c18783a70ebe1dbc627ce8b111a218c626c6751d35311645b859d0aca192c345484180ca01a40318c411132210425e84d911420f5c5f987890de230841d54841988222642188407182622343c284eb0f2e311442088a1097e31261eb851290830e7442088b8988f167445b4c45873a22e423088a1108338bc4204c4389ca12fc28a4c4189aa1024218439d873a30fe3e88f90873b0e744538ee5116630f62e48bb898771db43d085550c82107a61bc3150759304e032806907f610242038899111a302627584ae980f171c6034c0197e21ab2387c40908690e767c887d11dca2fc41ce88a10e1e13446004bf180d2019c2e285db181222da387cf910fa21e141ce88a1179a1c84387806900c630841d6830d17e2304a617c1fd05612fc603280690ca61a5421a8899176a22121cecf910fa23b943c287210e1e2fc44428c2f18420e72619c59f0ac90e761878879061a131c613806900c60eac5e088b70b3e159429e839c98630b3c1594c2f8e1e3e443e887210f0a2fc444284c700d2018c616cc2107592fc6032806900c613245f88bf31132135421a830d063a21e41eb83a6985717342f886eb0b7d30a633e82ba984f01a403385c50bb622dc4598bc117f6301a612c4070865308e18e84369843172c4594c1f8d7a0f9c29d4c1d8bde1bd42e042ff8cae159c2b2804905fe0c9a60bc4070861305614d82ae981f1bac39c470f8e1e303c608c4cd1109303e3878c0b821a2f9626888048e1f03a4032806318161a6c387818918212f8e33e812705751c3e387874718161a6c032806717ca2264034878317c612b2605cc0b02023036173880498172f9444c80e90cbe019403480630be218743c186ff176a06246054c0585d230425f2c65f00d2018c6028be5181e22dc2ed8bbb0bba229c3db86f5103e1c0460685ee97cb2f9445084d30d2a304e35686c110c530460808804980330044024c0f8d4e30145f288a109a6199c03480671166179460387b30dea3b943e987f50f821ad4270860d0d020f4c22c8530981b0eb41748315181720140868884981322cc603c5e50b7d30162e28be51142134c34a85d1116e300e35e86ac9803210443182c317fb1b040e582f097f71bac3ad4bf9863a3a325f2cbe5021222125f9c4e509552fc6032806907f610242568898977b2ef43cc4bed8e0a2fa63ec868097cf1dbc2104be588d203a4333806500d2019c34087d10e921db477284210c821914171869b17c90e760348067073a2f962e088b297c719141714be18fa21a025efc6bf0d592f761ed8bdb8ba20eaa5ecc54b0a9200925eac6eb0be12f4e20484a485170a0c1454bb589822ed25e8c10d05612f3e3568bbb8b8a2eea5e6c06500d212f426984d911322ed44424bcb9f4e1a025e4c48b09752f1e0ef8234978301a40318bc0977301a40338bb8978b09340f8880e97871f4c3d94bc187b60eaa5dfc1af05e12ef63e98680977701a403385db114e22cc5dcc5410b812ede36086ac976b0ffc2564bb380d20eec3744bb180d602dc04e4add85f60d741a147ab83661eac03c4a8d808601fa503c18500f125ae26d819e921f069c06e81728a73124c299c5390d5214ca47dc0790f5606d2432c0e302e51ff67338e8503a51fbe05f803d1cb51fb620784d309de12923f5c0d7034206340b947e984060a7415647a585f6114c3d2437b80760dec02f45838b06161c32e47e78936140a3f2c06b03391f8e18383050cb91da601f87688fc30c0419347df81360fd23eec3c106891ebe05c87ae8fb70a6c15547d585261afc17847cd86be0d123e5c3b50dd11f2678d8f068f8f09ac14747bd84d61864149462b806e01fa311c62b0c461ab23ddc28f0f73026c1f847af80821eba3dac03f00fd1ebe12c80808f5b035409747ab9ea61c623d4c30106551e961e683428ef31de407747a38182398a3cec02900a51e6e1e083428f2b14440da4793854a1972007ce7d001d1e461e083f08c4b189430f86ac8f170bec193478180460ca23bfce7104051dee286843b036a3c9c08a47799e361be23b9c41d01e113f61e784fc8ed3) (ReplayFast.packedGroup 6 0xbac1474c4780d20ee43744c37820a0aca616c0b904a60202613c0c3034a0272610cdf106a237f2609c3cf069130461e083f2981b173c4024c0b9c6e1a0a602c3310049156e2a0855a98032f0c2de4bf58c1e2fc636987d68dc33e3425446cd88de1b343704be58e1618725e6c0ad07663d8a3b9c0350ee51bee1a9841d00aa1bec0784bbb81c63b0a5dcc049004923e62a688f18cf6197245cc08f011a18020ecc1d9047e08ca45bc09b011e085c00a805e9167112c453c1a701ba04ba450c44511330f341a441c3878e070a446c7090fee1e2437a85e50b7618f435a429788e211e41934291852e023414846658c9e199475648858d3a1d2c273876b10f338c435a46e585aa1b92431c4951d09207e2738bbf103d210617388ea903f1a7422d8eae8ccb0b9c332480f8e961db41788797035e1452402c53f0aad1d2e1fe845b08411b960e886bb05e11a5e2b986e50f3d19963a5864f021212bc33b88ef0c9e0b4c15584af0cee19d433288f107fa0b940f788d703fa23dc16b869b0d2e1d6e29f8eec8e9719dc339864f05ce23e4257c2d31f090eae0e882f0874f1364217439d8cee167435b868c865f103c25a41bd81ae05ca092c1bd074e0494383839d11720cbc450848f09060eac44241258dfe0492197c39d092a22e2092c4af024a20141ce88b900ca018c0c480e9065e1ce63278eac8d1306bc31dc6bb0e710eae44684e707fa0eaa1d3cc21095e06f430e874b074d12be0928be4874f06f403280670c760b8a0decc0d024b04940de87b7074e2eec45b43a7837a1edc62941bd824a17143ad88a109b61a241d3889900ca01a403187010e122ed44428c13085e0c3426183ac824b06f4453875b1142136c3448125074e22641ce88b900ca01a403384af0b4622dc2e788b3180e15043d987b70e461c242aa8bb5061a2214609842e895f1d6c45084db073a22e435c86890d16192435641bd8eb6228426d839d11721ae43448125074e226403280690b4206f4345888d0c92100427584af0f121bd4600475b8d120e9c44c839d117201940348067097e2fcc3c387890ede1bc437a875b110a0ffc407881f114e210435b8c51116d21061ce88b9024a16840de868b111a192c22d8565061a107a40fc3a7113212fc034806517e61e24378875b110a018c2ea8c36901f17145dd8bc1116d1d6e0348065074e226425f8bf30f121bc434484dd021a1d6a3afc42f0cae15923adc12500d2018c21b8c23061a229c2ea83ac875711641d54689874e22641ce88b90d121254450468988b20e7445c806500d212fc2728bf30f0e1c942478483110a22341ff83ab8cde10f21d3c101074d0ea6204842e874f0e7445c83a7075222842638885091e31021d4c3a7073a22e41d48c10874f135c34a839d11720e9c45b86b70d5a17142ee85db1776207c45386f505ca19842f743a789ae1a541d386890d590e9e2e283a707562f0445043ab874e17141ce88b900d2018c03388b3180e1bd41d488850cc617bc17283ad103e0c542ef88a68753121c62043a780d2019c631875a865f0e7445c8e9d10c504961ce88b918b204920e1c3030689049609280e910f201940348063074e22840e184bd179a221426e84d5100a22641eb8bf30f121e34378870d07561a6c0c441c3865e0e7445c81c3103e0ea4442842f0c9a194c34586ad0bbe17742d343a9874e22840e1881f065e21e4605846711321a5435685df0bba0fbc45388b706220f6470641c387520e9c450832f0ebe221421781c30ca6229c35684c9184d1d7e1d483a71142049407488790cc6302c5fa84c711321d7c2f7869506261bd43568bf1114d0ea66028124874f0e7445c83a9103e0e9c174880510c6072c39cc2d105e10ea643c8c47065e0ea445385df0d5a30b4329842f11090ea643c8c4700d2018c40786ad0b8a177445b88b306220ea21d3c879188e0cbc1ce88b90e72229c33085d70386221426683131772315442041c3885e304c3c481c3074d2ee61ce82d31171203e19788790ca62ee4217831311091ce61ce88b900d2018c0338c610d16167445b880f0ba609dc125873918c71bac6284c6190f2311c197864d0c921764356842f17e2221437a8c5f8cc613342f74c4789b22f344424bb9916617242a08bb90aaa311639187b2985b2f341ce88b90d72302c44c86950d59302e0328069188a2ed25fac5cd11652f1635b86ac90833a2c347867511191d7e33184c708ce315421243a78bae018c0338bc4865f04941d38c0b065d0ea61ec8bb917f60ea2197c3a718420c340348063075a1d6c375832f0636229c5dc88b2865f0c340318069024a0e9c61083ad0eb61bac216804706520cbc1ce88b900d2019c34486ad0c9222cc3458c07188d1a261ce8c5911710e9e0928047061a03a443c806900c6221419384cd05fa30b403280690ebe1d6c3b787831d1610945da888d08ce22643f688a0865f01a403185c517e2095e5fd83ac824b21e44208885024a22842638257074e309c192c325002e0cba1d3c25710f2210444281251142119c5e6839d1172018c1d38c5b17ea1ab435b88b707be0fbc69d43a790f2210444281251142119c5e6839d117201a465a86ad0d6e0f5c1f78e1284af21e44208885061e21e44208885024a22841d38467179a0e7445c806300ce32bc69a8dd504ae1ab435b88b707be)) (q (ReplayFast.packedGroup 6 0x159c2b28049179d326e2ec8077108f17bc37883ae908b0a7c07f82b0908712fc27284a6907f178c2a285ba90630c641908024905f122462045ff859e003c2ff88470d76210c64d883f108a14fc2e78c0d0aaa07bc155864f06220c54347882f091620c2422c00f0bfe211c64d883f0b9e210c42286bb0f421f041678c9d85de09d43074c9b990e003a45ac4970b4d211e65888468bff003c65885ff190e16922ffc00f1962211c0078cb1059e0254049807100de326c6e88dfb0bfe22d42db8e0a9937024c0078cb1059e02542ff88451c151f0e39187c2908b178c4224c978ce6320e35d868c98e70f6c3094c398d76123c347484b861a10ca41dc65f08da132c5e548379ba234c41208de690670e546db481b8b2a1592400c6bf05dd1fee2b387f98cb20aaa2dfc2451a41148623f8c80870b0b3c35d8c9a845f19cc34640ed87b61d12007c00f059e01c4036884b10360b9464b80ed107608bc41b84471062198c263861d0e0a3a7c41983850e961384074849f0cb60ab21c2cc9705ca131c331861d0e0a01ac036845b07fa13ec0d7842101d2065c3fd817f195508be035806d045e1fec64e838489f72f9428a438590360b94639883b1066138c41883ff0cc638fc422422f82d231cc41d84bf0936206c64b82e5012a024403684fb10663f1c271870918721872076c00f10960b3c07688010ff605a4667881a823711ec64040ed8d760b3c04a809100e201b441b84d30fda12dc259864d0d1e1484178400f859e04d4038865f10360b942df8c83192e1fec41d8cd11062133c00788370fda20cc075c66b08be2f2a007c831099e325c3fc82e50cbe01ac030806f00da05a434f85f10e1a1e0c5da8077070a343c6858189045e03b4075800f02353346223883702d2333e035806d00ee3442665c1d105e9332636082cf0755331632082b301d2108a660c705083d32ee2ed86ac8b7f206c65d85be99230e1c7104c8380d601b464145bf8a0a0b9432f806b00da325c3fd8caf192220c4263861d0e0a071c0cd819709ae03a42df4cbb90360b9432f82cf026a132c65d8c9710621a7c2f884470e1a1e0c41b81691f8e20cc660806b00da11dc03b8d129983132c22c80770312061c0748cbf835e057265dc81b08d2132c172865f192e32e62f987d10d0932de6a58d450302342265ac5cb1045321e035806f0bbe321a659c485085d32c6035806f051212aa657c06b00da327626e810d03392006035806d100131fe26c8471182d1b263648f8898fb197c7d44c718a82155a400c4db0396066a38ac387094d19161ff84208b7f10841ff88368b6308c42df444780e201b426a8409096504d641681350032024409785b1088e120c42545b18d76212a223c091003204bc09a84468b5f17bc369860c895717741304447989a212a0a1c5ef0dda155209ac13518fe050c3fd82e7097a20b43b58c71088e024400c812f00e201b40b48800888f197c40d8c970d3e1c541718231108904d60a1813518fa20b209ac06b02861aac037826118fe1fec17384bd0cbe0254049807100da180464e8447106e211409a85af1ae216c430e87090d6612aa2d7c5af0b6e187434f87090e2a0b8c32286b3095104d60368caf1a9204d46bf4caf80da01ac68a81851ad604ec6bf444780e202540488019025e01ac036840f0fda127c6578c53088e360468983991b0532760488019025e31fc0a187fb00e201b40b48c9d0ed6200641b8caf1002103c223849e995f01c43f684d5192132b61308c938126324a64ec14301261aac037806b04c2324e0448294990f07f41314bd597aa16f263ec6ab00d601bc144826098e30b3c63e48038cb20ac23b5c6a91f31050e63f87fb0ed604dc0a18803027a32b23b5c76b1007024400c812f192620da400c06b00de0b8469181831a9d1dae4168091003204bc3b58c1718fe200436081d10a6a138432f87fb10620b9c262816907fe3274254846b0e1220bc30e8c1f0ba2211a400c091003204bc3b58c1718fe01ac0368caf027620046488c709003200c4008469190d32be0488019025e1dac60b8c7f0ff632440b48c9d80d601b464e8d46995b05a4655c06b00da359c68881851a89328e1c482f4993b35a40c28d129933076c2da4c978b9a21123b5c76b026204d4178882c8ed71dac41d86c110591dae00c809101d204bc6498c7f02121fec4188837099605a41ff846908421dac3c184e50951324e038806d190b103c2594c7f80320244097806b00da31fc6428c9919261aa464b4c83838e320a64dc1c705e13266035806d0d56325e0cd81310339324e03880071d4e1ab464684d700e201bc0368831107620dc4228469070e375c1708d80992320c4234883a991b01ac03684db0392066a643c06f00da35e41708dcc990b00640488c7f025e01ac0368c85026204ec0ce86a91902212a642c06b00da320e08081968dab1b542104c818cea1a3a63fc06b00da04dc09e819698fb0a641564c7b812602241494c798da617ba5f3cbe70bcd315662a841e98ef197c5e54c7580ee34b2639c67509061aec3474c719aa635e40c18d2e98df09b40f2821698d731a40ee8fab0cf60a6c1568131057531a61348c6098cf010c0404c65932e0c444c14c6383d607b432e4c6183ba085a62cc50101160fd2290c5210a01314e06383f48f9b0bec3e64c518186) (ReplayFast.packedGroup 6 0xf5c70a505389ba040c2468436a0a3176450a504f89ce2ae2826c5db1789412e5fa8f90a09317a430650478b1e41161e78342a087139c2318878a083130c538503f892e3992185c30b0ac928b62e885d9145940f617e838ca07710f43928786944740ec2e985cf144540ee5d285d7145940e6231846d15f13ede2728fb6a06f19ec2a7865ca06b13ac2728b62928b40d45bf84c5128940d625f84cb127940ce26484c3158540c62618b78a05f241425f8906a05b38dc340502b8bb6151c2c88564a05319e432e502789a213244a25025891a10c280fc4c9203d233e26888cea03f134449f4ffb8bb63fea76ac5dd1da90a5614a863087f30fe43424c0b8b92302c6844ee79fee3b9c80f4cc18bae17ca3d3ccc10f4d408e1ff902187fa2d6a7e5cfcb1eb9401635a90050a25407e2f6866d0d69407618a8c3aa03707c471c50198d6e168c3495015879618b2809c3e70a71404624b8692a01f139c35a500d8a7e19a471c4fd79fae18da7f2cfe50c6d06ee24181ba98ab198c62a500b8cfa049c22b50078b2e1a32802c3d30bc218b2801c4910975400633486829fff0f4c2f086329ffb01040424ffb8d6e16743164ff988be11a45ae4fcb8136023c7e54ff78a8a17b42dd4ff5818e0a3a7f9c3e70c59156e391855a9fe317542ec8a229f970a3c7e54fef9c6a09327f6c0770c3a1c041d64fe78ad6159c2cf83269fc7133426884c912453f86020807e9fbf13444964fdd89a224027edc27504bd3f5605d807e9fa70c2c2a84fd18a8e16442b34fcb877e0f2c3194fc9877e0e3a27dc4e709f53f1e1818fc5878e0e3a498c45f12613efe22f8b5e9f7715042e48fb99ce6155a68ac5410b9234525decbbd0a293ede2738b549f6311b42328b5e979719ac5e54faf84ce08ea7d6c0c100bd3ea62e78cb8833705940cd4fa3882200927d0c4231f3f1c143d341ed83da077c2b34f9b9f1a37e66fc87f281bb069c06e81749f3303141fb4e4d8b2639327cac7c10c193e3633685e90d693a66606860f043e15ca6c6cde11b1a143c6f24b1b8bca17b458d4b998bca17b45cc4ae788c611b4573484387fe210c3338e989f17104c32e4c21984233ba74cce990d05109623484248f5b1eb40b045c38a8a17b42e14f818e4a10f27bfc3131d153df658c8b1c9ef7119c22d8af89ef307fc2b54ed585123b527bbc5f3187d3dce2a08f669edf199c63e4f6d88ce11a458f4f678cce38e27b2cbc3180d30763308c1c9ec311845944f5b84de18ba7abc46708d2116c57e4f558342074a7a8c5c70b922e4a60ec5c90a8230727a7cbaf0b9e2e9a5e5c4631795326e2688c9a91f7028c47d4f23806a3c8a7a3c3cb071d39660578e589c8b19b47224d3780c634da7a1c0a903692216337888498b30f0c62c42eb81860baa2adc5c90ab522362f2888c940f00c45034c09880230225f9c4bf17e52f062e88bc08ec71af43b1473b81621cea659c4d919653d060d48e6c9e7f1afc6ea4c3985aa30e241fc5c7107d1d2e263874a989b120c6264735817e1cd2730c6b91cc13cce032869500d23cca1c9c69502f2008477d80990726001a74bc5791d2d046e35c811a9e7b04046684f3b87a209bc04e4f39879a111456e4f3787b6144a43bc1cb0a6d21c6248848710ee0c544384f359c6a092a797c473085d3cb62428409074d3c9e0f885d710093c96134821a9e47107407942eb85d6074a790c1dd04313c7e2e785549e3b196c15e47ad8f5a058a78ac0bb01053c4e0ed820e9e1b0b9c4804f079bf6382c2db8dd08ab70c542ad4f038ba2172c2ea8ba49dfb13642184ef7818e030c2994eed8cfa19ec1a34b198bd2179458c4eeb862a2d2a774c7c30c1d3b2601b83791d9118ae05a862a9dc7077c1014ee1881212d276ec65d06023b6e2a7802490f3199c43c4ed785f61e6a76ac6bf0c653b3e2bd8d468b6707942d94ecd8d6e3b16169868c852b0a3c2ee82949d5f136c67dc6bd19f517f601580ab00a517ee2fd809b0bf91a5e29f8c0d0bd21a5a74bc64b0ca2195c0f38e9184d2085a746c5d50aa939ee2ea8e389cb3061472c4e6f89820ffc20f4be597ca1462736c4b102e9398e0578f629cbb1afc17947ab81461eaa6fcc7d31f21373e7048df90b6e373a296c52d0a4e1ab272dc0e902bd3966122807897d310f43838be89c9f19f41604e4d8a8e1592723c155033d39162f485709c7b2fc47c84cfb8bba1ab266bccfb0736335a322c4c10c8921e634088790f9d38ee3e8876d084938be2a085c90aad33ae2a3856699c733ac6714e278b5a16ac2a3856a9c43199c35a4e1389aa1ab26ebc5db0ac9375614482f49b47177c3564d8387fa107a6c0cc830c9e1aec17881491d5933ae10f8cea9aff135c3564d7983fa0a3a6b8c2230442368a6b5c5df03fa35a662b82aa9aa7177c2b64d4f89ae067a6a5c017003a008c71284329a9339dc1a24d47879e0d126a2c08f011a181269dc2fd072534de0528f449a6b079c10a463589623a1a318c6310d4e18d2371c191037917d637185f48d931b242fa4d238cba346e1e5830b071d34562f786f50b751e2637a87889a2719f432e4ccf8baa333a685c40b065134262a085548a6f136c29b4cd1858a3aa2667c3110aa922362e384e5111a190431f87b18f6216ea446c4e50b8e22344214c9b85d2326a40dc547103532ae38087a6979f))) (q (q (ReplayFast.packedGroup 6 0x40cc08b902b0102023c1a25105822e176c2b590f98cb242aa2d8d033022e40ac8828a9d0b61420e14d8d128b63105479e8a4521f61384870837f21f23e443e88ee5210629042d889c2a20b40cc2ed81172056005c010874f0102022c05b80b91a8a3b0c31986a90202066287eca3909ca28ea819d0330cb207f485550d98fba351c3184fcd89ae3f32819c5db022e4362810c12102b53f3620b816f1f9a422c2594fcd89ae438425a838f02de39da596cb2d20422cda35aca47149a11a452a44278c6e444431741178bb644147e88591022e1af40fe8a211f99045e88285db1fa2010c03590fd022e08f451091050a8e16442ed8fd1008601ac89084dd063610ac2138c670116023c05c86310c6e178435090650eaa05948898025222a05bc32e88f10cf240cc35a4117a20a176c7e8804300d6045c87ed0fd063607e407e50ed9c8244548764117a20a151c2c885db1fa2010c03584592242137418d842b084e448c5108c670116023c05c86310c6e178435090650eaa444c012911502de197433c89e910f2045c4ef5113803e07847618edd2226447a891d1232209449633d82a10cb9448e2ed81fd1fa1448688284990cf2151c62d804300d6001c17d8443222a19727e6c6371fae3f32876c0fb055939be27090e11cdd35c617d911499bb43b466e8d711b2d447e20490e0a23b0af4070865ca23719f47c551198ace19642a4854b0562445e07d8024a22b0a7414f8024a21f197c65c42a18542443a510c0430e9d27d64fa8a2108ce281287bc1ab02c142e685c89e4a1db43dc876511389f210240b65111878a0fc2887c2a3004944361e183f0a21709c410b416d89f2135c259816d0a020f441e18630a21313241eb8518a20f139c5ad5105a1fa0c6c7538346a2072a7487d8eaa95a32b4c2f68ad0a2030c6c08190ff908a0ac414e8024a1fb010c3c550fb90f243e652085ed147d43de112821f19c143d66788de721e7088c6e040fd89ba389401280fd0861300e26d8c029d572cbc7558ad4a1e307f41324ebd8cfa3af2877c101056541ce32d82b89eaf41cc5304a9d953a2a9c55b846715a92a767ab846b08d22a72875c1c90a653aae8758eaa9cdf28d434287d10eda39bc51c4b0f967e2d8422e8b0ea1db36cc6b88ce8a1d72b342728ad48d6b28dc35a8a38a1d3036406d865c981f199c60750e7834a1402872cec3032d438e3548198a1c3135c2524eab959a2adc7558aa6a1bf0f6486f4e0d87ae3832647cc8f18b9437e2e88c5ca1bb174463b50db8ba231f2706c30f08ce383286cc1fd0ad537e66fc8e209d271af426d81c91d2604041588759033d435e54b8465155143561ff84c1095136ae33c858e9b53229c0ad4ccf8a82333a6cecd9d1b5216dc6d550d385f60d1a868c5410b75400e33d858e983f124c60f4f958f423e5275fc677200512a625485f0981f19bc537424b981e092a370c6730d72124475f46b58cde13ac20086e10d69433e0478502a19b130c2668b36965b0ffc2008b2ca19715142de4b2588c62c925e5c65f17953b6e33c865d0a9b153476d5037a06e0092864c02304053b7633c8edc98e317240f88c70a03715042e4901aa18f118c23489f6a18b172463850c388e6305a3a8c5b50ea140a6208854d205138de20888f88dab1b5434241f3844607ca2adc6610ab531c63408e3718e11b1e7f586c709d94306163859b1cc912ee24b84baa17f1c8c60650078d6e19dc1639006a17b19d423f84baa17701141034be587b62f92512c47f0d21288e51185c70b9a17245124b5989ca139c5ac411789ca045a827c4e5209d42e62f689e2a16f15042de4e739ce634223c4c7890b7542d601184188ab7156c2f34ff18b963fc2859c7e306953eee3308fbaa1633e7c2ae4fa59f4a115a857c3890acd42b60478500a157040415850a981320fc2853c4111c81429613b8974a14703a415850058f2e1fc480250a184ee25e284fc2cf1f09427613b860ea137104432e50998bca412a3c1c2c71d5112a63c184a8a12f042c10082b09d570c3c1eb84671d5639ba802c66f09ce401216ac49705aa399a84ac4e71f19313635d845b08ce313457d509387b60f5c552509190621592847c2cd0d21423619085689f7b17cc7de508b87920e3a75dd04917e23aea2b9c7d70de615ca619c5db186542262a385688c230e6430850878bb63f42842c5db0ad92cbe2668b2ea10717642e589d0a1030c3c7374a018bb2172c500475583321d540ce4e4f824e393a83fc5e50c1941f600a8023064d41ee1878a9a965f13242618b2e91e3151c4785079870e210a828c5cb20a141de2e585d9143930066008682a0eb09dc62e5073950a119c52a4e538262394a7abcaad08da2a5a591ca5908d62932573cb231eae2b9c8394425898e1092591cb2320ee41d2591cb2316821194574507788be11ac57a5075962211745b15073965a1184578507187924192837c5450bc616f27c0cf810f3141b61c39054a0d7179443c47e580da1f925e6c069179941a60e2819f016a056a833c66b146d3bc604d808f0525099e133823481e303c477881b481db1324076506585fa0e3a831c5e51c4122361c3888c945b172c5164f31809a3cc2830c3db07ae2c1282fc3db07ae2c7282dd05b20bb2e242e68a16a0b7171c2e98a14a0b3172c2ec8a2ea0af17342e389d2a0ab) (ReplayFast.packedGroup 6 0x1f0c746510185360ae287ece25085d43ee1618ea8a1f30b9c2f94f778cbe0b9c2688f76a1db0b0c3ed50e18bca199c2a28f910fae1bcc2b84ed981660ed476c42f38bca0bcc13a904a9cbb0a2472e4be3858a2f8a86cc5d5174d435e0d08172a1a3079c10c41ed8056033c0bf80a902d607b402a50b986b61e9285bc50d1e851bee01586fa9dc3135477047538eda1d4a202c0cd080a10fa79bc4c91e6d409626e81032049429e2468c409d3302a40d98f6900a92fc618e8c32977b131c2348bbc8fe72fc434147298a7e173c3f887f30fea1e8439486d31d31426e13b85d3209541ee18e83a8a0a3318c11d46978cda1a5a72cc0311cb13f4633a8fd0a09f172486850338b9242da43bc6c110ed34262e48d08940f028c5034bc189922f02689c5df1a250ea626a83a89c5b19dc7164f29809a3ca2805c351005e01527f2c03b1d6133063308cc085030a1c140809c9faf130c2f34fd188f61a2a7e5c047064d3f06097829f05593e2e2448efc984f09ac6134f5f9fca18b27abc5cb0ba22eba761c26504c60a0411d4e93812e02643004e6f8256441422b4e478542446a6f1c1272016196c61440e78c9a193c0734dc7816a02026cdc549063615923a2c56d0ace152419344f5954217b455142db832e229c0ac42838cb2192c15d41ed9e1e1b6208bc2db1ead03f608b80fd03fa321c14184f503da157e191910089eb13742ed80fd03fa045c27a82830abe0e343a24d138a9607dc2b34b2fa06a441c5bf46279eba001a0f6c5db04c60a0c31381ed0e89189e2ed826300de09942af8627071a3f043564ad18a960e3247cc2211b790a0e2ed826304ca15ac141854b04751f9633e909a8e8b098c1328283047514de2738744884f08048764155853623e207ec0fd02aa11642ed8427180619547494427884e0552235d0d708be11ac54c41c59b4e34c41218dd082db017c0ad41558bb6055435e8e0d18061a547e585db000e300a0aac16d01fb176c0e2810d0fca14dc4f78117033e0c8c88081f921da055407e4a0f881a39024f7c31b0817102c21a49eb8cf23e2a2dfc29b148905b6706816d1e7a291227acd130a92159a1c6c5db13d506766e385bf1b3505b608085db13de0bfc08b81c515a2283c10081f9071a1f940ce819f02da0084744902b21b105b60d08ec31ebe13840b6887909ea178415f8630871b176c5e785490719283e2ed90f90acd27be7378de31c1a16440e2811713de0a7c153829b0fca06740cf90fb034213847af49ef8202045c0e28e471bc639bc2b18e0d0b221f940ce819f055a05440d082dd0c4a3cf40fc820121f613847af80211f9a2cbc4f78a0e9ebf3b0c720841521c139be6f185911c1a176c855865b0cb20a6c2b590fb061a39ba6f1c59103850e361c6838f1bc639da62dc07118b53ae60808eb89c8f04047238f849dbb1a541508a9c9d570f0c2804ad1838a383408b85db0f762b4400386ad0c4e3a54755902b1fa23a2417d8e409d573be475582ff000e1eec1a280210a923b0c87084e10a02420c87d4eab8202067274ac08901260a3a689c5670ada196484b832695a3176c5688d129bc703ec0b7819c9a270e3c2a48bce95a3176c3138f5f0d592a762078d128f77026c81941c589ba136c0e284279c1a2a720e2c1c51c1a2b420e2ce0d0d52135c26d87bb0bb6109c79e81c50f2218cc2f08de28f77136c2138e0d09ae1aa42ed87bb1d2a3f5c2c88f3d2221109e70684db09ba2a74706842715a3137426d84d71d55109e8898201214e136c26e84d70d4a1aa408b85db15a240ac2c88e89064e0bfc213801d011635c47618edd032e12641548e0495a3444c2ed86a909b6429c88185611c1a137426b84bd0d4a045c56888790d0a1f443b6907b01d2065c0368de3053609fc8278a0e9bc743f443c4ad189b6135c25e86a90bc218cc1e986850fb21c2c32f90b915a2144c27290511bc5444e70685db1fa2444c26e84db1539444e26b84db09ba3aac79e9112a0f7283c2728aab20f61092889c4db09ae444687e90faa153022c8545103884e351431750e580921592853c4d71c1a045c77c90a71f0a040414f90e4a14f383477c90a709ae137426d81170552065c7618e8920563cf48814ef9812e3be2881d0fd2205429e08b8e0d22220a3c04590a6a223045c04b90a78202135c0cb8bbb05611eee06387baa10335143e35033811e0a3a7f3c1df047138360e38cb89bc70b947bb4cb98d7e3e0a4f7c65f09ca41444f782e5197127e65ad838716e927be4fc8e0d13dd316e17e8024941f41dc5074b23859e43ba507c65f0d0a32e43e8876d05ca27ec4f89081141d27ae00a80231fcd194e0668114832b0a241324117822e1afc0ca85db09ba043435686530caa10d484b82b10ac607f4040874f017218da0cac117032a071c0fe80410d7e020405c82f2832b045c4f58195186127ae2ed86bf0d5a19442b58c5b000d22862db82328b63008c00f86951d86026411bce81000d045e03585db022e08dc26e810d0a6f10d432b840b081a39042b542db964611b435a427fa106446c853427d99de378c1118dbc846f045c8158f750bb640cc2d886bd1806194432a856b212e07e43a7823904fa08dc15481d4846f0b6c13f82370a6e0b741a7841d15da08c44f545378392228429b50cf8116433a882c3cd068916c688280410b62)) (q (ReplayFast.packedGroup 6 0x93e174807709a238d41274ee984ee3ba2900c6610cc62baa8ffc5d922c53e562e785e51f2a34228fec5e90f85309e61386368e67019c39942bf8a5e0afa8bcc04722f1394e2988e530a6947ee2ce85db0acd47de16387da941b0b44155864f0d1d27de2038c17085e011c17d832884ff0a6c13f49f58202058a4e4c9f513ee11a422d89c9141a447c4ea49c988b22724339859b1d3a275a4e4c45b08b247dc4ed8eb3139147de74f91f713c547e60f787daa3ef3a7c22c89d70b4227844a982d30cda17a43948f8d09c2378c4e149f788b227644fb8eb3138d27de50290c7223e271a4fac4670a0a11b41a689f508c227dc74f89d8a3eb3aa485dd0bb0fb547ce5ba8477169d432e2f690caa3e30b348f7c4831901367e6cf858ea3db116c86a51998992312230ac37707dd13a630d86150d590f5623683d509d20fe2602d1990256301246cc2e511b147ae17489de99ef05cc0bc81a9094933d667b839919e947a60398241033931963f18342931331948f4830f13111ea602387a8a3d30c5463251e7816e020a8f2c5e52065478e2cf8566a3c3107407a50b786a642dc7b491a8a3bf08c48374fa381b63e8a8eec4f1078214ca6eac6bd059e07446ea51db853640de0aa90369c27177470951d997b207f48da51d781ae05d27eac03f1fa9475606b81a102e9474e3f18346a3a30a647d951bb83fa315e35591bb18ae0ac28e7d115046e1972508c5d90baa2842793c01f0026080a774c5d30bd23ba479351cd87b618326e2cdc51b5a08846834fc3892e19dc34842298d063f0c11451cba22a0ac28e4c8030ad1471e18a8e8ca11b151c2ca908ca25344a48764e4f85360b1408282ae9a4f0b143ed4d258536393a68ecdd105c235f2635c29b21da0b0c17782f118d60ae2121c2431a4e347411f8d24a38b1a9c1774b5996b22df28e1c64d0cb60aea8e0c28905dd46fe2ee83f28f87173c29f87c2a37b11dc60b51bb86360c8c21690fea3730a7c07d8c2e9fdb0ba42ec8fec9fdf0ba42ec807709a23fba837c5c720dd46de18e84330cae30ca8dac5df0ad5438e87182f4a1ab0ff418a84cd083d1d5600980fb0ea937260fd810f0561369633190d49b3f196432582b88487367c6e482431b49367e12282411b3d46ce354819ea3631d3c00b8fc8a34b02c43e5428f84d23e4c87d828e9e4b023410a4aa988c611a455442a5854a469277ac1e51f26098a45bcc691f26164489541d7a1da3c92016c1d7005a3bd20b3c05f116e059a688c2fb1a213dae0638f6aa35f16142c6865ca35b126c74351ab86ca1e6a7b5c26b1ed546a60548054a26f02ac89b411d8186047277acef500ad469e1b68581116e0d128d2c3011771180e046808f0c05468e047805e825b04b402f51a186c23052688c35f1d9d32de6888cb6a33f1124221865ca33b291451a8469147515d629f8574a337115432e51998cfa115a1c6c02303d20e341965197819a3ca28cac0490659464e6d38dc1044233c28c8c1c10a65307e2ec824c982b00f402f4be589b6072460f488b858a3052441c4c917c921ee43d845f08d2222a43dc87b08c6220a8c7c3db0a3110861fe845f0841343e035806f00da01dc0b48d0ea31b0c74797518b89b2121461148978986132444b4789890a3bf2253c3870b961e24253518985a628928c3c6631f79461634a84d30d5934563308d14a30714b431b5181990e3a528bfc4d3096545f60c081b4a2f700740088328a2f310ac1955177881e127a8bac0950126180424e8604a2e7179484d51718c9e0aaa8b7c5cb09a217ca8b6c66b205b40b4684516b8996131c492502fa05e132c2628ac2a2d313242618b7a9ef3177c1918f78a2cf098c8b2c0b900fd458e17484cb0be532c623c84ef0a61082e658800e83af075c110820a995717541d78cab0ab945860e58534a2bf14fc0a1500b815a402a739c5c91ce5309e613862c87d70fac31b515d9eea056a6d5cdab067216b28adc2c7073930062a285e318013f6e1168fdaa2b30f6462e5157888a0f8a8aad0e9004930ee61d8be08f0300543c05153807e0212723c29d055536d62ef81fd19d536662ef856699c7391c0124c2787a2309a66fcd9919c6337a6cccd99044608846d24d999b3208946da41b78a1e06da8a8c04b01563faa709c6951c2538862728e2081e303340784dc7806e371a8a5c0410e9d359e11b82fd000d1c5620087149a23452c6b38d10a29f035c06d84b4a29b137421a4f2f880e3cba8a5c1851a2141ce32690729ae7019c0328d72a29302c437b514784de08ea8a2c3c10691345e33184cf0be5344668b817f1a21359e0c18d668fe71fcc3095137805a44da15ac02d00a9086e10d8217056a079a8a1c02900f145060688114a27f03440b5513d8dfa03d289dc67f0b5944e62448534a26f08940294ed786b63b5a89ac02900a944ce070812ea0cb0efc83251319d9614ea897c5df0ac944b635c853a8f2b02c43ca426d8a8e164c2b341e583ca09b410a434b878e0c0c1a5512b840e44a614d82c3008a0ab21d0c3a1049d3a5e74b8c690ad5449e1de83b70a25448e2ee825e9fa31ae47e84a258cea2892890d115004a03dc156501185a61adc80846d587fa117c36a511f85362f8a88dc109091a10ca889c10d1d51444632d864f08ad441e0868c40a20717a440287a1193b1f0464e47c38c1a) (q (ReplayFast.packedGroup 6 0x2dc6c78d51016a33b4015809f0116354406682ad10ca35dc16dc17f1de506b605a837b1bfd063e31584590222396a07ac0bd05661d0c6ff403580ca00d479186f90b6a0b6c0ed8dba81e733b407a8d5100560ab41598ea902fa04d4004818f027a34b46fe80f323aa1b6477791e11bde01246b840f59aa233b40158ea902fa357406680f501de35dc37c8f1b05b606b46dd42db83ca0a3e1708dca81eb35440be818f01ea34b2004cea9026a35446bb80cf00ca00ac02582ad053e0acc0f0817d01de1be4004809f014202ac6968de1008209641478251004a36ec6e582f7193100266a8802b02fa35dc06780ef00121b74754813500a20ab414f82b300aa014c0798dfd089604bc09e82db01161d62079c35301e601246f745fd9a9e069a07ac0cd006203bc37c8f1b0225014e15682b303f63aa409a829f03ea014c6b8830f1bdd03ce1a98d711bdd014e6a8823d069a2bcc676802b00a603d4079817d019a033c6ae890f1aed014e11e834d15e633b401586fd00121b9c36e80531b1e17f469680a100f205f40c190d71aed17f611e834d15e633b412c8de1144e17f2029c0090dba1bf4373823d069a2bcc676802b0152281c0298d2d04b2289c6f04af39eea26146968d8f140e0614018913d0dcd289e1118dff1b76160410c41ff8bbe167c0ff8d1310611d4e2ea85d9144d0d5e22e8e8b0ea60d5a548c6610b9e43e24fcc6611ce5191632287d0885f101c8de8477020e0bec21749ed878a0fda4c2c0bd004d22fe2e58b4c83ff07fc2b248918b923dba447c13b0a6907fe5ec81ff0ad9223668990908f3b02843ce487987763d8a322c76d0c89129620784a48fef2ac42f68ab28e83103c7aa81d309ee12d2252c74109491e6654485c915211d06207832f121e1d02392c64f0caa196c82846c999ee12ca1eac29d07a910f620084eb0879144e52584e38992139c62443d590f212242468477091e0d0c04a81071602138c57f845907aa0d0c0478095068e41143cd851315ea199c3648b5d16a641fc5b046c9862240b2289c66706860f340478095068e41143cd83e308b213948368513111a2bea289cb531daa2bdc4f68c7113090f561a3856f15e62d7c57c888f112212fc33384e51d820f52271c3470ade0d0c1d88459083627e446091f3163e22fc5ce8401097e138c337843d0e0e1c943fb8799201e310c28980b107be1b224fcc3e306860f345e9879b08b22c1c5e989f916c52c061f18343079a2f4c3cd845916022c145f48b5909ca0e1c70a83d715312fa625f8b5915f213947db4b598cd610042718be8960b27e420084e3160a2c7c8cc866f1f0127e64fc8afd165e4152582c4e316092c061f18343079a2f4c22c8b01173a2d8c583cb2f160b19bc38a4b0195762bfe22c8af38cd610042758be88e2b100481d871490f32d6423b848d0686025408383e3079a2f4c0478347208a1e6c247848908b221e457f8af3160e19ac5828b0316a62c0486281ef18622a6a5a9c6590c9e40ac84380fd0b22176c191807f0b1e18c41508ef5051d2c165e98b05160617948308e1a90f32d6423b848d06860f8c1e68bd301360d1c247848908b2306c5a98b7f17a62dec6ee887920d62df243ccb7b0b22376c43c4ddd96f248148b64ddb9c2e16dc11d8ddc983711dc24683e306860f34247879b208a2d646ed8c1a9f6f0f5c1fc4ddb88b21a143ec870b2331306e5e9809b1716376c1eb8c1b1c29376e1eb8e1a983716dc11d8dda96b311dc246834307c60f345e98347091e1224597866718361cd422c907f16b23edc60d8b2f0cbe1cd434287d107ae172c903920301fa24d426890f8a40f0c3481592049f6f306c333907f16b2116434287d70dde0d5c186902b1f6d41fe1ec85c708b21a043eb86d320fd3ede90283111f6d48161888b78820f03e40838024a4072de45978b5322da2dea80ec5d5203942de01790b6a01f19bc807471589861c528a8c06722a13f3600f8fcc857f0d8c15f448789b2121a2fac48d0be9394e35d8e529d371b0474d4e138d7e384a7e1c2cd1f85478e2ed91e2825b02fc09651d5814244d2891c289224506562ee819497a713545e94edf831a47520d3c1a71dbd447605d8a8ca1bb19a486e40eb8cc603aa857c2a32239156e2ea855a9f9b004c7e64a9d8d2a2a725eec4c917b9102e17d840a857f0f0415f473595e6139c57f411985f61aac0af803d06c202f41948e7f0132074c08c8735215d474e05b8a8c9d630114758517d814645f28a1c24122853e260268f88a39b09bc5e34f1d8c9a3c728c7c64b0cb219448e94a0d8d76283278bc2fb1e2d3ece7d9855c9877132418a84691875308e08491bc977b123461147338e660b8a4fbc4c9231d11d623a89f6880b085c634854b0acd0fae35f828d0bb6167c1f542098cd611a42638681177a1f443e787d90eda1dd438584211b061014289803501de02c437e8208a293166c64b5025881240922fac107063e10ca1eac46d0d0a1f64385887907f20f5428a85f5229147062e891cc8e5319b42f487291f192f9e3318be6890f121c2185161862e10ba254c4c502d212a25facbf50d0541ee242907aa03b133480e4e9b89b64582729c6731d350e9e72983a6a07f166c81f4de98d7e4702699cdd31a6609046f44bab97562eb42f68bae975717942f48baa9c6b0b1489081051d51) (ReplayFast.packedGroup 6 0x10d238ac6690b8e178c5fa464d89a23dba305c5d5187516362ea915e8ae719cc3474513a00214fc2b944f789b214c2255c109105d10f617282e711d110a617282e711ad102e2b185ac87ab106423b848d08b20424751865b1f16193c61c82cf1d520f5420586a909aa0bc40d78c0f08522cbc5378a7b0e2a2a4a214c6850fb21c2c2148a630a2629c2214c7d90e161f3c3ba8c43087a299220ccea30cb604241678ea9186210cc20c8089026a057c1b08026883304246188ea30cb610cc0248431059e3a9414f8c4102f2193c61c84190852009418d84ab0d5216b417782511a3912ae0248de90405129e2ec910e885317d489083170bf9106614e8ea286f7168418e848b0d161a9c354875e86d7137421b434b817a054c60a84368653192c326848b17f108fe24691b6845343a42148eb0843b431c504845f13f507166848c45209d067601c805e82cf134c26c84188283393c02f412d893204665738e04819f059c052803d06c20bec067805f011e052c0ab834504520d0a067c2fb06c200f40678119025a084402f8089023e0092096c03d06c20bec0678119064e04b41a181330282026409780df226610c435291ae825b0d8409680cf023200f40b380a506820ca208cc36105f6434c1a28455089e026c0998127043a41f40f386a52379033e1b082fb02ce0294067812d0696388c8699105068a392c04d821d03d241f420384771d4e115c08c814523ba1e043158d13033a07144e6419d85da36344e191e9033a08fc68c41199d4e11dc8de8c7f023205721a5c361019e04b401e8167014a468c194c2fb064e16342c58343080e11dc11480f91ace079c0128c5b00de01ac12e82431e0e208a114c327182e1aac6758328819f00f41b0805f05f60d84776803d01120a8415d40a583ba00ec05280cf00be023463086fb007602940ee860b019d02960b380a4842b0194798417380da38cc20b91d6814b029410a814506d6052c253822903ba3a4488582171e4204440848101054e2f8c07b809702e612ac1b3834b2386026c27b837b1bfd12ae10a81dd06c208a4790814b014a0444141810118de3a4401d84aa8453029408886fb042a052c1b5814500a20ce42538f9305da07bc102822886d7053410ac21506d51cb63308663168d1be62ee87628dcf12142c4c4d9086d16167128434842b0854162833905a60b3c0f7820500a208a66078a450452259a170c7e519c508560ee803b055a0a6c10a8093046d02960ee803b014a04cc09f86e7055a037c14d8215026a448404b833f025d02960b381dd014a3c846378217012e161479e81bd1ab60b846ab4585814a0dae6688f20814b077401d86fb042a024c0528151028a0ab411bc333222902960ee83610df63e4c2da803b042a024c19c85fd0136025c2c4836b06ce16342c28333222a08dc20b80a50a06057429c82d3233a1be22c4c2710b120bdc3e246fb8cf60bda255c62b1bae12ac10346f99aca1acc6b146e79e42182e0998cd085ef0b1417b44178d2a105a2fece252235105e32e8415882e1054012430988d2266a0aac30902a916e622f8469133d16d616782ec89ef14e48bf8502894f39947e18f2086f7379c7058e050c1606b2197c3b70c160f8217bc29b05750b6e26986b9081e046c33a84ef111e115a147c4c30a8a178c25341f38cd230020e7c4c9119d03260e780c883b70fb431941ad9c522e7c5bb845b16a1068e5c984e716d1063e0ed823282e31684512416786da469c2c0802302ce023410b416b80de3cea09cc43b228103ce045809907ed03be8828e68819f3c9402f40a580724552029c17109ee0cba027c4d1099a244a01ac40f08ad00362668fde8013354400480f3121e35dc06780651d520acc156813503c20a7c0068de11e9a09447c98d2d1b9636ec018818303b6013c0528053006a33b407782f7004a01246f780f5025e112c37d8dfc81eb025c04581a30faa3be2077c0cf00ca1d4201acd5101e600244878d7700ca033c75482b3055a04d40068de11e9a34b40c18f931b7609446e581db009e029414f81e10c9e196c64f803b07123f940a087e905ee37f441880351bdd014e0518052814b00c411e81fb222a0bdc2dc86e700f2281c029c0a119da04e46c7400d8566354400480f3121e35dc067805301ea34b40188183014a0b846e585b3178e36ec137804f1c0203bc37c800d176605ac8d68df680a70acc00480f31aa2014c4878d77019e063c67681391b1e05fc0578ef305c200c46e582551a59063e067802b01561cb402a8d8f0db23bbc07781831a5a044e05b8fe081e700240798113016e3f8415941139aa234b401880f31aba033400481130e063bbc07781831aee435c07182ac81eb002402081f300f903ce6a88d5d1b1e002415980f31a5a063c6fe81ad02b103ce018818501e900266a8817d01e6363c1478d5d001234b401880f5814603d2004c28f00120acc07981ad02b90a3e079828f0bfa065a147c2ad053e327c15980090cb6193c75481351fca3dd416d8d771b8e095414742db8662229a004c0f31b1e3aa40be8d5119da00ac05480f51aba0024459816281eb033477940f381ea03ca0f9cd51193e023405c80b7016a37846c78ced00560b6c0be8ea9055a196c3278d3503e636ea16dc0b71b1e354405a8ced0056027c1bd8d5d121e35dc06782da86f7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ed617382e511b5239617282e711c93eb617289d89f5323ac17489c29f3f276c17489028abf32bc2af4f8185ca27927aac9d905d2240279dc9e505d22432798c33f2229316e8b48d09099240c2204c409071e02640de8c5a9e4b28f42eb89c29c3b387463b4f23820e32ca78fc1ef21893bd659e84cb12513bce6b88eda897f12fc26589369ddf24242658ace8fab1f545c84e9b91ee131453947898bca327218fc4d1098624e2083c31f062e041c71287888fbf197c2f38c7d0e4618f4335855514cd0f163ef83c49c970b9417388e0941f0b9c17288e6917b0b9c484487789ba392a3eac4cb128d043608687d5229a080450744a9917a30f4456436f90ee0dbc74d4401880213ac2544e73840242326b1c4d11ac52a0e3608fb494af295c7398a5894af11a42318a5694bf2a0c2348a5e9873134461c48cd89a2130c4664d5d899a357276cc4d1099a24a261cc4cd18713a8e2668ea29d83172c5b940d582c603540b04ea389a224aa1e2c3c50c013a4618e90849d1b38947464e8f863e011421b4e8d891a10c42469161020d3a2e2348463165139ce22f8a649cdf07fc0fe8e5b01ee0ac2719c4cd1c652c967fc8b2494d319a45344e5b8cb20a7414f8c33906230ca725c10d218538ce26889249abb13444934a7f9aba24224f1c2e505ce238a485c90b05d2278a52eca7f08d22972714c1bd0559388e7e68e409c37133451a4e178992133452c410b85560acc085911493f727ec1584e1585ca270a47ac4d111e937de2668fdc9bdb04248534ddd837e05826edc105222923d626488f491df133426888ee99ef133467b4dcb89a223da6cfca510b9a2712534c66b14d136562ec85cb1451363e0109120874f13bc1d34c9f993e097a6c6c0b704c1361e26c8c22941f07e471247ab89ba04344f787ab141e10c26bbc409188135962ec85cb13e5013e33f804e92771344261893a9ac7130c49b4d5d85d227824f3c2e513cd274e17289d29ab7234c17489629aaf0b9c17288c69aa31afc17782f1037e0a120a7c149029e0bc24f6cc6f13d9084610882b8917f174445f4041808201140cf4cbb880e151c8414413882632ea69fc5d913cd34662ef8bb69a2f008471a4d0ba262058a67bc4d1119533d62ef90f086130c244d845fd83f208042fe488d8bbe22324f6c21704d2097a4c9c269018e0a4a3efc08d0fbd16e62dc8992917322e44f647458ada159c3a28659008e30ba671ce510c61335e2ec89d899ab34fc6c381811b29334e18e905299970b2409182b68bf319ec2fc82130b1d2aa65548abb08be2ab2660d0e902bd24c64988922997719f47374c9f9fc2098264dc3d509313266720854904fd31c62a5810681df1524077421b84d2086a46cc2e711b1318e01180170405316e77083c908113126178912b188704c415b4c3b82ba058401c8fac8d9340e458644d585360b0c876912b0571102620484d509671b2406b84b29873130c4904b39811642b253aca7505712c965928b389327264c2318994983742ec1564c178d7a1aac28d862c8a4f1af435585270c592fe633384bf09ca3a3a0bcc0d702f12bd616191128413139c104424f8bb2093a579c0e919a12bae26784c1126d2ba633d826b1b3d220e2e88882949f10548ed491b88223b6a3d3c7a71236244a525c5e52381291e1ed8c9a92d3013c52a43a7880e136463f8471074d246e3d384cb15d1013e519804f149e0f544768a47099e305c2ea8f6e809f28cc1ea804e8d6b0f4c76a404f923628cc0278a4f148e1ad45268685098e1f444b489c5038e39724b4c2e51981246e51981cb009e293c3338e5d138a25a480d8a508e6b1cd427284eb15e9013e02783d5146518fe3608cca809f29545238a4b17f218fc027845f08b2045c52484d309de1fb418184a4809f480434287d112362c1457789130b9e013c87c491b95d6246c5798d1697f3292c26b8bf908b228cc0e38101059e067c7ba816297f3293c5238b058cce2c12529c2cf17f9292e52a8a3314a62fe45254a5394a6305e17388ec94a7295431f8a3314960b3c60b4a4ba402294c5278a4b1f51305e22c81c7020243bc0b1815d0712069c871463f8c7e2952600c1ef01d230c231fca33149e18fc5fcccc9022d2fd687c87d09497291c2608a4a8c7f291c31f8a5297d3136c0e4896b03323dd40d3815a8473318c11c41438cc2050a5f1c7e31cf12da60f8900c96c7132c63e4b61858a2d723cfc79f0dd640ca445c10911152d760848ea896a72d4c5accb5907320e546944b599bda0e7c69548b39166335c1ca839f19a92d4e6968b2f9bee0e6c6f74b1789ba04343d5836b1dfa01246854b158b06351a041c0b9010523fe47f82e913ad2c1e17388fe8f4f133c26389188c7f1a7418a8b050c7a18fc3d38f1e8c17133418a860b0c7a18fc3d38e8c960b40745f04b018bae17244f94aff83de47da0e2c38703892bee00f90b495ef0b9463e4af38ba2175458a4435821210d23e1c3db062a1f0a538caf1062a2c5a513d1c71f3e4352504c109188127ee085911691d31af47f948cf8422400a459ccf519a5223e1fe8be68ff707f42ef87fa905f139c79b48238da63b6430647e58d6636fa3a1c74305611f560868bd10cb645323d5c10d17a2196c21847758d7e32ea3afc0310f551d66158865b1df91c3e26a870e8ea31af465d47438cb6) (ReplayFast.packedGroup 6 0x109e16784270832332458f8baf173a0f7c271c3ef1bf9109e167841909c62c7c5d787150e1e11f45ce83df084e2c7c5d78b9d07be1fec517894f020a0fbc0428c748e2b0b3c20c84e3129e2d3c26786630e2a2c7c5d7847d173a0f7c4618e431eae26fc2d585470e420acc0fe82e720ea28ba390c679118604140a681d51e62197238ac4190e1f332424c44e388322c7c5a78ba706260b3c2d683251be51066271848f0831138e35d82cf09c6399c64186158c9e053c15644e39d3e1aec16784e31ca63a7450685fb0c9e381c15685a70ac614847be860ba28a3082290c1451945138e74f86bb059e12544a0852109c62c3457c8aed163a2c4c2e784e501d21e0c52844e587fa207c5f344e38d761554290849512823a7c16784e3055a0acc14f81ef01e6002427283df16be2cf45c885cf062642c47bf40f381e60b7c097815907823e62290c6bb059e148448e8aed163a2634331814f056607bc0fe89f30ae309dc1274555829e43ea290c495059e138c30a800907b2139682f8b9a89c71aec0a743578cc617bc37683130aaa190462a434b95c62b841ab834b05a640fc56d85fb1eb2138c56984e5157e116c2738ab31c1237b427c44e595a614840b886a915ae25f4394850d0a1613946c98e01159203143a044e39c5a2902246c31513ed0d2e1ab8ae115460b4c1a58ad307be119c5598109084f0fbc004434b85a6116435c8e2d02363a1455f845d156604241a5435786ae0b4c24b903f084d0d5e1ab86b905a612543478673084f3d647ef435795462b8456983df121a132c1f782d3001237f4084848315662afc1878356884b178c2b841f38992130c2688934833f134446d416d955e117c55e410d89a2130c46e40eb95d62cc4262892480f729040b685cb00f6199c213407b821a03ac0f9867f00f6212a075c0eb02db13340b68a3481d707cc0b6819f084a3ea42e58a3501d628da212ca3520ce1092213c84118f91096212870f146d067e0f9810d0cfe072426d81010dce067c6468459092603f421390571c2a443a0b6c1f3021a05b430584ab0b963dbc23bc4d1098623ca0b6cea702d907ce08681f31c3612f434c869d0cbe12242558109086e0c3423b8e9b1a121c8c57444779b0e20ea212ca3508be28da0f9ca3d03e6199c6058315146907ce086848909b2042421b830d1b0e172c3ef8d8710762102086c47703e612f470b88f5091a1034081810c83e72c1c27184770cfe109452b81170e423ea42ef81fd0c8e0ce452f8a5d0e2a07ca390ce150202403a212c6851476210423b8e15020219fc807823d02fa1f6438587d70da61f443b687210d36138c51a80fd0849138e583847709c6182e44b8fa889c7040c3058e14891b1324820447788ee28ec51e832f146911de4f78109091a11dc612830d147a199c605448da0ce12342714b078b963dba4f7ca3d14760cbc51a8ea7146e419c2318be1205a0c4451949419dea131c2678940821b04344f78e22959f01bc0358cac8e1f2fb438749f78f421db42aa8641084525ae037806b04c524c67ba8ce0914f2194714484b88fa072426d810112d606646e3815b034e11f43f684ef236243aa03dc1fd190e177c23e81c9237204044258dc9215625ac80785ab0cb6195403d8ef31c4d1d7e26884c3120910964fb909322120c3c1d7875f08491b9e0e4810112d6066445386e722b9225e084860a909733ec0808be517d1109e0fe91b900f6472c17d84268e1f07f43878d82907713642448109195e072458b819f0332041c6e38da88e8727bc3a1832321fd1036223889686eb2de4262893e86971364244840d086e0dd41a5475983fa321c6b582ab06320c8488a470f88420c34074870f23690d2e26c8489086e10341a58d0a881b122477e816302be10340e0812e8e1f1964617460b9262321c0fe860b185e27bc191911489c7138c70f8abb15322af448185c90eb220ea271c1090e1e387c271884a8e1f40bc387830d18163bba425c5cb1c39138e34087d90e161d6456784e3153d1d6634087d10f42333c5834647990e39ba246c6830fa21e143d0865f021212346f68c911c5e47442a087a10c8e34241fd884a8dcf040426d81c9033e124c5de41078dce041c0fa8758977b056c8078dc682db136c0e4810309122ef40cc836b114e0c8c834816c93bf0b944ef500f990e07f48dc8c2f0cb20a74782c83123692f865f09053061a40943d087851a12334c648cacf157a324456249f7909a213c552909313ee470430991271e09400e0fe831d0c1533ee34a84d319f53fe688a82aa9f5f098c7d782649fe70c6c88a4fdb8b3e03f2392c72504bd1c567ed871495570e1c5554fed93b22ad48ef8ab09fbf17ec7034e918e4a0ac26e4cc870bbe159c32c9097223107fe64391b903fd2ba62688fd711e521162e691628c17211421391b50cb23722077c54701dd11ee1348ae8865f11a430541db8d7a076a059c0b3065d0b6e23d82da916f02848a1438d83ba0e322afc289116d07ce2e381f2836f02c40db410d8abe32bc08648cf8b3e3a423d5ccaf0f55153e2a788ce865316841944fcd80423f32396c65f0e593c660258f189fbb13447f6440584d210127dbc0af0dd10e3600a838c805b0884016455b899a156a498cc872375109e64391d88217109c08547998f32173c2e38a86923f24c42348463123d)) (q (ReplayFast.packedGroup 6 0x1c8667c83551c1d1c3e62b87428df70f5c1ec89b0870b013c4c840d581aa0404167838501aa0acc1c481c705d90e1606a83850df603545298c9a8df7035432ac2cf038e27d2310ce111c320d446814615838e3e0a06ac3d501a916de1f78520867b0cf4705457398d20bba19ecb1b1ef90cae290896885ab1aec2b941cd89f20732143cdff1be60e7c69841cd8e6a380a096c2d11b02399a08cc2d122e2320a06ac0d5059e046440f82cf0d7e185208cc0d5025a046416786bf055a193c76682d482330b3c09685b7039a05240df87fd023104b616780d50d7e04b430a881e825b0b3c06a86bf05de0b3c19580d521da082c159810505560a748908655025a18845ef876b050e05840df82851ae20cf46b485a8850f0b3c195828705650cae06a832b0abf0b3c400432b825a0b3c06a86bf06560b567548cc905e212640df82d48657035416786bf1f2e0354144832b0abe04b416785b703a21e9c15b8a55138a23b45268a491b3e0ba45e545b799720352195c0d50c520a2402282dd07c63d3416788b306562d6459744199f2e0ada195cd2906a234b216ec5630655053e0518efe825b0b3c06a86bf025a0acc0a78a0c825b03542ce8597025a3a743278ead008a0a4c1018023068d0a4e1678de8825b03542cb859d025a0b3c14387e9002e0d1a143c0d50d7e053a096c2cf1bd20352079c19d0565035616780d5103e08e406ac0f3025a0a1c66489410e2a035407988e5186203a4516910f129e2dd45a783fd0fbd035607980d508321c5445c40d588320a1c09682cf0b5a16ac06a8721037e0a4c16acfc102bd0a4e20c82870b5a16ac10081f901e61c5416e829281ab1bec06a428781e619fc16a412d859e10642db870f19920a1c2d6812c850f3e3c14e864f0caa0b3c1438d6a8e1f10642db81fd0b5a236c66485b51e9a0c9442245b7859e28347338e5303fa169a20cc4190e1d0cae864832a88331164079841888030b9c200457f859e1482149c2a701ee1d72143c5df1d86010c54691650fc2023439242738afe3192079c0f3059e207c0798239871226142da40f381e608e4167867f199204b211cc0f30cfe0a4c0e88ae722760b3c13982b301d23f8c3b48239238a33d46b48a2d061a199c63b86811c763ed211cc29303a203cc33f827322763f8c57382cf056605240e682ab053a193c32a865b0fb63eac14382390f7a28b433383e318ee36742db88f91aad0a4e167827301e62434167867f09320bb417886a70f3109ce079883b04e60a4a08cc1d102310a4e66482cf109509ce442820103f207f4079867f0b56244c0df81cd122a0a4c2bd8581059e3f9c007827322420cf404e4293922a20ec079867f1226074457382dd039a06fc44285ab040207e40fe82cf0526024c8908021025e057c153875c922b03cc33f89130df616aa489ccc912251c8639082ec92272214079867f107603562d58201059e07e40b182a715ce0b7406a875c921b1b0417848db83a2126457388b9859e3812442ccc91109059e0b38a82910b0b3c41d80f32276212e33f8118908b2b9c6a08e11073e0fbc70c483b81e619fc38746fba1f604c437d481f856600e40a2805f017e16d23ccc2b3020a0aac14e87db0f5a1c84045807f1d851d762bf87418fc639dc632472182c203d43d6463b8cf60ae230ac985194516de6728d050b6e33f2305c0a9037115560238049056514866ff8cf106a237ca271cb6b09d62e12260c387135903ce66480f287bf08c4502434b899e130449e4287859e35ac2ef81fd050e2a3483e8ec281e70b3c0798ae709320d2c1ef8afd162217942738e071c06109e74983d10a010f7e1a5849915ce179470388b907b237f21a5c49915ce2c845cf8b7709ce380c59c8e5f07ae37f2079c2cf0d7603cc74e8a0d1ca6193c0f785fb055a14841a58b991c0e32a46798b0f0b8e0f7c3d38b0b1232440c3c48b090be607f417489f087bf0d4c8698df486970b3c35d80f3141a3a7432782ad01d2394c2fd8e670696171c1ef87a71632381c65485a703fa27247ce82750c1e1f0442285f3122a221448943df87be138c2338461164e178c1f78e0086970b3c35d8a0d1d3a193c15685211ca6399c1a58aef16363134703434b859e0d2c30585630b4d0d2e2338461165503ce35d85550d760b3c1a58c97029e0bbc15682b31e9a0a7c07980090b260f8c5ac80490eb90d2e35d82cf0c2a1aec167868d0b4e18ec0a481cd056607f4177829301360d2216ac34b084e1d0439082d5103d1d061ea872105aa2d3c5ba845b0e810b561ea8e9f19920b545cd8b7308b62d3216ac2d50b423a7c1ea883b0b9e1e645c8483b88b228340f782d50b420b3c81f86bb10762e5c8818b9090770b3c22c83d512823a7416a85a11d3e1aec3cc866105de09d433283db18b91e665a1845b16cd1c863cc8721103f447c54947998e422dd41ea8721169e0ff4331894f175e0b3c3cc87591eae26fc51782e904ee1f7c07482b303de093a3efc3d5169e133c5f347998e420b3c7a787df0f32253a3efc0e91d522a4a3ccc3d5169e0ff426782e717cd1c8616a84970b4233241ea8941059e1aec3478ca11d6a3a7c17881af0cca29ac540879909f5109e1a583d5084e1c845a78f6d0e8333245ce472187aa3a7c66487158e2a2be4576845b16191c5638a8f7b08ba2d7a38acf611679) (ReplayFast.packedGroup 6 0x8ea1d3c3a7094a12fe00482cf0eb11296693807a874f0e9c79e90ef059e01ea23bc6590a92152c4fd43a79a4e0e9a214c6bd23090eae4858f3b21c21caa1d3c3230cfe0a7a191c00f00f50a7e14f8323075610a425286670baa31f423b88ef11ea1b041d344a58cce392c6e58c7d0bb2273a21ac5d513110c8e14f83ab064610d4214898a886b00245168e5b1f1d0eae46c89c311d6176432643238212315c611429f87560a7c1918a45087a1cb43a9800d0c3a1c146188cc901d21f7c5378a6123da2a12212c4d309690c8e1ea8424853f0eac21e8963053e0a7432c8323001a10940048c31059e332411b88311cb603a42b584bf11f22eac54a84a50d4e16f43c486ea884b0eac522432392c6196432d83230ad61aac21a43ab884a26344c78c3101d20eac3338982931f33247f1498d8756109479288d9131723bc7b749898bb22572212c3ab12c6196c1ea81091f16236479288f51edd0eae4b1829f053a19644c4807b00120b3c11b88311cb615ac51684250d4e0eaa4c4c3d500f5260e34187d11fe231f47da848d1c9525f66d88da10442339a4b4cd5d1d46438476c49639f1e221248dc59f21091d8e48d89808e4f254c2e6897c83d307a45ec8093042d063e2ed859f0ec50396393818e81bb039406e84569287235403b89649237246c572410581ee0414012494184ee09223cfc79f1c5d1d5626b816f0ea916f677285f30cc618e45a783df0b7924d61ed8b3c8f331e64887492d8b964362492c5d50ba226da3ccc79918f924762ea8ba0923709dc4f4491989a2130c49e49158b2a36d2489c2e7128508de73982368adb07c414043eb8512177400481fd07d6167c67a8a8d0ad9244610c8f211c8d22e653088b914dd163618a858c884b3f8c534842491f323e44d248db9f7e2cf2375cb75173a116c5a744a5897e12945ba888f169d129625f84a513aa236c3758b4a884b197c212891f17ea1a0a212c6810fae1bcc63e8a0f13c623942a28424921b07e445948f98b72223c4ce48ed8ba217644b148db84ee178c30787c11dca477a45cc45b150916e62dc89b3134a116c4ce48b397b230ca442c07b148912fe2ec85d114610dd625f83749097253c2658b9c908b0b9c488483b969e133c4a7481fa046108a400d0bf0bcd1bae2e986630be21bac4478b7123be2dd23fec4d112990e161c28a708eaf19843ab47df96d62d1c3a58b948f5b281403b892c8aff0b9c60e430181fe043c01283010afd1e9e7aa845f1f3d18f631e82808f3319a452e41db9a8a076a178c2f113d11d7626b8bba8e4b35742f48ea28e430c547d091c68df7134403b8f348cab304c8a2862c8967453c84584b28b6f043c146457f821e43f22afd0f70f590c8e1918ff289df1f8c73b90b2894b2d444478b7687bf0f7c5a7448f8d2a35fa218d16704bd0e16188830f168d0d2e1a58b37098a24b21a0c4ef09490cf62ec8cb4867708c4414432b891e10c4354868e85eb12d424f86ab1f9240541c742f185d22442146ce251e450a063308fb8847321ec44488a508b6225206acc4305d9002616780090472207c004c009059e03540e381010caa112c0ac400999920b3c0ea800884bb1a5431341bf854e1f8a004c009223e0352004c0d51d3e002414682cf065616ac17882b3055a17fc12881c3077e06fc0fe8ef11caa0bd42d585b6837f0b3c2ff82ad077e0acc2d583ef01aa09744b481fb0c424454225833b02b206fc14042f59e0e2942178c00906560a342d583d507de0b3c06a82f1008a0a9c07b82f518f63bc412e8bd9233e39543a1833c85eb0b3c06a81f51a9200743f1833b0502112422a8ddc85e316ac16782ab05ea17fc32c82f1077e15a2195c009051a0b3c06a867906560acc1568f930cb20d042c783cf04d618021a0c2cf05660ab406a85ad040207f463d8f308657002414680d50656151c1a08045054e07e40fe8c7b0e410d0606a82cf05560cac1ea8105067e3f2c88a8d6b001d0cae1ea828d0b5a25a4192828d07de15fa17ac2ab23260a747d5425d9de2318c1a2400987aa0a341f782cf04ba0acc17a85ab1e4243d417881fd00123f8c4c18991130e11a439242f5859e097415682b307aa0a3406a82f503fa08040078f3085eb0fbc2d68325065509761ea828d059e09742d5810505ea3c8487a82f10ff6003c14683d504ba0b3c08282f50b563c8487a82f1054e03dc1f780d517b20d048cf87428683263c4c189911316261c2e8846907b63aea17ac5ab059e0aac2ff865b0c9e196488a90d121ea0bc417d856885e30fbc192896913121bec707425d87aa0a341f782cf01aa03dc082825d054e0bc40378089001e327c0fe86a70b5a25a417a81490e850bc62a68edb0e42390c0ee85ad21ea0e14221874284bb0414155829d05e24484037806b04ba003a178c33f01a9002637d8008851b035474f86bf01aa0a3433e8c6a851b157c14486bf059e0354007828d07aa1d741788341079a0cec3cc82b3055a0a7c1df8e410b520caa3ccc1310292041407b8fcb222239dc15581f90b5218844b4475d8abe0b3c144800f1aa10efe2aa8d70851b157c14682cf01aa42a43ae83f1221a0efc1ea84df114e45da3b5cc2f03fa19646cc475d8c460fba142c4f309e20a123a1c78b0c411c964c8898b131e355c86e472193d6246c01246218c421c841a9834f1a01))) (q (q (ReplayFast.packedGroup 6 0x3cf44a682e721da07bc0a381fd174617541ea8a48828f43b40f790fb01d226ec16187fd129a0b9c515915300ee2fbc2b88bad0d7e01dc2ec869f049e1c3413a8eb7031503567e790fb058643b412880d4827702a4780404f8d7a04ec0a3804f1d6a05460048a32809f013c0a3813b1635051e0a3853302a20bbc30c826b18a20df41e782fb0a661af429884db23a63bdc35584f72322191c663919504c50bbe0a8804f0d7a14c435586370b461cac143c2c51489054602786bd0a621aac2998151050e1cac15582ad02621af431b8271056e1af431b85a314890a1e35e8151009e193c14d89cf05de29120a8c1470d7a13dc30c8ef70e560df43e382fb0aaa1fec1964147809e14cc0a281df02a23aa415681d10c9e12ec522413b8d7a13dc299834d028e04ec0efc985050d04ee1a683250276077a143c14502a20aca0a3c34d009e14cc1439087028e13f484241478b3a051c1a680090b7d051e15581470561115e1a6856b0a923b3a143c34d009e1af429886a509ee14cc4c2820108ae2c443a1856115b609fc1a680091489013e35e85310d4a13dc299867f1256013c1a689851622077c10087430ac20d340048b1883bf0d342be83250c41013e027872b0011013e35e853109b614cc02786ab0c6e077c30484bd11b20a1c7f88f6e850f197c2cf8f911aca3e9a0efc92b03be451a027c5330d7a14c426d892b022613dc30c8ef7163a00243e38aa5064a013c1628286963b3bdc30c85330d7a24ac27b872b0f8e2a9458e82fb23292c761be8151028a3aa403d4b1995b609fc03d457d869a15ec2d442718afa09c46304b1180220074767874288af127427e813b8c422b6c7678c810cea104409d84568a2719a42894b0f873234c2586c00701363d7212ec08f04b90e8634e83a095c3120c570432b82122c3c1954b038d7238aa4f1c5d321391cf6169848319021a843c191f70536278c71b873c960319cc2d34a6985a62d723efc4830fbd1f163398a688943151c2c98673208e12843e24aa583fa0e9a550c009154913ae55084eb153f002454f44eb963217ec2f08a990cde14fc5888b1b1bf2410c71c84eb160217245818cfb16192c6e0048aa6963316a458c82c51c152a860048aa09633002427a4b178ce6165c7664b139c5e2c460f78d269533002454c4b0f8cb63ab23f7c5cb1fed0c2e18585db0d7a18b41e58d1b1bae10a469d430b8bb63f24832830a80b302a402c42df8b3e176c16f856b1d961fbc31942df85be0e243194b0b8c123972584c19500f52bf64df89bb09823b9a57dc44d1cf12be66a387dd0c5920062e788008eb70ff43ad4aef922a0022576c3151f292bae0f8897095d311442268e7095c319d43484adb8af6304a4b9c00912e52b4e0178055201602a46c54aa395f639c2541c08b10c91ee604687b8950304248c5433b8676230a538c06f1e0e230a4c1cea9008a07e44c1827e84c3064c1304a698b261a3252fc1fd0fb527c64f88ea894bb07dc52e8cb28917122c75949838a9219f41508983004907de2ef854b03ee15aa52ec6571ef23892304cd8d193d0fe65e5904308c618241fc4a578ba234fa202cef90f76140a1c6c5db080a3a5c1c6821693eb3c248f389f4847f176c2cf8bf1047e366c6384a558a8a2f523d8c4e10f6129362e985e9149929462d08fc2949f174c526cc79213929260068e75050214fc7754a418bf62eac6f549fb9bd244aa4fad15302c527ce268915882ef38b404a809100e201b424191f10d421aa40bb8de293e319dc35b868f026e0bda4f7ceb313d7125c00449e5977e13ea4f1d1f51a49273e35b85a30d19163633084cd0b1907062f485ae8247048c0e081608eb719843ad48db8d2a293a3f4cfcf057116d604b80990c09096674588da832b06543f489890202071c30a91b304b216d23f4c5531312065408082cf038e18543f486a9008127261b4858e938b0b94514456d8bae15b24d2cf8f1bb630c24c4c98900f5263e46c863c93130f5449581ef0baa3e443e887a10aba0c543338e7b0a823ddc494463f84ea18fa2dec5bd1f5d1916322868488470c54211492b9a4e24aa49ac4d10c7924ae0ca807a92270f544cd476980ee0e1c69c419f899a067a246c0e913ed104e010841286f71af44c4432983fa3722179c32906f505ce32d817281db1744076429f8b8e0bca0f2c5cf2205065659181e5074e06547818f910fa2199c14f83d5059e30c47c780e9053a33247f18f6f0ed2471413a891321321fcc246893492273f8c32f891321f20cbc49547698b7a3b0a31fc2cf0c7d065614f898f032a448c1378e5d0ed23a424c7c2890d7e17743198b23032a3f54618498d9c423ffc5fc46f985121be20f2d0ed19920a7c5918f910fae1b4c1d381e51e0626347bb893f1496251a0f2c289224606540f2862b074e25b41678cdc931b3ddc4a4463d8c7a31f214fd0ed053d262e13b8c7287d30c542ae40c987d2017406444b780da01c425b429f801e19fc6188101053d26261f384d31961260e09582ba8b7b00fc2de46c99f621b224b1c5d90b96279245fc5d1117e117c760490ba2e633da47cc5c7213110266bb8c4107520bf420442838506159a164c2c90c7d23d687089e28fbf049c0ae47539c7a292a395c1d1202518362ca90888a13142430646eb89a20eb2326c5d912a916f621887b5011a) (ReplayFast.packedGroup 6 0xe03c8dbb00060edc065400380ae347c00180299b1202f4670804b00c6031c04f86e90165000e0d7800319c202fc1768029088a36f2014c00319c202fc02b8d1f018e01e46dd851100c6053c42e80c91099000e02b8d1f018e01e46dd809f005211140018dbc80af031c03c8dbb013e02d405c80b719c236cc6c484451b7a15f4001c5110899000606380791b76027c02b81751b7a0f8467084491a3e02dc6c485110b06000c000844da02e46a2001cc6d076e0ecc6e18db9089a11446914001800600042c184390892347c05b8d89017236cc02b8e6308a635622bec00100963edc2be41b98d6206e22c1c5831b6e023c17d83430b0f0d7c6e0458382ea36f41f08ce10892347c05b8d8900f236ec28880c715a61b74358860a8893015c03c8dbb073236e41cf90711b6d110e03c839f1b7505ee0bd8d4c87c301e46dd80b51a3e0f841cf8db687c3015c0478c6d05f60d841a18afb1b810a860998d5884e73edc176884e82eb015c0478c6d1b8211141b482731131015e03c8dbb011e31b46df80570a1636f46e0836902ea09cc1a4417586d211242218be2823b04c46ac40b38dae475202bc0791b7636fc1da80571a3e02d405c80b71b6602cc6708d8900f236ec063809f00961d9c3b286db234a000402a40b3818e01e46dd809f07c202cc02ec6071b8637042bd860280af01e46dd8dbf076a027c047806300ae356402686f70d9e0e7c1cc8db71b723a1c24d84ed087210ec56e8dbc80af018c03c8dbb1b7e027c047808d011201746c480bd023a33846d9804b0f96015a065c1751b85015e01480c700f236ec04f86d70eca015c05990f3073e370c6888db680bb018c03c8dbb1b7e032c21c82a1234a01741cc8db880bb012c670805d07c50a8606380791b76027c36b839f073236dc6dc83e306c244d467040cb9b7e018c03c8dbb076a027c06581af018e01e40258ce100ba21cc43a844b0a65031e03c8dbb011e31b41a680c71b7a0d541a78ce11b6e370405a80bd05f6347c6c483430a2210e42c18dbf054239e42c3844f009a35622c1c0791b76031c6de835519c237041a78db71a22370c1db834d011e0bec1a18439017a362428880b51a3e018c04f808b0f4a356402685831e020e646a6817b1b710a8603c8dbb018e36f41a78db706aa338401e82fb01120a8405e8d890a2202fc29982ed1475031e0638dc08b0f01e46dd83b500c6027c065c6c70732126c7438db8818f0d3403c8dbb011e031c688857b0b7e070c05a8b58818f031c0654583830a1f2432940db8d66370a065c7e51b85031e03c8dbb069a3ce48ab8db7018b0e546dc407980f2370c0638db30182338405d8d1f018a1e748798029013e01541a68d110af6160c6db40c580f2370c0608ce1018a362405d8d1f018e36cc06d834d037e36f40658d4d06ee36dc6e0857b0b07070c1dec39b1b710dde21582fb1f9509e656d8dc0837f0d4c6db81759a22370206dc6d91ea6030467080c51b1202ec68f80c71b66023406d8d4d030a396450388b70c4e365a06dc17501b505ee0be81811ada035c7364175860601e47a38dc281b702ec68f8db901b60d6c13c40db80f2370c63681750042036406d8b1482eb36e40bd86dd0d6201e46e180c119c203146c480bb1a3e031c6d9808b06ee06fc282917d1e8635b40be817507361fb476b8db686ef43cc6888279873636da0dfcdbd00f2370c06080c5037e36f46c48161130e114c2868dbe837f304c56d8a990b0e1a444c38463132105ee0bd8db904f206fa0bdc0c71b6602ec68f80c51b12030467080791b86032c6a68363026e356436c86af0dae3c6c014808f011231b418183e303863b3c73f84390886160c87a811501b2002c758817b1b2d09e604f80c119c21b5c0258c4681971b647a981851cb2281c45b8d97047a47346d7407980f236f406581bf9b7e147c2228b3881970304670804b0176347c03180c51b12027c1de86e90e2e032c06ecd4d030a06ca065c0c51b1202ec68f806301820ef404f80c71b6601e46de8dc106ee18640448c6d008a04dc6ac80dd0872110c2248e631ce2032c0df802481bb31b48d59145060a0a9c2bb407981ba36dc0608ce1009602ec68f802900c603146c4809f06a646a436b80791b7e0ef43744079813e031c06080bb1a3e03146c480dd1b6e33840148353235209e436c8f531b6602343108d6d030222dc03c86279b5e08f45e346218dae031c6d980c119c2012c05d8d1f00c603146c48fb7077618d46dc42798dbe1b446d98cdd1b2e091413c461980c633840148cdd1e3103760638db30182338405d8d1f0052018c0628d89013e023c0448c6d06b60bec76b8e7f0872037479c844b088636fc6ac83bd1e32398c66e80cb1ce22ee206eced706b6023c17d8e7f018e36cc0608ce10176347c0148063018a362463680dd0f4a356430c83bb20ca36e230cc43905f6027c0448f191cc633740658ae9177103760608ce1018a36246de8439009602ec68f8063013e022c6df850d077a3c04363817d0302126c06e8d6c8b7f33846dd83510f9a36da2bec717015614440dc4555831e03f2117c6b7045d142634c85e50a12418a27bc2d12292002225dce171e7a3f8a1f5c677058e1a3445a8eb4865b168400442ef83fa1d120a3c14715bd094631386ac83ff00240ff83ea8317174c4c54147951e)) (q (ReplayFast.packedGroup 6 0x1b7406480518052014202cc7eb00b200fc0888033000214cc0b0803917fd016608880471b6e00fc01480011e8236e402c81610072017c1b3805480b3011c6db80330a4a01561ca8dba805f00bc8d44047808e10b417d85871f9501468ea80ca808f01446dd835b0782011c019800118da3c5c3a883f280a3014468f82fb007e00a401983991b720f1c7438dc106be0d041a1403f807e01540288d1f077a00cc01f847d07c501561bb8db680a3000401487b4807f124c019402980a236dc01f8dbb00523a1c062402980a236dc01f8dbb0052347c0c98d89032235b4019850502fa02c40da871b0db6402c67087191e1e126c89f82a0807f01446db80291a3e064c6c4803309b605f4282800118da00fc670802f015206d438d86db00aa37041a68625182100fe0148d1f007e00cc0008c6d07820d9c0408eaf07e501460148d1f007e00cc00080e3000201448d08ce080a300a468f81931b1200cc282817d1b7602c40da871b0db6136c0008c6d00a202d402c82b51b2e096c6018c4f0f5e43d41af840a816b0bec6dd834d06aa36f42158fca805300cc0be850501b236dc0148ce1016a362406f8d6d00da04546dd8117069a0d5417d8dbd021645e208bc0a123aa1b7435881b4822b03646db804700660004071c35b1dae0f0408d8f1701fa0fca06fc0b500e600cc26d819a816b00a406c8db7008e05f4019818d1ada047405a85250a5e36fc6de81390e063c3c89f849b094639246dc40b581a23384050804b00c636ec6e080b51e361ba408a83b3087236e41af83e2816b36ec67086d7073247546dc834d06aa0bf46de829707c500a601480df006603646db8001029a06bc29983610f4a02d206fc0d91b6e00040a683730266051405a40d9873600d67e38db8806700cc01a80c386ca370205bc3cd21cd00ce0198db70b0e00d2019c0b71b7a36ec0618dbf01b236240198d590266338406f90b6806702c40198d6d01a21dec06fc17d00ad00ce02b8191006503666dd80c31b7e0ed405b8dbd0a1604c46ac843b01b235b476f849b09da05143c78ce10db6402a06cc0c31b7e02dc6de8dbb0262356409c8e7d0dba402c064c14519c1030e0618d89028a02dc0618d89026235646dd8ce120161b5c78d81751ada450421c80c88187030c6ac81ab079a114c28040cb9a3e00043da40c3806a030c670836d1b81030e08880b7035e02e60288160816f00d41b48dc080af00041cf87b51a3d00d601a80b900ae02dc6db80010f6a347c1cf80c31b75015e01a80b71b6e032c6dd805702fa053406c40cb80021e42061c001073642a43dc8f2b1b7101e62d68dc0806b042401a8dbd15ce349408b4035816e36dc000803500f2030c6dd819d01930e546dc83c921ce43dc2804079806a19fc6de80b71b6e000421c8c810d6e1aec72f8dbb069e01e4670900b0dae1b7478d86c508de14442298d891ab206948a081d3031a35b201ac67f0002032464086750d6e00d402ec19d19c100d66df8dbd006a142c1f78dba806b36f46df8439016e36dc01783530196362423781310efa356401a8f1b00b9032e28686cd2351032605b8db700020f8c6dc80c7872a1e446dd40c387863aac87381ab187502e60a48d88816f011c084878a816b30540b0409f887210ec1a183cd1b7d01e6000819c80bb450476f8d6c80af0d440a68ce0805305146c44003827a3562000c0291a3e02d467080b91b66000c6df805d1b1201e46dd850f018e027c02b8daf0002095466e901700b1015e28783b503724542000c001011a02da014c0791b760e7c6db802900f236ec047839900ad02de0f5823480bb022c046808f1762347c01480791b760e7c1cc8db700af34ec6dc4029800200a402b8d6d00ba347c0c18d4d0302362406180bd0006196c25a86a9084a3b843278131054e052466e8dbd22221a3c2dc405d8006000432d8057096a1aac6b6802902fa02dc6c4817f1a9a454c153829d0b79015e000802902fa2a0a014c0791b76000c6df83b500ae347c01480031b7e01e46dd850f013e06d40018dbf00f236ec063871f0d961cec359805c80af01e46dd80031b7e0ed4063809f016a02e405b8ce11b663624025850f05da06dc38b82730f9614e442f4003818e015c6c480031b6e0324670802f1d32037c68f80571b12032c6b6817f1a9a00fc00080031b6e01e46dd8089072a36e418191148197000c6db8079019600046dd80e31e82031206fc0031b6e01e402b8d891b76022c06f80c48197000c6db80791b76032c0be80031b6e015c6c480c701b333840178e988193000c06440cb816a00ce1cf8d1e8007000c79c8dbc8007000c67080b51a3e000402b8d89011600cc0be818110ca35b2019c00319c2032c17d8032819701e46dd80571b1214440018ce1016a347c05f8db3019623ea019c0b51a3e0004327865b011231b401980311b2e353406c8fe48007015c02880031e72058206fc18502f5000e00080030116037c14d812e80af015c6db808f011a022c5d88d1f00f236ec1cc90711b71032e000808d047a09141208d971b5e078411a4057811e02340458bb100ad000e00080791b7610e40018db70196338480586d70dba3c6c358844508a636f46ac91411ada194c0718d4d029e36240bacedf096203120a7c5111e860e540be8f411b71032e00180c99b6e02d402bc4431a3d) (q (ReplayFast.packedGroup 6 0xc8418e8547028e27b40188033065210c2021cf57137e270426085e304ae16ea019c0731eae08b41298cdf137e27044ce906f099a1edc38083ad075e0dfc26083db0fda26ca018c5df1a263eba001d18900060e9c0188033007f01bc035803f0bbe098a01fc06b00de31ec12188288067000c019803f06420c640a591ca807f000c019814b239100d62b486591f1d00ce00183610ff215a2018c00306c2246a001c3392312000c05281fd1a4a17fc191886c8007000c014402b8a160702014c3311c81006616780188007000c01d80198042006400f912080070b141b383350672462400185db1ebe1afc442400383fa0ce48c482cf052201ec3b18a408003000400185871b6d000e0008fc71b720e540618dba800300cc670802b1b123f1c6dc80690052353400080031b6e00c421c80351b7e0ee401f835306a237046de8dbb08960f042978d5907ee03343148f63015636ca01fc031000636dc0198ce10056362401f80591cfa1b7480582bf1b7500fe01880031b6e00cc0158d891f8e36e40148d4d000236f4612841d02be11541cd8d1f018e2c0c0e48af1022624aa01ac031006600a4229844502bd00c601a8dbb00620d0c00b80031b6e3f1c6dc800118da0e6c04f8d1e806b3f1c6dc8003106500c60018db71f8e36e41e0805480070bec00184390085000e00180351b763f1c6dc82fb00623a9c01f4003806a36ec0198ce1005636247e38db915320d546de8003027a2f346ac4037874e2eaa01acdc1006600041e0879100f20fca019c05d1b6e3f1c6dc80551d9636dc1b380d9017100c60158d891f8e36e41ca8db70732474c68f402b806200d46dd850f0162015c68f80331b6e0004546817d006e13840d78fc71b7200a46a682fb007e106c26e8bd30332069c6ac80f1005624c2019c035006500de01a8dbb1f8e36e4419834d006a015c68f80311b76143c0148d4d00020d8467080e3006d00d60238363006a36dc7e38db901be011c7e38db900620ee4034800118da028c22580591ab239f402680511fd5028e3cd8017013f0f0404f879107e6300c03f409fa37e1d3a040c52d0d5a0fdc35b849880a302a449840479f8e36e403480351b6e00c41dc8dbd005e33841b38dbd1f8e36e401880351b6e01a41dc802f19c2000463683c107361e441f980811a3d00d60d78029006a3b2c0ac4035806a3b2c6708051008e36f2028c04b1f8e36e401883b900d2143409d404788963b5a01bc02b23523da47a14035805235340be8185223a347a018c1af1f8e36e40148d4d1b7e00d46de803107660eec6dd8dc3006e011c670802b23521b5c78d80511b6e0d6c3d282fb1ab2027c3294051835e36fc01a8fc71b7200c41d98dbb0776370c01b80291a9a011c670802b23521b7435886d70e620ec4000839b07060e0468f81ed00d635b40d4816b013a3dac6d780511b6605f40ec8fe11b2d011e6df80351f8e36e401883b31b760eec6e18367008e114c13c4047805232fa01bc029069a370456d845302b900c60238dc3006a36f401b81bf19c20d346df8dc101b62b6c68f843908a600c46ac40379f8e36e403480291a9a045c0238dc3014600dc01a8dbf035e3f1c6dc8029015e36ec0628832815f01346ac84531b7a00a46a690b906ce1e6c6db8d4b083a21ba051cdbf006a06bc01480b1014602bc6dd8d1f1b6601ac7b581ab02b900de01a8dbd1f8e36e403480010dd21c5c06e8d1f006e1d347e38db900d21ba438b80dd1a3e1e540658dba81bb00a406e40c980960452023c0c91a3e015c01480471b6e00d46df81af21720572064c0471b6e00d46df81af000231b4088834d019236ec1e1810b144104467e38db900d200a46a68111022f3384025802b0152045676991a88223011c6db80351b7e06bc01480c4821746fc29183f081c705f454640c586c20312023c0351b7a3f1c6dc806900523534186841d005e3384023839b1a3e036c1ca862b1b760dac1b3886e81bf0e6c68f40db869a3dd2023cfc71b7201a401a8dbd005e338402380b1014636ec68f80cb9d923702023cfc71b7201a40178ce1005235347a28fd917661bf47a587170736347c01b862b1b8e05f411e80470ee636cc0058c2d114236ba017c04b06a602a4769802e819336f4014834d069e36dc062c7a502b900d601a8dbe81733dd468f4035800202e4222803481730f3428f836307e102d62cb822e810318ac7578dc6800700a46a680cd000501e667080791b2e000430386291b66337405591370dbe1b447a4827b1a3e08f4633407986e20004636856300f20f9435e861f01021ab203cc563009200a41b8832522f61e04712848700f102061f884d90649017600091a080af36ec1cf8db70732015c6dc40598052353421c844b0ca6356202bc2fd1f8900c60148d4d019a061401887790ca501461358db3008f02bc0d94035806a0bec2c3804386860f346df904501b500fe1cc83270086347a01acdb7006736ec1ca8034805300a402b8d59008e36dc01f8dbd026633841a980508053000401480330f6a347c36e86b100ae356428281311b1245f44878d6c80af03dc0238db7007e36f40008057069a0d4c02e4057822201640408ce10072011c6db80290002017c1b38056810300fc05c4059808e36dc014803300b236fc292805780ae36ea02cc0591ada00fc6de81391cfa) (ReplayFast.packedGroup 6 0x1e8c16f80391005020e002804f0a6605340ab82b2806b001402790128023315455b4005800a00442c8859f1131004600280110bb61af401a80830bb61af404c8093013a36d47af409d8722001c02780831cba0452049c0830bb61af43178db50b69020e0418005080a063c04985911131024e0028083080a176c35e862f0c6e0f4428d825081071af40278f82806b433c8048e6a800b00440028285018900160638011006a1af404e8083017213cc27885db0722024c7af8fdb2102034405f800501ba246435e804f023a2b4413390810172416427885db1ebe3f6c1788147023213844c0897d07be19b48c340dd8ac2037452240bf8b3e1af405f802705be017c23e80390cb203bc09f82ae818f1af404e85db0c660e44008809309e202e47af859f01be031c2cf85db09fa115a06fc4f10722004404986bd013a176c05c8f5f09e615841c8800701ba221204ec3910bb6001c29140938cf240ac2a390870b22176c0038339012631fc6cd82288127012419f8326806b13c427985db0d7a0a2c01a83ed03b6164431b4035817213c4279828b0aaa176c35e809d193e0944137851b0c650046643839101be02e401a800901fa0044044805f0106176c35e8e95020e024c002862f0c66146c312410780d6007400885912056001c0838327197601ea01ac5db0b3e00d447440df812a02442814083810617841c885db0d7a037c31786330a36001c31240df8bc2037c0049180819b22ec2f688c28107033409484f109e60a2c2f0810b0226037c07e808302221af42ed81170c5a16441c887cd16a504a62f086bd0bb6045c316859101be2262088c5e1019a0344085811102260a1a08ec4d908e214ea08cc2690719045e066810b0a36188a08ac51b0d7a368c77c41138b3a3fec60b86228223178406f800882170e4400340d181be0e4400380d081bf176c2cf88e881a30e9c0fe83a700121eec03d8ef901a2158406ec27f0a05034635e800900f6034477c83a70bb618b428f900908263262068c5db0b22151c2fc8ff50c5903362f085db0d7a18cc28d85db0d7a18cc1f28250809f034406f804f00e30b14442404f81a201c42ed80dd0ac61af4066852b0a521474027863309b6044c26981fd0f763d745a940d181a201c2078c5cd1edd033603885910b3e1d440e1800680e3176c35e80710a521ab4185800680e3176c35e80cd0a4a147461386370c5a01c400384e8819b176c06680f0820f20a440488c30ed2227a078c6bd009e18b206fc59d01be14bc071c2d31d09037e2ed859d01c6159435e8ffb01e2037c8ba8c27009d03c600383cb1acd038e2ce86bd0ca2192c34580df8a52413206ec0dd23f6167435e864b1d8903663ee8e5101b103761d381d11a4e291206dd0d3231e15aa06cc3070ad503462cf8008819b176c21486bd07ca14ac12840938126025430240cb89a217642f340c780120e9c55340c5831e0022061c3a7148902e62ce8fd081632bac54540af846a099c7ad40ab80e632aa054c00909b212147638bb6805300a401940a78cde139c1fe845b0cc613ec44785370c3a3ef40588707076e465c21f40a38cc239d430e814303de1c1466240a1890a041c08785b7004607d47fc409f8cee423a03cc6b71901015e3ed81fb03ea3aa414d867701ee027c02b903f223e13ba02bcea9013e27c433b8a5f00ae1a3c34886a70b4e2b3c39e8078813f1a840ea814d1d6901e63ed81f503f63aa407b829b0cee1d0202bcea9053619dc09b82ba80a7015c0298a5880bb0cb408c40599c9a09b4024878a80af296402acaad00aa0b9c491829b213d01565a084bb1ede172c59e405393de2ab2028c6670976176457b40478a7e15b2021cb3b10fe220459f85cf0bd2011c0218b41201a3e6c7c8904b0a261f5c10f8822808f3ba44ca4043808607bc8768a5880871aec59d81e50596296201fc033000607544c18003087201b4030806b00e234c46788dfb1afa028409380351abe382c0688878806b025404983390c0900ce00180311236478c84385db064200cc01a803f23260a0c09581e8807f00cc01891e30a96421c48d8003007e337c8858ce2807f00cc8c483a70062421c0a391e30ca2195c001821b007e024c04a88c30c0a17b46e2403f8062421c8f186570ca2086c01a891b0642192c32c8bd902560b0201ac335006a00c484386bf1236176c7288f5e806b000c019803123c6152c843821919be464c48d85db06420c6401a8659215612043238e951df22f6408282eb204100ce2409189074e00c448d90870bb60c84019896523c6205c5ec8e51137e172c40b83351ebe1aa401f8631051604a40298e6909c22bf201fc61b014e097a01ac3e70d7a00fa019c3a7231200c4467899d099a198c8f189bf210e051c29e8035006500fe47483cf1ebd00d640b82e908ee2352019c5ed0b9608c45ea4031874e46240198031006a2602018d189074e00cc19c81470062259401f830d06420c7418c899d0cc6010c02388d513823f741bf87ed148e26ca023c3a71f9a2f6476e89708087133418689bf138215144d6804309820ffc1478943107e13843db8701074a26cc1b7898080670ce40194037a24a34d2019c033231200da019c003008e17ec01940478062000c1488ef11caa075c6e240339bd6341c1128dac806346241d380031a26354c6cc85df061a))))) (q (q (q (ReplayFast.packedGroup 6 0x47e47b3410381da01c40b640ed9992034a043c5d51eed01c604380d3000a22fc0388aa519921e9c7b74087810e034e06480d30cfe096443d8ae70b7203b403d8b09164a2a941d38201043a00648b980dd035903b679e8d271f22247c0f787d105d21e8410e8e2f154a2c92069c07101a62a94064825911222c92069c0c900e20964078821c819304241ea8cd100f501d679e807a80e301c403a80b79e7a294c03d408788b2037a03ac075187202dc03a807108b2021c335831f18160c340848588810f01d404380b70a82262434c888b03de3d9a05bc075016e1344261892e816f01d4038845f08ca13442618917126e2a044904087926613145ab4075810e002403a846a810f01c42558071016e3b6471980051d4617944778f91010e1f5c6ae86f30a8a3912043c547097a19ec6fc84e1096e021c00f80130546105a05dcf910fa21e8458940b78d3224ac76c81ef1ee5021e043859512d1021e7518ed9010e151c4b44087911a242c0cf407180e207cc25d807588b22822038c4bb08b2441c03884c90976334c82991690cce0c34605903080e307cc03a84bb097a11643648ea502060fec21b808708da01c2043c667061a302c25d84590cbe1eac34e8e3f16f101d661f850703e612ec3d0807508ca1cd46699053061a316a03ac4bb14ca2bd455d404d92e62a8413b89d6809707f4155402f85a640fa005c2e70996139c33784390a0a181c09c85d107b604f409f85eb009603b420090f90be2187428b845b0eee1d1c37f870103622f0402680b707de002c0b28181042a11045ee83fb08060dfc1c5849f010e1bdc43e88591136122c41a400b89ce132c2e883db0a0a10e433782e7027a04fc2f5804b01da145c2f887470c3a1c040d88bc10c0e1bfc02680b721f21ddc22d8459080205f40058bdd075e06241bf830d005e0be40749197088202ec1c583fb121e021c219849f10fa1bda005c4e7099617441ed8505087219bc173813d027e17ac02580ed0a2e17c43a3861d0e0206c45e0860708c21bfc02680b702fa01d403b80c9001602ec48784b919b502ee25c8cd8816f0b9c0be80b700ee06046c2890f1ac2002e7c48f290e6e002c069823305c502de1d78d3d005e18ac67f404d8872316459c804d079a1402026c2e7035206ac05b8d55009a465c79481890016034c03b8732816f05f40bf8181042a350c3da8d0c809717441ed813f0bd6141421c86070096316405b81b1079a14040d481ab186a085460c40b788721414025860718b20f6c05b8c4a809717441ed813f0bd6139c3038cbd0a0a0f041f7834d07ea314c06080bb192a2f5c5fb804b23aa1b6c69b413f89ce19bc3df413d8c0e17947de813d18b2109c661413d999a0f1465e413b8cc2100209cc4cb09ce0fe2099c86316022c0a095c6610ec104a626690de824717543d084cd062a12347d9411d83ea099208cc1fd23ed045e008832880af0b1c02b4059a0560d7402c40d181a225ba08ac45b144d034606889c113de25fa07dc983055503464bf896f1f221f443b680fb134603444d890fb01d21d2c48940fb81a226c44bf80fb11a6132c1ea911f061206544db83a703fa356c476910e81f725bc4bf800910ee266c06883090cfe204c14d82c30cfa43b487d912901d203ec32289ab0d2a103c54e8c991db639c42d285fb1fa626f43f48f0681bf3cf406f4113859a1f7a088c31d14b9043e1668176821713342114107990e0c8a07fc40d097503d618183c71d021cfa077c5c70f11038e01084b281bf136c37340dd8402243206dc4cd0e41036602482dc81a333244bf40cb8d72046c43184951c5a44b429a855f06f21e8c61d8013035604ba038c463153101662c985db205601c418d8058818f0b1c4f840c58842014a05fcd150b5e0e540a140b98d7e02c64fd8418815f0ba4065409d9a2602662de876a8127164c6da408385a643ba040c2d3065501c62508cea809f02c44ea403d81fe043c48688ce807715043ab40358b424622002c5db08520012008c59d1fb500160278005002200ec31485330b2200d42ed847d0692026c047803d01b500ee0388035002216440e1803b009e176c35e8633228a03643ee85610822001c29680810552056c22a87928103058c0b082a7233501c601a8011000a013c30b8adb08fa14ca01ec0091af1004601a8083092a0044004807080231fec0418035007a004424485db0c92193c17f88f10d7a02046a280930f8e460a040c035010600f432485db091211f435e862d0a4e0f941f680808023020c244849508fa00d42ed803d0c961594049807b219a2cb4186845901fa0bbc17890590021024e01a8008807b020c24480350bb600f42b28e890132024c193801d0ace41f45e78007054902662ed803d0106122401a8bcf0ace0bfc23e803b009e001c32e82a702b2176c2b28e890d7a0bbc14d918301ea04ba049d0e50acd020e01a85db0d7a0014027853509b2136c01d803d0aca41f4071809300120bbc041807a812700d40048a450bb61af4002804f0a6a136401a803d0aca41f401d84db05de020e05782c502463bec68e403d806a1af42ed85490a8e2be201dc035000a013c2ed86bd010600ec2b390850ca21964325803d0fc2136489c403b810600d42ed86bd071200ec31b83ed00bd020e01a85db0b22020c013838903b5020e35e80830c2e) (ReplayFast.packedGroup 6 0x50c07388208287018c03385d302270b9412640a981ce22a2043c06300ce2502008c09300c6019c0088869010e20742e9880d04ee3e443e8871d049207bc0f880a8810f024c0088869010e1ffc55288610b9e3dda073c09300d2019c7b28f90810f024c415801110d20184032806900ce0a6c55288610cce3e442e787d10e921e1404382e30d3a039c0f781f503f6403471c81250a7a190433d84ad082e216a073c09310563e443e8876d0f422a94430829b05622f44074805310a9021e00888691056024c55288611f221f442e786670536190c16b8e39025607bc2668bd110a90046008800510c2024c4338f91178630f2008c01103de217c04387ff0126219c07387d11dca30f4054c3a710c1004604387ff012619fc030806900ce219c0548861074e2a9407e81f9040200447f388b31ae637640b78e8681cf024c342846901763a9c42a40a99c5e311461e4087812602a442f8005010e2182054c09301ce2074054885508d2024c5528b0510c102a60be80a881cf024c49581ef0cbe019c7f740a981262a945b0898910c1024e054882b02c202a4049881d05d2056403280631c5a0b3442f84cb01ce061c0c481af01d2044c42b880d001621a405a839d024a011c43040e78e221bd4386816101520564716885f0996024c40e82e902ae219a049c14f012602a442f409380ca01a404987b70e12050c5da8c0902b21ae40a581490152215407388568287050c054885a8127056403480670126057c60385c309522c5c09240938152219c0ac806900ce170c04940e789b2039a0a7c16105ce053a049c0930249053e265814302b202a4032806900c6216c5f9878d0e1a0624074814e828702a4433814302c20564054886902c605948ad882a82cb132c03480670afe21820b1ccfb10bd050e0a1815e82c3052c05487fe82bf02a4433415b88b640120a1c0a902961ffc26885cb02b20524034806300ce301c2f281430f6e217c38086b909a60b6c5ed83ad1b46215c1e983d910e2218433785310a821ec20acc0a910d5052e054814a82af01a403385cd0b8218e434f414f8f0620aa0a5cf3d105504fe79985b10d2a3fa4586823a815304fc37280a882930e4c79940a9827e01a403388c10292053c4578005118a02a4443814b0f6e301a054c13f029e22bc05481498d561a8c2e288c10292201c09f806900c6019c40a814f115e34640028827118a0ba460382770495053e4608c3d0f661c8c71781ef21da21220a5c13f0d8201940348709176a461444e4149827e052c5fe413f80d2019409f8149028a22741ea8887176a1e1c3b7884921f6447c074874b1125052645189ef107104fe09f814593d6010a09fc8a3099204fc40384d70d2a01a403388c1028623143ba8bdf115e177460e82e5104d050e034806300ce2f745fd8c06827f228c09f8827028600240a488c5028a22bc3ac814b858621220a2c06900c62f7437884cb0cc205120a4c13f104e050c265806900c6384c0ff8887115e1cb418a86eb0de2051617385ee8287172c460413f8bb20ba4265806500c6019c1ea88870cc61a7c386871303123004126413d85ee04e609b8ea8821f2c245b0810e826b0b947b74121853643b4161912b1d79043e17286670976175c63e410b925607bc08585d5021e048417489348243042c483892b03de1754264898e821f042c4c485d50242237c33384c9065e043c63e41219312175449581ef09a218f48f5832f021f2d847aa410b93c2176480f8a7f1edd03e62f487c281cf03246d18474819b177414486091e7d0326203911b1846032418b84070bea1aac216896b21fd03265b080c9019a0c5c18e84070bea039c7388339066a15448e740e79d4e11cc204810b024203e40738efb03420d840ad410b96c2033418b84070bea395a076c5dd05122c2a066c31d061a11cc0488447026a0ce407680cd0bfe01ea076c4071b0e3e92066c675019a22c444f81c51185032634a86a51e5e40f4003406f853619f4203806f024e47c408782cd057a1a840f3842e80df1aa48f8406d80de01b468e4053a38e1904085404385a21aec34980430b460022021ca0d03de014c35d804303ca17a434980090b4232047598a67199229f484a87f50da64702021ca0d00860f5406486bb0d26002466485a11725032609c86bb0d26320428280090b422d140d180c880870f54029853f03de1aec3478665027a014c29f813901da0b54664804301b70ff406d413d8a0a12ec2ea828082731aec6408eb314d9040e2f98c9c80a7332435d868f0c9e0ab408181390212014a09cc1390d761a4c00485a302061a3c32782d5027a2d24257800b124d04f635d868f0c9e3a8209cc1030d760b5464083d5164d040e08186bb19020b5434980090b462dbc2d08b650b9e03b4266831513ee03bc5b6410381da1aec34982d507fa002450685a30b4207bc0818ba1123a04e2081c2d5027a1aec34980090b4203b40818cc9171d04f60768a0d03de0ff42e78139862a42c408541038e961db43cb84c708b6139c344851481db1aec347864f1f0d034e22d8e028193116c26386bb05a21a3c32782ad01d2203a05dc0c901da117c0698139059e2ff408180bb010e24a209cc07102da01ec162813901da117c55940ed81da01ec14d810301762ca47c881230fa102ee08180ed017601ea09cc5410b92)) (q (ReplayFast.packedGroup 6 0x1f5c3798e4480e3124c06f406b811a2adc035807109763eb466b8f6e80d7023455b806b03de01f2035c08d156e024c03587f71566023455b865f00e212ec55890010fa23b942e4903305b217ca03ec07d012f2a945574093874e2aba046c0c7146901f651a807d018e2ada03ec06b156214fc3348e7a80e30014557806b156201f455b80711f221f447728cfb156617245558ff680fb38b451a407180e2005c51a4071800a01c455b8ebf146901c655789d90bae01ac5588b6912e901ae58b806b155e019403d8ab680d72adc584807100d61f6a038cf910fa21e840f78e2f156501ae55b82c51611019600b82c50049013614482c880970b0c6f44049919a45cc18f40118022029a01bc0110d8d00b60088f44804b16547e38dfb009237fc012835d006d00962ca80251f8e37ec0248dff194e19ec2a3858b215e00b4446806b161d00b602585950ade0d84678834d004a162c00080231f8e37ec0248dff015a00b46d3831d06423814732833906660cdc2a3804d000a17e42dc8bc721ea37443d78f131a623c44059404d9c0a3994653867b0a8e42bc0268de721ea1d8c40b85b902ce4492026c47b0c01012e2ca8fc71bf6012401b8dfe809316542a3835b211244bc6f9914b073634c2012c0230b2a151c33d858f0a9e084c7e3802506c60d6c7329089225e375c4c9914b0b6620dc7838a2e804b16546ff83331f8e01241ae8361004901262ca8dfb006f0e546f940258a8e16542c78ca71cca0df41908a71006e20c40708cc08047165401f8595066e0ccc0118dff017638141ae8df3071e0e546fd402386c602ec7024017858a0a6c1558017008a3aa200bc04903ba008c1388017004a002402585ab0b5231a410b8c6f01fa07f4046807d13ae13d4699404b8cf60a6c02480a503aa005c01181dd009615e432e8e25082e0a6c88f8025002e002415680e9154e2a6c2358645152d012e00488508093349414d8023004a012c31d804880973aa400b80090096009479e804d154e0e9c54f810f13ad013600b8009009623fc0748a99004a008c084849901b22b9c25d8df10cde27d469783a318ee223c3d6404b804a008c14d8a5f0c7616a2012c29b0cee0ae402587db014a0754011827103ea0a6c156804514be19dc00b8009009a1a9c3548e830d6e1a1c56783010b4e15e41708417004a1fa40e684f90e6a373c38a404d8cee0a6c15d867702721a3a025c04b0cee0a6c60d82b88097005c0048851002e00248ad804d0522322c0a5800922b60a4400b804d05360aac0118677002e0a6c10081f90ac2105c71684f90e6a3792011c29b058a0aac162829b055a03dc0228b6100e2005c011804b013e00246538e0500ca07d44288aa70a9a0b8423540718046012c04f82c5002e002488f806503fa13aa032c291009a379a011c023223e012c04f82c500122d847028ae70d7a044a011cb61058a0a6c156867b0096027c6538e05004607f43d48df3223e02ec1c2402380960b147028ca705360ab407b804516c2027c33d80170536002415c8207154e176c2a380710aca40a4011404b80960b1409e404b80960b1414d82ad058a04dc15b404b8cf63cf4162829b18de318404b82ad037a3472024c5a9000a16aa011c56300da390200bc01705f63bb417b8023002e012c17d8eed05360b14093811f03aa1d040248e4e8047005c01182fb1dda0a6c16281270422434a025c2fb1dda0a6c0678a7480470bec77682f6802f024c1838017053600740118303000e0b840108305206e0d240478065228a1f8c33b82c51e7a14842d4804b00fa2d4a049c2c51dda03ec3cd87dd0282075404941418182019207dceed01f60194047834506860974049c29b1852024c15c40fb8536075429081430282052414d85a9068e0d1404a80fa82933bb414d86b7200e3ad41a3844b0575050e29081d5028605242d38347068a02540a5c98323ed052629081d5053605060a08576828714840ea829b0b5616b447881418b0241ca09fc08b1f0a1d7475c4125824a3fe40fa9120824b07ec61b41138692451460986550136023c14a40818102042439c401380260062073c7c50d4e09b206bd0a113b902c624b80428153168c8084093889e46ba043cd991e0a16aa034d00319a601a422388291012227c19d8d0e80d3042418e85fd0e1d011e174804680cf3cd462f8c2b0da61842032c0270281018e2e690ca80c3171c2f9401180223e4404940118022024c3e887a10e3a021c03080630d7e019c0ca82c300ca43b2033c0091dca01a4033883d058622a406a85c31ba216640924065816243ea031c093115a065487681ef00c6019c03281f51446044c4124065812622b40ca90ed2252080c2ea806480c3024c3e880e70e3a018c033800922522a9487690fb03de07e403080a91049018603088b30b3e035c7f38d7281cf024c552871d01260e9c0f7881900c6019c054c2e5183d021e00880a90126065441e8093154a1f44772806900ce301c04981950fa21c7445488210ba6024c1d3881103de021a054c0110fa21e8405485cf01ce019609f806100ca01a4031912905860a6c87690fb03ea07bc4028557024a14f433d865d004a35d4695819102e5009633d90e902aa0092073c55300ca018c0339129058643b487d8ee31a4235bc37181911da102a63e8871d012602a455290ed03de) (ReplayFast.packedGroup 6 0x1144a588b100de134c31d81dd082a038c46d406f95b243b416190fb16d601a65ca800b01722ea202ed11f1515015e35f85dd091d011679e8a8a806b2b047c887d3014e25dc02289db006a2af432f80af0bb2240c669802d099a01c455482e5221d00d601a8c3e808b199c5528abd157e129405d8f1e806b07c401a404399a6029a01bc31d0752443c2618002806b1e847178abe8067048c01640319e4e081c2a689c8805f002451e40238d7e0a242ee898d0033123c001c003003228e2001c0090006008c23f8043006200bc0618ac6805f000c01190bd08fe010c565802f158a00c44bc885908721ca40378057062a47f41da83dd07b600da018c095000500be00180350047000c034800309f2008c55c8ac309ce0204169849701a6015a011c0b1000700bc001801900f5000e001802f00320652001c033000600bc7c887d11dca01140188a17171208c4004806314f2008c5c34003805e3e443e980450006197c303905b00ba1b040e5829f142a0b942f383d5099a2cca02ec02f1f221f5c369804500ba26a450a818b16f501760178f910f9e38c43eb86d3008a179402e89a712b2142406f405d805e3e443eb86d3008a278c07880d9002e008e1618022808b2a9401740338006294c00180331c1a2e0a019cb79005e199c34187d70da6292c5c040319c1a000a017c0031e7a29ea00ccf3d0005001e18980ac800700c400c80b11472001c00c8003018e0b1c148802f1916020433b91f70f06011488f8aa30405001e00c8003000e29cc4f78ac4800f006402e8033000e01e40f9809d13de47dc53481ef00e619844008ac6813b00640188095816228e203cc019006201a624886b91d6a01a2039cb870b1a2cd2034c0431471001e00c80310b46001c1698e60800f0064003808109bd001e2ee8bc51d0e001a019c019006219cc2cd86e100662f242ee84df178a001c2fb8f5c8067006401886e103e60064018866100ba17542f987c10dc213dc5618acb14962b2200cc003003201745c28acd006625142ea83d500d101ae18a82cf014500ce00c806b123200ca035c019000617545c2403380322b3431f8019159a000c5c2803100ba00cc03585dd002b0f9c37c82891daa16640ed801480d72e3409587c10c1e17945c54069966e0c5405182c314f500ce00c8003170a26b450c81f10cc2093c49e4031803200cc056800300ba0204169803108b201a422e846700d62d5408d8b7880d70b4c00b806b00f2298a035c0ad06260b4c09984bb16fa173c051406981020024001806a80630204004800300d6002448284cf015a00c402e85d506ad00c600b800314e500be06b8aca8007000c44b8003190e177c00c802f006202545c640318062005c017805914f100c6001875905a600bc00180190c8e2e32017c0f7005e02b400b80090ba228d402e80030cc60f641878129108e09d40398cf4805f000c3ac8019005e1684070402f8bbe07f404e40038032017400180e5005e227c50c893d135a2e3403485d304ee0d2c59b86630bce29343b781470b2a39cc12781ef006218341868319103e4454851402f81ca000c0588acb01ca0bcc07b805d13ba25e402b8663149a00bc56340f7899a134449040e580121d7c00480031596000c0048291015a017406b89dd14ae241403b83d913e6323c78a8bea8007006402c80030067005c53d40038032016400186bf1599000e00c8059127a01a459b8663000a2dfc50c91ff00ee137c2cf89450bb6056c5ad803300062b347fe820d17bd006607b8667125607bc00c80fb01ca043449d88cd04ee1a0c3f987d10e3a0e8207dc0f70cce039408681f3119a00146b1901b063d039600c805d1edd006607b805d00321a6433390db20b9006607280f7142224ac100833d03f222cc00c896301ef03dc2ea805d1ede03dc7c887d10f4224ac0f78e2f063d03de552805d01fa2a9407b8aa501f503f66b18f6e81f7262453940f7819a2b12078ca7722e6272a072c009002e28e2070c2cf15990176173805d120a24dc070893d13123e4487687d103de1e84717893881c327bc479405d81c22a940fe82e7120a017449e40e185ca0b9c46e40df85ca03c206cca1521c2284a066d0ed03fa0b0c06a80cd1e05033e33086631372267403480168187430400b40bf829a054c7ba8cb68167317c18a86ed1a1102b600b81508153150405f40a78012005c03d409580fe0252052c22d14a9027e2e58ad6812f13142f940959a2607f43b585670a92041202cc0590b3a04b202cc0c70d6e16740dd80590152044a02cc0590939024604880950a0101fe0fe859f002e07fc2ce80c2802b327c8a3801500fe0472049c0e51e2502362b9841880fb2d84584402d805a015c55b8aa500d72abc03e806b156a015c55b8f910fa224046fb8a9080fb3cf451a4057805a015c51a402d805a276403e8ab1146a01ac55a8291214a0b1c00b859b1bcd00b60468aaf00d62ad44ec85d300fa214c55b8f910fae1cbc3698975214a278c0f886130cce17ac71c82270456150c056820f1ee200b2046ca3500fa0194558407d80d62ad42f4807d155e28d40468ab7023201ac2b78ab513b22acc7f68ee50f82024a046cf910fae1b4c0358ab5011a2764049c9e312e9023604b807d80d62ad451a807d156e023457f8696811b28d433b8205058e440203ec53f1f22))) (q (q (ReplayFast.packedGroup 6 0x197c0188a2d0be500c647288f5141d0076017801b002a176c35f80a7074e0a6c16190fb0b3e009401f8ca70ae602ec3568ccb1c0a427c00981bd026e037478e84df003a024417a402f8036005401785c5006e0e9c0fc8033014e3dbc07f8030806f005401785db154a3e443eb86d30036277c7c08a4b13cd00be00a8aa5003600bc25e89631ede2a9446c89df1f02010c26b80731f5900be03a8015074e07e40198aa5014e006c017803711b2029c1d381f9154a01ec7b7833d1a2e037201bc0ff007900be33f86c3145a1ab434a88d903e63dba00dc015000a199c05b801b006e01ec0178a2d008231f403283aa80830434024893a805f00dc00d80b7002a008c053907b00f6199c0028065005e28b41d58c7c806f199c0118015016e006c01b8005145a31f450786670046005405b801b006e00145168c7d0c7e23e44724037897a1a6434e80a7000a01048c68485017600da020c19f1d4645cc76c402f833e1c9484d8ea280372a9400ac04d005e0054020807900363fc407e404d805e0054020801b07aa29fa017c0150082006c7258053005e0054020802300d23dbc0118041002a00bc0298055003603ac267894711c245cc026894880d3015400d89fd16863dbc8b980eb009a2d1202ac4bb0036392c7b74053802a3fc2026c37b014d00be00a80410036392c7f880bb221e006c719401580823e443e88015009a00bc00d89471686133c034402f803600540268ba5005e029c26c801b115612144958e8f03ea0a32017c01b1f221f643858b9116c200bc06480bb105e2d9a026c01b002a01345a1801b16c22a1a026c015003601345c880410faa11a403e804b15ad013667d8dd500a900560208053002a3c0c00d8f771992242200ac0530082006c2ee804d005e005403d404d80a601342ee805308520156020801b117a358c02a8f6e80a7006c0208053127e3e443e8865f05ce45ba029c0530082006c03784cb00e200bc03e80bb08d2032452d407d80f63e443ec870b1256397407681af1e16146413786b480e30104029806f00963e443e8801b0cbe22f48b7406f8082006c47b85cb00360104029806f1ede012c45e406f803645ac1ba8e131211014e02980410ea6006c7c889490fa2132c034c65f1e0643e2029c04100363d447bb893e8083014c0208f3d00362a22020c075008201a479e801b150d01a67c887d70da6294c00d88f904ea01a45258a7c80d343ec06a82c305da471413040418c2a427c0e38b230d421aa432d864f00821dfa02ac01b013d014e79e8e0d00f5008e02a8023154a010c6ab80a700a6141402181cf154a3dbc19e823f11d90156011801b07aa25ea011c0530a0a006c25d805500d223444cb805308d2199c34087cf1c62006c0378071221e10d4011897a80e3014c33386810f9e38c400d82e512f6008c4ae406f8036014c33386810fb21c2c3eb86d3014e034449283db1e6e412427389b506722682034c05500de2a941d380a700a601c434d82e510162554234820912ae01a406880dd0eaa2584039d079000501a634287d70da6029c02983db20920ce40344071874e2a9405380530a0a12ec0388f6f067a193406e84690eaa000c421839717f101c655280530a0a12ec4768f6e80df2a9402985050976232c6ab88c708d2129a02ac2e702fa014c28284bb003601bc2348055221e25ec21a80cd12d9015602a80d100de014c23485050976443c05383a7154a00cc0fc833d1166004c393406f80a6141425d801b132e2a944aa80df13310156029801b0c0e01544cb8aa50cce23b45b1405580a611a428284bb0ba2443a029c05300f6014c053801300aa0e9c552820103f2041c45980d11992256c2e983d5097604d202ac01b199226ba029c05321f603a41ea8f910fa21db488f8cc9133e12ec06240539f221f4c79e801b0cbe25ec4648aa5015e254a01ec4bb007a0c742c2403384020e9a018c4bd1d1a12ea00dc03107aa006a018c07b16c2006e5848f910fa21e843b6801b15e6014a00dcf3d0baa3e443e887a10cbe24ac0f78e2f00363b642f9401b9256006c7c887d10f4207bc717869d0061006e7c887d30036197c0198f3d00aa175403784bb1e1a179a037cf910fa6197c67d80031e1a3f5a02acd271f221f443d081ef00dd00ce025801a806324a45488b4c803700cc00d86bf032a154c87690fb0586312200dc033032a3e443e887a1003601c4717401b80e6015401981951f221f443d085530cfe029c8769129058607bc89582031dc63034000801b03c6024c6e885a50cf60f5403e85e1006236ac6e68cc9043901f66e8857b1ba501ce02a8033032a43ec0748f3d11ce0f5450184cf223e1b54505407183de43b202ac10f199200ce2a980550066141408540559e7a2c22019c0550baa197c0388f910fa61f443d08033125607bc039855c8067262414d8f9100661f4202ac9891f221f4433f8055021e237c7c887d100e2197c03c80030baa025a03ccded014d01ce18683111fae02b4796800280e301f470a8f9105361f4479e81231ea9015614d812300a901be2ea83e880d32a944af405d88ba02b2022c05d15b22a2c87d82c3008a138c0018f3d129605e40b48d7b199213e2022c05d15162b6487d82c321da01bc02286c10119011656c90fb21da0b0c5b5804500d2252a037cad9225243b416190fb0536) (ReplayFast.packedGroup 6 0x3c1618013004a021c2f480030cc602446548ca50086180c3de82771911000e008800f000a00241618013004a021c2f4866d053643ec005801900ea003405785f31f7a040c3e084e10d521b04307827505da04c43f58c292386000a009c0050016003c876801905360b0c008800d03de01d400a8069010e44ac31d400f80160064008800f0e5a00cc015802f009e15c2007c01b010e00140058009001e08dc167801305560ccc720401b802217a4008800d001600bc019804705ca198c527400380d6000a00cc005059e2c8c0e381010c2a46cc3d782ec801b00340028a530975002e0058011000a006487681fd002a07bc2f2879f003612ec16c8fba80370044002801921da07f400a81ef1c5e1e8416186c101dd0066002801915de00540058047062a1334008800515da27e41ed82e7006e294c0154019800a021c6648019002a004401b80f9008d006625f8004802300440118019000a002414990ed001e0aac72d8015053200a4607801b0666269200dc0af010e011c029803300fa1d6a00cc0110046006400280090526006c007801d004207e41009120804300440118019003600a4029803700220014011801900421cb435f84bb052602bc4f2861500e9008600d80290119006e0028293003600140048293005243ec0748021000a1afc057805500ca08e403d8056805300140048013005a167c014803f041500b600280090526048400783351aa10046008802d05ce012a016cf3d0061008e16780048033332400240118016008c0088015015e02ca008c0230cc602bc26680050022006402080350df6091c02581ef1645006600281fd21da00c2008c275015e008c33184cd0bde1bd40028009005a004400c8030806b08c4005401180820044005402d800a002c05785df15de07f40438071014a097a008c0870462018a002c005009a01bc00580af000a02b4331800d00f201843e08885002e00b41188011007900b662f86f50bca198c8f2906f002a021c48a803d00e60122008c5e50152183c00a8275122a177c0fe825f014a021a002c06f001600140088015005a07bc2ad80ad00f100b669388848023177403f4005815e0214056800d00ee001400a802d007a0c540f8803a800b00b405680af000a01dc44280170b3e221400b805100220b1401f803480ff01fc68981fd022e0262057c5cb001500ee01d800a815b3cf444240ab86b202b2053c3510159028e23080ac813f119c056409d893613fa001c4b50005025e2698002812b103c00140938a02321427f407b898e1392008c4c7002101a6330880080cf031c1f54049899a019a006c07b001a12ac034404587ae02b2005c00b0091005600a804481230054067408d802a22e2027c015009d021e00a8146810b00544c0407d802a2baa03dc015123101e600a884480ef00541784075802a10f2039c0150ec5003600a800c80e300545d5406f802a2ada035c015206901a600a902680cb00544524057802a225202ac0151111014e00a8a6e80a3005456a404d802a2b92025c01512a1012600a8ae2808f00545304043802a2812020c015146100f600a89e8806f00545424033802a2752018c015152900be00a89708057005447e4023802a2d42005c01500162d3c0198a9280170054015800b173a00c4011894f001200bc00188c3019204445ba813b008900ce00a802b00162e74018802f0006008c4a7816905ce002446186631b4a10042708b7508f243b489490fb03ea3e8c602400b804600cc282800a80670054015804b152500c600a8f57002a07fc496402f80560a4c00a802f129e0b9c1ea883b169e1a54015803100161b042698da300d60112005c00b0063005401580cd1525002e00a8baf001200ac00581fd21da2a4a017c01507aa294c25d8b4f1f9a00540e3802b00ae2ebc5298b9d07b6230c004802f059e040459187591a9e07bc0558044805f00541868315008a07f448a81f708ee021a015c015152600bc015867b09a900be00a802b008a008c1ea883b129e26fc5178047028d00ae00a83d5169e198c011883b002626fc0048a2f05ca230c0158147149a2a4c5d780dd21d900ae00a82cf0046253c0048a2f0b2a39cc04280771a61008e00a8f3d1525002e00a894f173a002c5ba8339002a212c4a782e7173a002c5ba804502561fc40118661028e3e340e0850f1105008e00a8661173a0ce40a3802b1f1900860fc8e35003b008406e8c62803743b487d86bf189100661618024802b00bc1ea8015154a006c00a801d020e00bc00c8023014e0e9c0fc88e50062206c35386148063004c418401b802a007400c801b0046199c053833901761a0c3e8876d0976443c2e28a0110360c346c18a6a804700c47c887d70da6008c8b9801b003a292c4e64031803612ec5838015003a00bc00d82e505ce00c42ed86bf139a235c01b89c6806300744e94019803a006c25d802f002a00c42ed81ff0d7e00cc00c805113a212ec2e58f910fa23b9432f90f911ae123c00183870fdd006601e89ff145236547bb90790032238a01ec4bb1b2a0b943cc4037891e01ca019c66720ee2bdc4e640318976197c7c887d1006217cc552803305ca287450d90e1143d00ce7c887d70da600cc4e983db209100ce4e28a4b13a500c65528a2c803b3cf401780a7002a0b0c0128aa5003600747c887d10976)) (q (ReplayFast.packedGroup 4 0x28f44b3800f0b36168c51f8013146e20b419881250021004e0018a3d001e166c51f853f001628ec04081151469003e0018a25146e002c51d8081092e28d4006c45b1c09002e001800d1cc2002c37085a1092240646648967147e28f4007801193863ba4521400f8006002c664800d0dc228fc4168e610b4228f429f811b146e1ae4248868f0c9e0ab407480a101b628d2006c0030016332408d8a37000a020424a8b03146a19cc02e8cef21a645146f880a71bf9002e7168002801309dc5214005800a0024060800a8013000c7ba8009010604040ef8027027e065a004c0090017009c07940098006002c0408f75002e002404580bd00b6003408d848323de1aa445380110006022c453811b011e0224049809d012a0c0c88a80f4801b000c05e808f0116003459c87e7012e032a006c003001a02f404580811eea005c0048533001e06f4008ca3b002e002451a88eb013e33546c8850f1bf9003e05e800d00b6022c044801702ba04bc00f8d8e801b022c0a682ad10ca002400b80bf11d5002e001808110c612ec005800d0c9e196434686a7056607bc0138089077e159400b8009108228d451e80070baa39d2006cead0005002e0018ae10072053402f8e65011e0d22002c2d3000700140018b61110900161ea8003800a002400580110c0e) (q (ReplayFast.packedGroup 3 0x14007809f001200344888003000209f466e82230906158c6ef80a7228a3782007c00300b21d642d0903f0522003648890f4800b000c0408a35000e002c51d800502e2168424b800d146d002600380090eb2003a004c003000e01644b3829113860024674400f8006001c02c800b14760fbc0228cec800f000c0408a3d001e28d400380130006004451f80b5001e002c51d83ef008a37ba009c00f06490046001800f0ade00442d386b723de000c0078a3d12ce002c0408a370ce228ec051853f097628d400383fd083e1dc437686ef0de6156405582210ae900460018a3d001e02045708a35000e434c6f9400f8006) (ReplayFast.packedGroup 2 0x182d3000605140018001002e40fc0018001053619dc15d80050572049c03391f70d42318404d90b2800b000c52880168003000c00380010f8a039c2c985470d4e07e4100806d0aca0bec89040018006001c02c800119260a4409282fb1ad50006001800b1476020451a8967000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31049 : (runProg 6 (evenMask 217) (s31049,get4 s31049 0) p31049).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4605 := (m.poolC true [42, 52] [2] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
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
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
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
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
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
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h29 h31 h38 h52 h63 h64 h76 h84 h90 h93 h94 h99 h102 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u32 := (R u63 (R u31 (R u29 Z1557 29) 31) 63)
  have u27 := (R u63 (R u31 (R u29 Z1566 29) 31) 63)
  have u23 := (R u63 (R u31 (R u29 Z1568 29) 31) 63)
  have u15 := (R u63 (R u31 (R u29 Z1569 29) 31) 63)
  have u35 := (R u99 Z1765 99)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s31049 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4084,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 Z910 90),(R Z5273 u117 117),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u57 Z2095 57),Z6124,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7762 u28 28),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R Z296 u102 102),Z4563,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1210,(R (R Z5490 u27 27) u117 117),Z1210,Z1210⟩,⟨(R u76 Z2277 76),Z6476,(R u76 Z2277 76),(R u76 Z2277 76)⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R Z4981 u32 32),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u65 Z1695 65),Z5681,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2452 u127 127),(R Z6876 u52 52),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3422⟩,⟨⟨Z654,(R (R Z5125 u32 32) u84 84),Z654,Z654⟩,⟨(R u38 Z1873 38),(R Z5824 u117 117),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u99 Z2649 99),Z7384,(R u99 Z2649 99),(R u99 Z2649 99)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4239 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z973,Z5296,Z973,Z973⟩,⟨Z2159,(R Z6228 u52 52),Z2159,Z2159⟩,Z2917⟩,⟨⟨(R u7 Z335 7),Z4655,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1276 121),(R Z5593 u32 32),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2306,(R Z6553 u28 28),Z2306,Z2306⟩,(R u126 Z3195 126)⟩,⟨⟨(R u76 Z523 76),Z5013,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1754,Z5705,Z1754,Z1754⟩,⟨Z2487,(R Z6972 u28 28),Z2487,Z2487⟩,Z3488⟩,⟨⟨(R u71 Z733 71),(R Z5159 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u38 Z1939 38),Z5854,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2706,Z7511,Z2706,Z2706⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4351 u27 27),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1079,(R (R (R Z5439 u27 27) u32 32) u117 117),Z1079,Z1079⟩,⟨(R Z2215 u35 35),Z6296,(R Z2215 u35 35),(R Z2215 u35 35)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z367 71),(R Z4715 u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1393 u95 95),(R Z5623 u32 32),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u62 Z2354 62),(R Z6684 u52 52),(R u62 Z2354 62),(R u62 Z2354 62)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u76 Z581 76),(R Z5038 u117 117),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u99 Z1808 99),Z5772,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u57 Z2512 57),(R Z7032 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3545⟩,⟨⟨(R u76 Z791 76),(R Z5190 u84 84),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z5968,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R Z2744 u61 61),(R (R Z7595 u28 28) u52 52),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3827⟩⟩,⟨⟨⟨Z194,(R Z4447 u32 32),Z194,Z194⟩,⟨(R Z1126 u94 94),(R Z5471 u27 27),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2247,Z6384,Z2247,Z2247⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u65 Z428 65),Z4931,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u31 (R u29 Z1461 29) 31),(R (R Z5647 u32 32) u117 117),(R u31 (R u29 Z1461 29) 31),(R u31 (R u29 Z1461 29) 31)⟩,⟨Z2401,(R Z6808 u28 28),Z2401,Z2401⟩,Z3359⟩,⟨⟨(R u76 Z597 76),(R (R Z5069 u84 84) u117 117),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u99 Z1848 99),Z5799,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2590,Z7284,Z2590,Z2590⟩,Z3675⟩,⟨⟨(R u65 Z845 65),(R Z5241 u32 32),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2055,Z6040,Z2055,Z2055⟩,⟨Z2825,(R Z7692 u28 28),Z2825,Z2825⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4116,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z940 u23 23),Z5278,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u121 Z2115 121),Z6168,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2881,(R Z7767 u28 28),Z2881,Z2881⟩⟩,⟨⟨(R u71 Z318 71),Z4584,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1223,(R Z5496 u27 27),Z1223,Z1223⟩,⟨(R u76 Z2281 76),(R Z6493 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3115⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z4985 u32 32),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u65 Z1703 65),Z5687,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2456,(R Z6891 u28 28),Z2456,Z2456⟩,Z3428⟩,⟨⟨Z677,(R Z5132 u84 84),Z677,Z677⟩,⟨Z1885,(R Z5832 u117 117),Z1885,Z1885⟩,⟨Z2657,(R Z7413 u28 28),Z2657,Z2657⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4248,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5303 u117 117),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2171,Z6244,Z2171,Z2171⟩,Z2923⟩,⟨⟨(R u7 Z339 7),(R Z4679 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u90 Z1328 90),(R Z5608 u32 32),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2318 u61 61),(R Z6565 u28 28),(R Z2318 u61 61),(R Z2318 u61 61)⟩,(R u126 Z3202 126)⟩,⟨⟨Z532,(R Z5017 u117 117),Z532,Z532⟩,⟨(R Z1761 u102 102),(R Z5757 u117 117),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2493,(R Z6993 u28 28),Z2493,Z2493⟩,Z3501⟩,⟨⟨(R u71 Z746 71),(R (R Z5168 u84 84) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u38 Z1947 38),Z5860,(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨(R Z2716 u84 84),Z7553,(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4363 u27 27),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1099,(R Z5445 u27 27),Z1099,Z1099⟩,⟨(R u99 Z2223 99),Z6328,(R u99 Z2223 99),(R u99 Z2223 99)⟩,(R u121 Z2954 121)⟩,⟨⟨Z386,(R (R Z4908 u32 32) u84 84),Z386,Z386⟩,⟨(R u76 Z1426 76),(R (R Z5628 u32 32) u117 117),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u62 (R u38 Z2362 38) 62),Z6700,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,Z3319⟩,⟨⟨(R u76 Z585 76),Z5044,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5780,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R u121 Z2541 121),Z7067,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3591⟩,⟨⟨(R u76 Z797 76),(R Z5213 u27 27),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u71 Z2018 71),Z5984,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2777 62),(R Z7641 u52 52),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4459 u32 32),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5476 u27 27),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2254,Z6404,Z2254,Z2254⟩,(R u57 Z3020 57)⟩,⟨⟨Z440,Z4935,Z440,Z440⟩,⟨(R u62 Z1520 62),Z5665,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u63 Z2409 63),(R Z6829 u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3376⟩,⟨⟨(R u29 Z609 29),(R (R Z5090 u27 27) u84 84),(R u29 Z609 29),(R u29 Z609 29)⟩,⟨(R u99 Z1852 99),Z5804,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R Z2610 u122 122),Z7303,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3696⟩,⟨⟨(R u65 Z853 65),(R Z5245 u32 32),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2074,Z6056,Z2074,Z2074⟩,⟨(R u63 Z2830 63),(R Z7696 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4175 u84 84) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z958,Z5286,Z958,Z958⟩,⟨(R u121 Z2123 121),Z6184,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2902 u64 64),(R Z7813 u52 52),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4607 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1230 u84 84),(R (R Z5503 u27 27) u117 117),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2285,Z6516,Z2285,Z2285⟩,(R Z3121 u122 122)⟩,⟨⟨Z493,(R Z4989 u32 32),Z493,Z493⟩,⟨(R u38 Z1724 38),Z5691,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2472,(R Z6922 u28 28),Z2472,Z2472⟩,Z3455⟩,⟨⟨Z683,(R Z5136 u84 84),Z683,Z683⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z5839 u117 117),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨Z2693,(R Z7449 u28 28),Z2693,Z2693⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4332 u27 27),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1032 29),Z5310,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R Z2185 u122 122),Z6264,(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z2927⟩,⟨⟨(R u7 Z343 7),Z4688,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5612 u32 32),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2336,Z6628,Z2336,Z2336⟩,(R u63 (R u31 Z3230 31) 63)⟩,⟨⟨(R u76 Z573 76),Z5022,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u99 Z1793 99),Z5762,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2501,(R (R Z6999 u28 28) u52 52),Z2501,Z2501⟩,Z3517⟩,⟨⟨Z773,(R Z5175 u84 84),Z773,Z773⟩,⟨Z1977,Z5874,Z1977,Z1977⟩,⟨Z2723,Z7577,Z2723,Z2723⟩,Z3803⟩⟩,⟨⟨⟨Z141,(R Z4424 u32 32),Z141,Z141⟩,⟨Z1103,(R (R Z5450 u27 27) u117 117),Z1103,Z1103⟩,⟨(R u99 Z2232 99),Z6340,(R u99 Z2232 99),(R u99 Z2232 99)⟩,(R u121 Z2958 121)⟩,⟨⟨(R u1 Z398 1),(R Z4915 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 Z1433 90),(R Z5633 u32 32),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u62 (R u38 Z2368 38) 62),(R Z6712 u52 52),(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,Z3326⟩,⟨⟨(R u76 Z589 76),Z5054,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1831,Z5786,Z1831,Z1831⟩,⟨(R Z2556 u117 117),(R Z7132 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3620⟩,⟨⟨(R u76 Z803 76),(R (R Z5218 u27 27) u117 117),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u71 Z2023 71),Z6008,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u38 Z2786 38) 62),(R (R Z7650 u28 28) u52 52),(R u62 (R u38 Z2786 38) 62),(R u62 (R u38 Z2786 38) 62)⟩,Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4475,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5481 u27 27),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2269,Z6432,Z2269,Z2269⟩,(R u57 Z3032 57)⟩,⟨⟨(R Z462 u12 12),(R Z4957 u27 27),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1655 u94 94) u95 95),Z5670,(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨Z2432,(R (R Z6846 u28 28) u52 52),Z2432,Z2432⟩,Z3385⟩,⟨⟨Z638,(R (R Z5100 u27 27) u84 84),Z638,Z638⟩,⟨Z1856,Z5809,Z1856,Z1856⟩,⟨(R (R Z2634 u35 35) u52 52),Z7337,(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,Z3712⟩,⟨⟨Z877,Z5251,Z877,Z877⟩,⟨(R Z2078 u102 102),Z6080,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u63 Z2839 63),(R Z7744 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4195 u27 27),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z967 u67 67) u84 84),Z5290,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2131,Z6213,Z2131,Z2131⟩,⟨Z2911,(R Z7844 u52 52),Z2911,Z2911⟩⟩,⟨⟨(R u71 Z331 71),Z4631,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1235,(R Z5589 u32 32),Z1235,Z1235⟩,⟨Z2289,(R Z6528 u52 52),Z2289,Z2289⟩,(R u62 Z3191 62)⟩,⟨⟨(R (R Z517 u12 12) u27 27),Z4995,(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨Z1741,(R Z5698 u117 117),Z1741,Z1741⟩,⟨(R Z2480 u64 64),(R Z6949 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3470⟩,⟨⟨(R Z701 u94 94),(R (R Z5153 u84 84) u117 117),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u38 Z1928 38),Z5844,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2698,(R Z7499 u52 52),Z2698,Z2698⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4343 u27 27),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5435 u27 27) u32 32),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2189,Z6281,Z2189,Z2189⟩,(R u57 Z2935 57)⟩,⟨⟨(R u71 Z363 71),Z4703,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1389 u95 95),(R Z5617 u32 32),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2346,(R Z6668 u52 52),Z2346,Z2346⟩,(R u126 Z3302 126)⟩,⟨⟨(R u76 Z577 76),(R Z5032 u117 117),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u99 Z1799 99),Z5768,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2505,(R Z7025 u52 52),Z2505,Z2505⟩,Z3527⟩,⟨⟨(R (R (R Z783 u12 12) u15 15) u32 32),(R Z5181 u84 84),(R (R (R Z783 u12 12) u15 15) u32 32),(R (R (R Z783 u12 12) u15 15) u32 32)⟩,⟨(R u7 Z1992 7),Z5942,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2738,(R Z7591 u28 28),Z2738,Z2738⟩,Z3823⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4437 u32 32),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1114,(R Z5466 u27 27),Z1114,Z1114⟩,⟨Z2242,Z6356,Z2242,Z2242⟩,(R u121 Z2962 121)⟩,⟨⟨(R u65 Z421 65),(R Z4924 u32 32),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u31 (R u29 Z1449 29) 31),(R Z5641 u32 32),(R u31 (R u29 Z1449 29) 31),(R u31 (R u29 Z1449 29) 31)⟩,⟨(R u126 Z2386 126),Z6761,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3352⟩,⟨⟨(R u76 Z593 76),(R Z5065 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R Z1842 u35 35) u52 52),Z5793,(R (R Z1842 u35 35) u52 52),(R (R Z1842 u35 35) u52 52)⟩,⟨(R Z2584 u52 52),(R Z7217 u28 28),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3670⟩,⟨⟨(R u1 Z817 1),(R Z5237 u32 32),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u38 Z2042 38),Z6020,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z7676 u52 52),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,Z3863⟩⟩,⟨⟨⟨Z268,Z4495,Z268,Z268⟩,⟨(R (R Z1203 u23 23) u32 32),(R Z5485 u27 27),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2273,Z6452,Z2273,Z2273⟩,(R u121 Z3058 121)⟩,⟨⟨(R u76 Z470 76),(R Z4961 u27 27),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u1 Z1666 1),(R Z5676 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2448 u127 127),(R Z6861 u52 52),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3412⟩,⟨⟨(R Z650 u93 93),(R (R Z5119 u32 32) u84 84),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1863,Z5817,Z1863,Z1863⟩,⟨Z2643,(R Z7358 u28 28),Z2643,Z2643⟩,Z3719⟩,⟨⟨(R u90 Z899 90),Z5269,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z2082 u102 102),Z6092,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z2858,(R Z7756 u28 28),Z2858,Z2858⟩,(R Z3914 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4096,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z913 u84 84),Z5274,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u57 Z2097 57),Z6128,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z2876 u127 127),(R Z7763 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R Z297 u102 102),Z4564,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1212,(R Z5491 u27 27),Z1212,Z1212⟩,⟨(R u76 Z2278 76),Z6484,(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R u76 Z479 76),(R Z4982 u32 32),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5683 u117 117),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R Z2453 u127 127),(R Z6879 u52 52),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3424⟩,⟨⟨Z657,(R Z5128 u84 84),Z657,Z657⟩,⟨(R u38 Z1874 38),Z5825,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u99 Z2651 99),Z7388,(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4240 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z976,(R Z5299 u117 117),Z976,Z976⟩,⟨Z2161,Z6232,Z2161,Z2161⟩,Z2920⟩,⟨⟨(R u7 Z336 7),Z4667,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1277 121),(R (R Z5594 u32 32) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2310,(R Z6560 u28 28),Z2310,Z2310⟩,(R u126 Z3197 126)⟩,⟨⟨(R u76 Z525 76),Z5014,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1758,Z5754,Z1758,Z1758⟩,⟨Z2488,Z6978,Z2488,Z2488⟩,Z3489⟩,⟨⟨(R u71 Z736 71),(R Z5162 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u38 Z1943 38),Z5855,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2709,(R Z7512 u28 28),Z2709,Z2709⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4352 u27 27),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1082,(R (R Z5440 u27 27) u32 32),Z1082,Z1082⟩,⟨(R u99 Z2217 99),Z6300,(R u99 Z2217 99),(R u99 Z2217 99)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z368 71),(R Z4716 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u90 Z1421 90),(R Z5625 u32 32),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u62 (R u38 Z2356 38) 62),Z6685,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,(R Z3315 u127 127)⟩,⟨⟨(R u76 Z582 76),Z5039,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z5775 u117 117),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R u57 Z2516 57),Z7048,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3547⟩,⟨⟨Z794,(R (R Z5209 u27 27) u32 32),Z794,Z794⟩,⟨(R u71 Z2012 71),Z5972,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2745 u61 61),(R Z7596 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4451 u32 32),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1127 u94 94),(R Z5473 u27 27),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2248,Z6392,Z2248,Z2248⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u65 Z430 65),Z4932,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R u29 Z1472 29) u61 61),(R (R Z5648 u32 32) u117 117),(R (R u29 Z1472 29) u61 61),(R (R u29 Z1472 29) u61 61)⟩,⟨Z2402,(R Z6816 u52 52),Z2402,Z2402⟩,Z3372⟩,⟨⟨(R u76 Z598 76),(R Z5070 u84 84),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u99 Z1849 99),Z5800,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨Z2602,Z7287,Z2602,Z2602⟩,Z3677⟩,⟨⟨(R u65 Z847 65),(R Z5242 u32 32),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2061,Z6044,Z2061,Z2061⟩,⟨Z2826,(R Z7693 u28 28),Z2826,Z2826⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4124 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z941 u27 27),Z5282,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u121 Z2117 121),Z6172,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2888,(R (R Z7768 u28 28) u52 52),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z320 71),Z4596,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1224,(R Z5497 u27 27),Z1224,Z1224⟩,⟨Z2282,(R Z6496 u28 28),Z2282,Z2282⟩,(R Z3118 u122 122)⟩,⟨⟨(R u90 Z483 90),(R Z4986 u32 32),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u65 Z1704 65),Z5688,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2459,Z6901,Z2459,Z2459⟩,Z3441⟩,⟨⟨Z678,(R Z5133 u84 84),Z678,Z678⟩,⟨Z1897,(R Z5833 u117 117),Z1897,Z1897⟩,⟨(R u99 Z2658 99),Z7418,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4319 u27 27) u32 32),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z996 u28 28) u52 52),Z5305,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2177,Z6248,Z2177,Z2177⟩,Z2924⟩,⟨⟨(R u7 Z340 7),(R Z4680 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5609 u32 32),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2319 u61 61),(R Z6568 u28 28),(R Z2319 u61 61),(R Z2319 u61 61)⟩,(R u126 Z3207 126)⟩,⟨⟨Z535,Z5018,Z535,Z535⟩,⟨Z1762,Z5758,Z1762,Z1762⟩,⟨Z2495,(R Z6995 u28 28),Z2495,Z2495⟩,Z3503⟩,⟨⟨(R u71 Z749 71),(R Z5169 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u38 Z1948 38),(R Z5864 u117 117),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R Z2717 u84 84),Z7563,(R Z2717 u84 84),(R Z2717 u84 84)⟩,Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4364 u27 27),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1100,(R Z5446 u27 27),Z1100,Z1100⟩,⟨(R u99 Z2224 99),Z6329,(R u99 Z2224 99),(R u99 Z2224 99)⟩,(R u121 Z2955 121)⟩,⟨⟨Z387,(R Z4911 u84 84),Z387,Z387⟩,⟨Z1427,(R Z5629 u32 32),Z1427,Z1427⟩,⟨(R u62 Z2364 62),(R Z6704 u52 52),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3321⟩,⟨⟨(R u76 Z586 76),Z5045,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5781,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u121 Z2542 121),(R Z7072 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3595⟩,⟨⟨Z800,(R Z5214 u27 27),Z800,Z800⟩,⟨(R u71 Z2019 71),Z5988,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z7647 u28 28),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4463 u32 32),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5477 u27 27) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2256,Z6408,Z2256,Z2256⟩,(R u57 Z3021 57)⟩,⟨⟨Z447,(R (R Z4953 u27 27) u32 32),Z447,Z447⟩,⟨Z1649,Z5666,Z1649,Z1649⟩,⟨(R u63 Z2413 63),(R Z6837 u52 52),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3378⟩,⟨⟨(R Z621 u15 15),(R (R Z5094 u27 27) u84 84),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u99 Z1853 99),Z5805,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R Z2611 u122 122),Z7306,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3707⟩,⟨⟨(R u65 Z854 65),Z5248,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2075,Z6057,Z2075,Z2075⟩,⟨(R u63 Z2833 63),(R Z7732 u52 52),(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4180 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z961,Z5287,Z961,Z961⟩,⟨(R u121 Z2125 121),Z6188,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z2904 u52 52) u64 64),Z7833,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4615,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1231 u84 84),(R (R Z5504 u27 27) u117 117),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u76 Z2286 76),Z6520,(R u76 Z2286 76),(R u76 Z2286 76)⟩,(R Z3123 u122 122)⟩,⟨⟨(R (R (R Z514 u12 12) u15 15) u27 27),Z4992,(R (R (R Z514 u12 12) u15 15) u27 27),(R (R (R Z514 u12 12) u15 15) u27 27)⟩,⟨Z1726,(R Z5694 u117 117),Z1726,Z1726⟩,⟨(R Z2475 u64 64),Z6928,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3456⟩,⟨⟨Z689,(R Z5148 u84 84),Z689,Z689⟩,⟨(R Z1923 u117 117),Z5840,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2694,(R Z7452 u28 28),Z2694,Z2694⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4336 u27 27),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1046 u23 23),(R (R Z5431 u27 27) u32 32),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R Z2186 u122 122),Z6272,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z2928⟩,⟨⟨(R u7 Z344 7),(R Z4695 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z5613 u32 32) u117 117),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2342,Z6656,Z2342,Z2342⟩,(R u63 (R u31 Z3231 31) 63)⟩,⟨⟨(R u76 Z574 76),(R Z5025 u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u99 Z1794 99),(R Z5764 u117 117),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2502,(R Z7000 u28 28),Z2502,Z2502⟩,Z3519⟩,⟨⟨(R (R (R Z779 u12 12) u15 15) u32 32),(R Z5176 u84 84),(R (R (R Z779 u12 12) u15 15) u32 32),(R (R (R Z779 u12 12) u15 15) u32 32)⟩,⟨(R u7 Z1981 7),Z5894,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2729,(R Z7578 u28 28),Z2729,Z2729⟩,Z3805⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4429 u32 32),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1105,(R Z5451 u27 27),Z1105,Z1105⟩,⟨(R u99 Z2233 99),(R Z6344 u52 52),(R u99 Z2233 99),(R u99 Z2233 99)⟩,(R u121 Z2959 121)⟩,⟨⟨(R u1 Z401 1),(R Z4918 u84 84),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R (R Z5634 u32 32) u117 117),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u126 Z2377 126),Z6723,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3335⟩,⟨⟨(R u76 Z590 76),(R (R Z5060 u32 32) u84 84),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1833,Z5789,Z1833,Z1833⟩,⟨Z2560,(R Z7133 u28 28),Z2560,Z2560⟩,Z3653⟩,⟨⟨Z808,(R Z5219 u27 27),Z808,Z808⟩,⟨Z2030,Z6012,Z2030,Z2030⟩,⟨(R u62 Z2787 62),(R Z7651 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3860⟩⟩,⟨⟨⟨Z247,Z4477,Z247,Z247⟩,⟨(R Z1177 u95 95),(R Z5482 u27 27),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2270,Z6440,Z2270,Z2270⟩,(R u121 Z3046 121)⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z4958 u27 27),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R (R Z1656 u94 94) u95 95),Z5672,(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨Z2434,(R Z6847 u28 28),Z2434,Z2434⟩,Z3386⟩,⟨⟨(R Z646 u93 93),(R (R Z5115 u32 32) u84 84),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1857,(R Z5811 u117 117),Z1857,Z1857⟩,⟨(R Z2635 u52 52),(R Z7341 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3713⟩,⟨⟨(R Z885 u26 26),(R Z5254 u117 117),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z2079 u102 102),Z6084,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u63 Z2842 63),(R (R Z7746 u28 28) u52 52),(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4196 u27 27),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z968 u67 67) u84 84),Z5293,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z2136,Z6216,Z2136,Z2136⟩,⟨Z2913,Z7847,Z2913,Z2913⟩⟩,⟨⟨(R u71 Z332 71),Z4641,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5590 u32 32),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2295,Z6532,Z2295,Z2295⟩,(R u62 Z3192 62)⟩,⟨⟨(R (R (R Z518 u12 12) u15 15) u27 27),Z4996,(R (R (R Z518 u12 12) u15 15) u27 27),(R (R (R Z518 u12 12) u15 15) u27 27)⟩,⟨Z1746,Z5699,Z1746,Z1746⟩,⟨Z2482,Z6955,Z2482,Z2482⟩,Z3471⟩,⟨⟨(R Z702 u94 94),(R Z5154 u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u38 Z1931 38),(R Z5847 u117 117),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2700,(R Z7502 u28 28),Z2700,Z2700⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4344 u27 27),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5436 u27 27) u32 32),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2196,Z6284,Z2196,Z2196⟩,(R u57 Z2937 57)⟩,⟨⟨(R u71 Z364 71),Z4704,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1390 u95 95),(R Z5618 u32 32),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2347,Z6672,Z2347,Z2347⟩,(R u126 Z3303 126)⟩,⟨⟨(R u76 Z578 76),Z5033,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u99 Z1802 99),Z5769,(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨Z2506,Z7027,Z2506,Z2506⟩,Z3528⟩,⟨⟨Z787,(R Z5185 u84 84),Z787,Z787⟩,⟨(R u7 Z1993 7),Z5956,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2740 u61 61),(R Z7592 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3824⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4439 u32 32),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1121,(R Z5467 u27 27),Z1121,Z1121⟩,⟨Z2243,Z6360,Z2243,Z2243⟩,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z422 65),Z4927,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u31 (R u29 Z1450 29) 31),(R (R Z5643 u32 32) u117 117),(R u31 (R u29 Z1450 29) 31),(R u31 (R u29 Z1450 29) 31)⟩,⟨(R u126 Z2390 126),Z6776,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3353⟩,⟨⟨(R u76 Z594 76),(R Z5066 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u99 Z1845 99),Z5794,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2585,(R Z7236 u52 52),Z2585,Z2585⟩,Z3671⟩,⟨⟨(R u1 Z823 1),(R Z5238 u32 32),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u38 Z2044 38),(R Z6024 u52 52),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u126 Z2809 126),Z7679,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3866⟩⟩,⟨⟨⟨Z290,Z4556,Z290,Z290⟩,⟨(R Z1205 u23 23),(R Z5486 u27 27),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2274,(R Z6456 u28 28),Z2274,Z2274⟩,(R u121 Z3059 121)⟩,⟨⟨(R u90 Z472 90),(R (R Z4962 u27 27) u117 117),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5677,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2449,Z6869,Z2449,Z2449⟩,Z3413⟩,⟨⟨(R Z651 u93 93),(R (R Z5121 u32 32) u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1864,(R Z5819 u117 117),Z1864,Z1864⟩,⟨(R u99 Z2645 99),(R Z7359 u28 28),(R u99 Z2645 99),(R u99 Z2645 99)⟩,Z3722⟩,⟨⟨(R u90 Z907 90),Z5270,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z2083,Z6100,Z2083,Z2083⟩,⟨(R (R Z2872 u117 117) u127 127),(R (R Z7757 u28 28) u52 52),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R Z4064 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4103,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z917,Z5275,Z917,Z917⟩,⟨(R u57 Z2099 57),Z6148,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z7764 u28 28) u52 52),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R Z298 u102 102),Z4571,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1217,(R Z5492 u27 27),Z1217,Z1217⟩,⟨Z2279,(R Z6488 u52 52),Z2279,Z2279⟩,(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z4983 u32 32),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5684,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2454,Z6880,Z2454,Z2454⟩,Z3425⟩,⟨⟨Z663,(R Z5129 u84 84),Z663,Z663⟩,⟨(R u38 Z1876 38),Z5826,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R u99 Z2655 99),Z7389,(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3735⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4243,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z982,Z5300,Z982,Z982⟩,⟨Z2162,Z6236,Z2162,Z2162⟩,Z2921⟩,⟨⟨(R u7 Z337 7),Z4668,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u90 Z1316 90),(R Z5595 u32 32),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2313,(R (R Z6561 u28 28) u52 52),Z2313,Z2313⟩,(R u126 Z3198 126)⟩,⟨⟨(R u76 Z526 76),Z5015,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R Z1759 u102 102),Z5755,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2489,(R Z6980 u52 52),Z2489,Z2489⟩,Z3498⟩,⟨⟨(R u71 Z740 71),(R Z5163 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u38 Z1945 38),(R Z5857 u117 117),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R Z2714 u84 84),(R Z7520 u52 52),(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4356 u27 27) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1088,(R (R Z5441 u27 27) u32 32),Z1088,Z1088⟩,⟨(R u99 Z2220 99),Z6304,(R u99 Z2220 99),(R u99 Z2220 99)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z369 71),Z4723,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5626 u32 32),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u62 Z2358 62),Z6688,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3317⟩,⟨⟨(R u76 Z583 76),Z5040,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5776,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u57 Z2518 57),(R Z7058 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3550⟩,⟨⟨(R u76 Z795 76),(R Z5210 u27 27),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u71 Z2013 71),Z5976,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2772,(R Z7632 u52 52),Z2772,Z2772⟩,Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4453 u32 32) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1128 u94 94),(R Z5474 u27 27),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2250,(R Z6396 u52 52),Z2250,Z2250⟩,Z3018⟩,⟨⟨(R u65 Z431 65),(R Z4933 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5650 u32 32),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u63 Z2404 63),Z6825,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3373⟩,⟨⟨Z599,(R Z5071 u84 84),Z599,Z599⟩,⟨(R u99 Z1850 99),Z5802,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R Z2607 u122 122),Z7289,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3689⟩,⟨⟨(R u65 Z849 65),(R (R Z5243 u32 32) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2064,Z6048,Z2064,Z2064⟩,⟨(R u63 Z2827 63),(R Z7694 u28 28),(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4139 u32 32) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z942 u23 23) u27 27),Z5283,(R (R Z942 u23 23) u27 27),(R (R Z942 u23 23) u27 27)⟩,⟨(R u121 Z2119 121),Z6176,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z2899 u52 52) u64 64),Z7808,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z4603,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1228,(R (R Z5499 u27 27) u117 117),Z1228,Z1228⟩,⟨(R u76 Z2283 76),Z6512,(R u76 Z2283 76),(R u76 Z2283 76)⟩,(R Z3119 u122 122)⟩,⟨⟨(R u90 Z485 90),(R (R Z4987 u32 32) u117 117),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1712,(R Z5689 u117 117),Z1712,Z1712⟩,⟨Z2461,Z6912,Z2461,Z2461⟩,Z3443⟩,⟨⟨Z679,(R (R Z5134 u84 84) u117 117),Z679,Z679⟩,⟨(R Z1919 u102 102),Z5835,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u99 Z2659 99),(R Z7434 u28 28),(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4320 u27 27) u32 32),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,(R Z5307 u117 117),Z1023,Z1023⟩,⟨Z2180,Z6252,Z2180,Z2180⟩,Z2925⟩,⟨⟨(R u7 Z341 7),Z4683,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5610 u32 32),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2320 u61 61),Z6608,(R Z2320 u61 61),(R Z2320 u61 61)⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩,⟨⟨Z538,Z5019,Z538,Z538⟩,⟨(R Z1763 u102 102),Z5759,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2497,(R Z6996 u28 28),Z2497,Z2497⟩,Z3505⟩,⟨⟨(R Z754 u95 95),(R Z5170 u84 84),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u38 Z1949 38),Z5866,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R Z2718 u84 84),(R Z7566 u52 52),(R Z2718 u84 84),(R Z2718 u84 84)⟩,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4421 u32 32),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1101,(R Z5447 u27 27),Z1101,Z1101⟩,⟨(R u99 Z2226 99),Z6332,(R u99 Z2226 99),(R u99 Z2226 99)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u1 Z389 1),(R Z4913 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u76 Z1430 76),(R Z5630 u32 32),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6705,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,Z3323⟩,⟨⟨(R u76 Z587 76),Z5049,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1818,(R Z5783 u117 117),Z1818,Z1818⟩,⟨(R u121 Z2547 121),(R Z7097 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3596⟩,⟨⟨(R u76 Z801 76),(R Z5215 u27 27),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5992 u28 28),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u62 Z2781 62),(R Z7648 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4464 u32 32),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5478 u27 27),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2259,(R Z6412 u28 28),Z2259,Z2259⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z458,(R Z4954 u27 27),Z458,Z458⟩,⟨(R (R Z1653 u94 94) u95 95),(R Z5668 u117 117),(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R Z2423 u15 15),(R Z6843 u28 28),(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3382⟩,⟨⟨Z629,(R (R Z5096 u27 27) u84 84),Z629,Z629⟩,⟨(R u99 Z1854 99),(R Z5807 u117 117),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R Z2612 u122 122),(R Z7322 u28 28),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3708⟩,⟨⟨(R u65 Z856 65),Z5249,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2076,Z6060,Z2076,Z2076⟩,⟨(R u63 Z2836 63),(R Z7742 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4183 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z5288 u117 117),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u121 Z2126 121),Z6192,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2908,Z7834,Z2908,Z2908⟩⟩,⟨⟨(R u71 Z326 71),Z4616,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1233 u84 84),(R Z5506 u27 27),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u76 Z2287 76),Z6521,(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R (R Z515 u12 12) u15 15),Z4993,(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨(R u38 Z1729 38),Z5695,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R Z2477 u64 64),Z6931,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3458⟩,⟨⟨Z696,(R Z5150 u84 84),Z696,Z696⟩,⟨(R u38 Z1925 38),Z5841,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2695,Z7483,Z2695,Z2695⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4337 u27 27),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1072 u117 117),(R (R Z5433 u27 27) u32 32),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2187 u122 122),Z6273,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z2929⟩,⟨⟨(R u71 Z361 71),(R Z4696 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1376,(R Z5614 u32 32),Z1376,Z1376⟩,⟨Z2344,Z6660,Z2344,Z2344⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u76 Z575 76),Z5029,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u99 Z1796 99),Z5765,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2503,Z7012,Z2503,Z2503⟩,Z3522⟩,⟨⟨(R (R Z780 u12 12) u15 15),(R Z5178 u84 84),(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,⟨(R u7 Z1986 7),Z5906,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2731,(R Z7586 u52 52),Z2731,Z2731⟩,Z3806⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4431 u32 32),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1108,(R Z5452 u27 27),Z1108,Z1108⟩,⟨(R u99 Z2235 99),Z6348,(R u99 Z2235 99),(R u99 Z2235 99)⟩,(R u121 Z2960 121)⟩,⟨⟨(R u65 Z415 65),(R Z4919 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u76 Z1439 76),(R Z5636 u32 32),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2380 126),Z6725,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3337⟩,⟨⟨(R u76 Z591 76),(R Z5063 u84 84),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1836,Z5790,Z1836,Z1836⟩,⟨(R Z2581 u52 52),Z7183,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3656⟩,⟨⟨Z811,(R Z5220 u27 27),Z811,Z811⟩,⟨Z2035,Z6016,Z2035,Z2035⟩,⟨(R u62 (R u38 Z2789 38) 62),Z7663,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,Z3861⟩⟩,⟨⟨⟨(R u38 Z265 38),Z4485,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1182,(R Z5483 u27 27),Z1182,Z1182⟩,⟨Z2271,(R Z6444 u52 52),Z2271,Z2271⟩,(R u121 Z3047 121)⟩,⟨⟨(R (R Z466 u12 12) u26 26),(R Z4959 u27 27),(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨(R Z1658 u94 94),Z5673,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2438,Z6857,Z2438,Z2438⟩,Z3388⟩,⟨⟨Z647,(R (R Z5117 u32 32) u84 84),Z647,Z647⟩,⟨Z1860,(R Z5812 u117 117),Z1860,Z1860⟩,⟨(R (R Z2637 u35 35) u52 52),(R Z7356 u28 28),(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩,Z3716⟩,⟨⟨(R u90 Z895 90),Z5256,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z2080 u102 102),Z6088,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R Z2848 u23 23),(R Z7747 u28 28),(R Z2848 u23 23),(R Z2848 u23 23)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4203 u32 32),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z969 u67 67),(R Z5294 u117 117),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z2151,Z6220,Z2151,Z2151⟩,Z2914⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4643,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5591 u32 32),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2297,(R Z6548 u28 28),Z2297,Z2297⟩,(R u62 Z3193 62)⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R Z4998 u117 117),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨Z1752,(R Z5702 u117 117),Z1752,Z1752⟩,⟨Z2484,(R Z6957 u52 52),Z2484,Z2484⟩,Z3472⟩,⟨⟨(R Z703 u94 94),(R Z5155 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u38 Z1936 38),(R Z5848 u117 117),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2703,Z7508,Z2703,Z2703⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4347 u27 27),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1076,(R (R Z5437 u27 27) u32 32),Z1076,Z1076⟩,⟨(R Z2210 u35 35),(R Z6288 u52 52),(R Z2210 u35 35),(R Z2210 u35 35)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z365 71),(R Z4711 u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1391,(R Z5619 u32 32),Z1391,Z1391⟩,⟨Z2348,Z6677,Z2348,Z2348⟩,(R u126 Z3304 126)⟩,⟨⟨(R u76 Z579 76),Z5034,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u99 Z1803 99),(R Z5770 u117 117),(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨Z2507,Z7028,Z2507,Z2507⟩,Z3531⟩,⟨⟨Z788,(R (R Z5187 u84 84) u117 117),Z788,Z788⟩,⟨(R u7 Z1997 7),Z5960,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2741 u61 61),(R Z7593 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3825⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4441 u32 32),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1123 u94 94),(R Z5468 u27 27),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2244,(R Z6364 u28 28),Z2244,Z2244⟩,(R (R u121 Z2964 121) u122 122)⟩,⟨⟨(R u65 Z424 65),Z4929,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u31 (R u29 Z1458 29) 31),(R Z5644 u32 32),(R u31 (R u29 Z1458 29) 31),(R u31 (R u29 Z1458 29) 31)⟩,⟨(R u126 Z2393 126),(R Z6796 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3355⟩,⟨⟨(R u76 Z595 76),(R Z5067 u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u99 Z1846 99),Z5796,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R Z2586 u52 52),(R Z7252 u28 28),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3672⟩,⟨⟨(R u65 Z840 65),(R Z5239 u32 32),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u38 Z2046 38),Z6028,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u126 Z2813 126),(R Z7685 u52 52),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3868⟩⟩,⟨⟨⟨Z294,Z4557,Z294,Z294⟩,⟨(R (R Z1206 u23 23) u32 32),(R Z5488 u27 27),(R (R Z1206 u23 23) u32 32),(R (R Z1206 u23 23) u32 32)⟩,⟨(R u76 Z2275 76),Z6464,(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R u121 Z3060 121)⟩,⟨⟨Z473,(R Z4964 u27 27),Z473,Z473⟩,⟨(R u65 Z1692 65),Z5678,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2450 u127 127),Z6870,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3415⟩,⟨⟨Z652,(R (R (R Z5123 u32 32) u84 84) u117 117),Z652,Z652⟩,⟨Z1870,Z5820,Z1870,Z1870⟩,⟨Z2646,(R (R Z7360 u28 28) u52 52),Z2646,Z2646⟩,Z3725⟩,⟨⟨(R u90 Z908 90),Z5271,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u57 Z2086 57),Z6112,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7759 u28 28),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,(R Z4069 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4115,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z938 u23 23) u27 27),Z5277,(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨(R u121 Z2112 121),Z6152,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2878,(R Z7765 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R (R (R u7 Z317 7) u15 15) u23 23),Z4583,(R (R (R u7 Z317 7) u15 15) u23 23),(R (R (R u7 Z317 7) u15 15) u23 23)⟩,⟨Z1222,(R (R Z5495 u27 27) u117 117),Z1222,Z1222⟩,⟨Z2280,Z6492,Z2280,Z2280⟩,Z3114⟩,⟨⟨(R u76 Z481 76),(R Z4984 u32 32),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5685,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2455,(R Z6883 u52 52),Z2455,Z2455⟩,Z3427⟩,⟨⟨Z676,(R Z5131 u84 84),Z676,Z676⟩,⟨(R u38 Z1879 38),Z5829,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u99 Z2656 99),Z7392,(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3737⟩⟩,⟨⟨⟨Z35,Z4247,Z35,Z35⟩,⟨(R (R Z992 u28 28) u52 52),Z5301,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2164,Z6240,Z2164,Z2164⟩,Z2922⟩,⟨⟨(R u7 Z338 7),Z4675,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u90 Z1322 90),(R Z5596 u32 32),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2316 u61 61),(R (R Z6564 u28 28) u52 52),(R Z2316 u61 61),(R Z2316 u61 61)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u76 Z529 76),Z5016,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1760 u102 102),Z5756,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2491,(R Z6990 u52 52),Z2491,Z2491⟩,Z3500⟩,⟨⟨(R u71 Z742 71),(R Z5165 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u38 Z1946 38),(R Z5858 u117 117),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R Z2715 u84 84),(R (R Z7529 u28 28) u52 52),(R Z2715 u84 84),(R Z2715 u84 84)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4360 u27 27),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1098,(R Z5444 u27 27),Z1098,Z1098⟩,⟨Z2222,Z6308,Z2222,Z2222⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u71 Z370 71),(R Z4904 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u90 Z1424 90),(R Z5627 u32 32),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 Z2360 62),Z6692,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3318⟩,⟨⟨(R u76 Z584 76),(R Z5043 u117 117),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z5777,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u121 Z2535 121),Z7064,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3589⟩,⟨⟨(R u76 Z796 76),(R Z5212 u27 27),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5980,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u62 Z2774 62),(R Z7633 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4455 u32 32) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5475 u27 27),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2253,Z6400,Z2253,Z2253⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z436,Z4934,Z436,Z436⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5663,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u63 Z2407 63),Z6828,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3375⟩,⟨⟨Z606,(R (R (R Z5089 u27 27) u32 32) u84 84),Z606,Z606⟩,⟨(R u99 Z1851 99),(R Z5803 u117 117),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R Z2608 u122 122),(R Z7297 u28 28),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3691⟩,⟨⟨(R u65 Z851 65),(R Z5244 u32 32),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2073,Z6052,Z2073,Z2073⟩,⟨Z2828,(R (R Z7695 u28 28) u52 52),Z2828,Z2828⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4171 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z943 u23 23) u27 27),Z5285,(R (R Z943 u23 23) u27 27),(R (R Z943 u23 23) u27 27)⟩,⟨(R u121 Z2121 121),Z6180,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z7810 u52 52),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4605 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1229 u84 84),(R Z5501 u27 27),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u76 Z2284 76),Z6513,(R u76 Z2284 76),(R u76 Z2284 76)⟩,(R Z3120 u122 122)⟩,⟨⟨(R u90 Z486 90),(R Z4988 u32 32),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u38 Z1723 38),Z5690,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2463,Z6920,Z2463,Z2463⟩,Z3451⟩,⟨⟨Z680,(R Z5135 u84 84),Z680,Z680⟩,⟨(R (R Z1920 u102 102) u117 117),Z5838,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨Z2661,(R Z7448 u28 28),Z2661,Z2661⟩,Z3753⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4324 u27 27),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1028 29),(R Z5308 u117 117),(R u29 Z1028 29),(R u29 Z1028 29)⟩,⟨(R Z2183 u122 122),(R Z6256 u28 28),(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z2926⟩,⟨⟨(R u7 Z342 7),Z4687,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5611 u32 32),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R Z2321 u61 61),Z6616,(R Z2321 u61 61),(R Z2321 u61 61)⟩,(R u63 (R u31 Z3229 31) 63)⟩,⟨⟨(R Z545 u67 67),Z5021,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R Z1764 u102 102),Z5761,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2498,(R Z6997 u28 28),Z2498,Z2498⟩,Z3512⟩,⟨⟨Z758,(R Z5172 u84 84),Z758,Z758⟩,⟨(R u38 Z1950 38),(R Z5869 u117 117),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨Z2722,(R Z7568 u28 28),Z2722,Z2722⟩,Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4423 u32 32),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1102,(R Z5448 u27 27),Z1102,Z1102⟩,⟨(R u99 Z2230 99),Z6336,(R u99 Z2230 99),(R u99 Z2230 99)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u1 Z392 1),(R Z4914 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5632 u32 32),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u62 Z2367 62),Z6708,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3324⟩,⟨⟨(R u76 Z588 76),(R Z5052 u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1829,(R Z5784 u117 117),Z1829,Z1829⟩,⟨(R u121 Z2548 121),Z7114,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3613⟩,⟨⟨(R u76 Z802 76),(R Z5216 u27 27),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6000,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u62 Z2783 62),(R Z7649 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4473,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5479 u27 27),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2267 u12 12),Z6428,(R Z2267 u12 12),(R Z2267 u12 12)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4956 u27 27),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R (R Z1654 u94 94) u95 95),Z5669,(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨Z2428,(R Z6844 u28 28),Z2428,Z2428⟩,Z3384⟩,⟨⟨Z632,(R (R Z5099 u27 27) u84 84),Z632,Z632⟩,⟨Z1855,Z5808,Z1855,Z1855⟩,⟨Z2613,(R Z7333 u28 28),Z2613,Z2613⟩,Z3710⟩,⟨⟨Z864,Z5250,Z864,Z864⟩,⟨(R Z2077 u102 102),(R Z6061 u28 28),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z2837,(R Z7743 u28 28),Z2837,Z2837⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4184 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z966 u67 67) u84 84),Z5289,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u121 Z2128 121),Z6212,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2910,(R Z7840 u52 52),Z2910,Z2910⟩⟩,⟨⟨(R u71 Z330 71),Z4624,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1234 u84 84),(R Z5588 u32 32),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u76 Z2288 76),Z6524,(R u76 Z2288 76),(R u76 Z2288 76)⟩,(R u62 Z3190 62)⟩,⟨⟨(R (R (R Z516 u12 12) u15 15) u27 27),Z4994,(R (R (R Z516 u12 12) u15 15) u27 27),(R (R (R Z516 u12 12) u15 15) u27 27)⟩,⟨Z1740,Z5696,Z1740,Z1740⟩,⟨(R Z2478 u64 64),(R Z6936 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3469⟩,⟨⟨(R Z699 u94 94),(R Z5151 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u38 Z1927 38),(R Z5843 u117 117),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2697,(R Z7491 u28 28),Z2697,Z2697⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4340 u27 27),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5434 u27 27) u32 32),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z2188 u122 122),Z6276,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z2930⟩,⟨⟨(R u71 Z362 71),Z4699,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1388 u95 95),(R Z5615 u32 32),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2345,Z6664,Z2345,Z2345⟩,(R u126 Z3301 126)⟩,⟨⟨(R u76 Z576 76),Z5030,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u99 Z1797 99),Z5766,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2504,Z7023,Z2504,Z2504⟩,Z3524⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z5180 u84 84),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R u7 Z1987 7),Z5910,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2735,(R Z7589 u28 28),Z2735,Z2735⟩,Z3808⟩⟩,⟨⟨⟨Z164,(R Z4435 u32 32),Z164,Z164⟩,⟨Z1112,(R Z5464 u27 27),Z1112,Z1112⟩,⟨Z2238,Z6352,Z2238,Z2238⟩,(R u121 Z2961 121)⟩,⟨⟨(R u65 Z418 65),(R Z4922 u27 27),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u31 (R u29 Z1448 29) 31),(R (R Z5639 u32 32) u117 117),(R u31 (R u29 Z1448 29) 31),(R u31 (R u29 Z1448 29) 31)⟩,⟨(R u126 Z2384 126),Z6726,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3351⟩,⟨⟨(R u76 Z592 76),(R Z5064 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R Z1839 u35 35) u52 52),(R Z5792 u117 117),(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,⟨(R Z2582 u52 52),(R Z7186 u52 52),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3663⟩,⟨⟨(R u1 Z814 1),(R Z5235 u32 32),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u38 Z2041 38),Z6017,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u62 Z2790 62),Z7674,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3862⟩⟩,⟨⟨⟨(R u38 Z267 38),Z4491,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1195,(R (R Z5484 u27 27) u117 117),Z1195,Z1195⟩,⟨(R u76 Z2272 76),Z6448,(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z4960 u27 27),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1659,Z5674,Z1659,Z1659⟩,⟨Z2440,Z6858,Z2440,Z2440⟩,Z3390⟩,⟨⟨(R Z649 u93 93),(R (R Z5118 u32 32) u84 84),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1861,Z5814,Z1861,Z1861⟩,⟨(R u99 Z2642 99),(R Z7357 u28 28),(R u99 Z2642 99),(R u99 Z2642 99)⟩,Z3718⟩,⟨⟨Z897,Z5268,Z897,Z897⟩,⟨Z2081,Z6089,Z2081,Z2081⟩,⟨Z2857,(R Z7754 u28 28),Z2857,Z2857⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4235,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z971,Z5295,Z971,Z971⟩,⟨Z2157,Z6224,Z2157,Z2157⟩,Z2916⟩,⟨⟨Z334,Z4644,Z334,Z334⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5592 u32 32),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2304,(R Z6552 u28 28),Z2304,Z2304⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u76 Z522 76),Z5012,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1753,(R Z5703 u117 117),Z1753,Z1753⟩,⟨Z2485,(R Z6961 u28 28),Z2485,Z2485⟩,Z3475⟩,⟨⟨(R Z704 u94 94),(R Z5158 u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u38 Z1937 38),Z5850,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2704,(R Z7510 u52 52),Z2704,Z2704⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4348 u27 27),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1077,(R (R Z5438 u27 27) u32 32),Z1077,Z1077⟩,⟨Z2212,Z6292,Z2212,Z2212⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z366 71),(R Z4713 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1392 u95 95),(R (R Z5621 u32 32) u117 117),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u62 Z2351 62),Z6680,(R u62 Z2351 62),(R u62 Z2351 62)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u76 Z580 76),Z5036,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u99 Z1805 99),Z5771,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u57 Z2509 57),Z7031,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3534⟩,⟨⟨(R u76 Z790 76),(R (R Z5188 u84 84) u117 117),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u71 Z2007 71),Z5964,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2743 u61 61),(R Z7594 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3826⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z4443 u32 32),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R Z1124 u94 94),(R Z5470 u27 27),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2245,Z6380,Z2245,Z2245⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u65 Z427 65),Z4930,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u31 (R u29 Z1459 29) 31),(R Z5645 u32 32),(R u31 (R u29 Z1459 29) 31),(R u31 (R u29 Z1459 29) 31)⟩,⟨(R Z2396 u102 102),(R Z6804 u52 52),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3357⟩,⟨⟨(R u76 Z596 76),(R Z5068 u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u99 Z1847 99),(R Z5798 u117 117),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2589,(R (R Z7255 u28 28) u52 52),Z2589,Z2589⟩,Z3674⟩,⟨⟨(R u65 Z843 65),(R Z5240 u32 32),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2047,Z6036,Z2047,Z2047⟩,⟨(R u126 Z2816 126),(R Z7689 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3873⟩⟩,⟨⟨⟨(R Z295 u102 102),Z4561,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z1207 u23 23) u32 32),(R Z5489 u27 27),(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z2276,Z6472,Z2276,Z2276⟩,Z3071⟩,⟨⟨(R u90 Z476 90),(R Z4979 u32 32),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u65 Z1694 65),Z5680,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2451 u127 127),Z6875,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3417⟩,⟨⟨Z653,(R (R Z5124 u32 32) u84 84),Z653,Z653⟩,⟨Z1871,Z5821,Z1871,Z1871⟩,⟨(R u99 Z2647 99),(R Z7361 u28 28),(R u99 Z2647 99),(R u99 Z2647 99)⟩,Z3729⟩,⟨⟨Z909,Z5272,Z909,Z909⟩,⟨(R u57 Z2089 57),Z6120,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2874 u117 117),(R (R Z7761 u28 28) u52 52),(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R Z4071 u32 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31049 ok31049)
