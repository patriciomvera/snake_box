import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s24655 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 6715425583125804515368) (lf 90117) (lf 90117)) (node (lf 88858040197222780681601030) (lf 7010429357724455305228) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 7449862223) (lf 3350935)) (node (node (lf 1695919) (lf 8634112148975479734316) (lf 1695919) (lf 1695919)) (node (lf 11879686285) (lf 7231844335302459260950) (lf 11879686285) (lf 11879686285)) (lf 6510288981) (lf 3547567)) (node (node (lf 12282175639) (lf 14227996756) (lf 12282175639) (lf 12282175639)) (node (lf 105015642742935) (lf 8560081975002093977638) (lf 105015642742935) (lf 105015642742935)) (lf 13134604255219359170628) (lf 3187075)) (node (node (lf 87971467575436) (lf 7674476113383164837896) (lf 87971467575436) (lf 87971467575436)) (lf 5973270597) (lf 7584194637) (lf 6641602569237720039448))) (node (node (node (lf 188423) (lf 128654135607336) (lf 188423) (lf 188423)) (node (lf 1384489) (lf 7010456379322219577356) (lf 1384489) (lf 1384489)) (lf 7583965261) (lf 3277079)) (node (node (lf 14026940553) (lf 8043735278220454035508) (lf 14026940553) (lf 14026940553)) (node (lf 16040468655) (lf 7674728322658879438870) (lf 16040468655) (lf 16040468655)) (lf 122610245001371) (lf 3342673)) (node (node (lf 48930482233353) (lf 8043735291414593568844) (lf 48930482233353) (lf 48930482233353)) (node (lf 11584834533905444192282) (lf 7453340386469849055280) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 128108608643239) (lf 10201653272)) (node (node (lf 12819112095) (lf 8559964864919107715080) (lf 12819112095) (lf 12819112095)) (lf 5973352457) (lf 131407344681134) (lf 125354526933016))) (node (node (node (lf 106507) (lf 1035920280788975656) (lf 106507) (lf 106507)) (node (lf 128104984289447) (lf 7010528436916257636364) (lf 128104984289447) (lf 128104984289447)) (lf 14698586323) (lf 3211559)) (node (node (lf 12013756563) (lf 7822338321638029361206) (lf 12013756563) (lf 12013756563)) (node (lf 97318524526761) (lf 7674611231267590848538) (lf 97318524526761) (lf 97318524526761)) (lf 6241755165) (lf 3408225)) (node (node (lf 972865490711117960) (lf 8486484175180238897236) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4228341815) (lf 7969885257028256448574) (lf 4228341815) (lf 4228341815)) (lf 57731273498665) (lf 12482723847)) (node (node (lf 88521290514584) (lf 7969741112153366380552) (lf 88521290514584) (lf 88521290514584)) (lf 119860593524939) (lf 958515) (lf 8486529178191163850776))) (node (node (node (lf 647185) (lf 918828888426643500) (lf 647185) (lf 647185)) (node (lf 129205167038635) (lf 7231817312605183361044) (lf 129205167038635) (lf 129205167038635)) (lf 118761551708308) (lf 3244337)) (node (node (lf 117110136316053) (lf 128655343566906) (lf 117110136316053) (lf 117110136316053)) (node (lf 12282388627) (lf 8560081971703559094304) (lf 12282388627) (lf 12282388627)) (lf 12986944727638820388896) (lf 3457387)) (node (node (lf 981886983952629915) (lf 126451354222688) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1613893) (lf 8781623064364780814404) (lf 1613893) (lf 1613893)) (lf 13355938164705535475754) (lf 128649974775819)) (node (node (lf 12148088995) (lf 8560172030501967134728) (lf 12148088995) (lf 12148088995)) (lf 114912724033677) (lf 7986798647) (lf 116558702215196)))) (node (node (node (node (lf 286731) (lf 810740298346299432) (lf 286731) (lf 286731)) (node (lf 100616656707747) (lf 7674512144379207122956) (lf 100616656707747) (lf 100616656707747)) (lf 16040730831) (lf 3260681)) (node (node (lf 2214731785) (lf 102266661453876) (lf 2214731785) (lf 2214731785)) (node (lf 3288719399) (lf 8560009908611962896406) (lf 3288719399) (lf 3288719399)) (lf 1777877) (lf 3293511)) (node (node (lf 1253401) (lf 128657491050586) (lf 1253401) (lf 1253401)) (node (lf 104465886920854) (lf 8781505954281794551846) (lf 104465886920854) (lf 104465886920854)) (lf 15369789637) (lf 3416479)) (node (node (lf 2214846491) (lf 7010429355525432049672) (lf 2214846491) (lf 2214846491)) (lf 7047094343) (lf 7315497005) (lf 98966247473176))) (node (node (node (lf 1237127) (lf 8412634124301227360296) (lf 1237127) (lf 1237127)) (node (lf 2751782921) (lf 7674539165976971395084) (lf 2751782921) (lf 2751782921)) (lf 7583965201) (lf 3277083)) (node (node (lf 7674638256168252833928) (lf 954862084565925940) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819226791) (lf 8560181045397803286550) (lf 12819226791) (lf 12819226791)) (lf 122060489179290) (lf 3473749)) (node (node (lf 84122774184073) (lf 8634031101774372962380) (lf 84122774184073) (lf 84122774184073)) (node (lf 104466155454634) (lf 8560145030894435418160) (lf 104466155454634) (lf 104466155454634)) (lf 131407143526599) (lf 83569326358539)) (node (node (lf 14966579355) (lf 7010483398720960593928) (lf 14966579355) (lf 14966579355)) (lf 12101532535097922191368) (lf 62129856913489) (lf 7822338305145354944536))) (node (node (node (lf 1155085) (lf 7822230229749414133804) (lf 1155085) (lf 1155085)) (node (lf 15637749897) (lf 7453340366678639755276) (lf 15637749897) (lf 15637749897)) (lf 14698569875) (lf 3326247)) (node (node (lf 29139004497941) (lf 8634031089679745056822) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318457409680) (lf 8781415875692177211418) (lf 97318457409680) (lf 97318457409680)) (lf 6510338079) (lf 3391845)) (node (node (lf 85231410240267290920763402) (lf 1053958868151566420) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11732412989545260630046) (lf 8191291221909447508030) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 7584161893) (lf 14227767307)) (node (node (lf 1335331) (lf 7674638242969750470664) (lf 1335331) (lf 1335331)) (lf 1679437) (lf 811059) (lf 92369446043676))) (node (node (node (lf 647199) (lf 8043735273822407524396) (lf 647199) (lf 647199)) (node (lf 837765199746654370) (lf 6493974571253223391252) (lf 837765199746654370) (lf 837765199746654370)) (lf 14967054535) (lf 3227961)) (node (node (lf 954862087250813074) (lf 116561923440716) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1482805) (lf 7969849211738563002400) (lf 1482805) (lf 1482805)) (lf 6778806307) (lf 3375473)) (node (node (lf 18143888236565) (lf 1053967664647323748) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042086981) (lf 8781623065464292442182) (lf 55531042086981) (lf 55531042086981)) (lf 131407411962027) (lf 6346382606463792283672)) (node (node (lf 15369412771) (lf 8560181037701221892104) (lf 15369412771) (lf 15369412771)) (lf 112713499443340) (lf 893021) (lf 126454307012636)))) (node (node (node (node (lf 548899) (lf 819747498674798632) (lf 548899) (lf 548899)) (node (lf 127005875314855) (lf 8781316788803793485836) (lf 127005875314855) (lf 127005875314855)) (lf 14966972615) (lf 3211535)) (node (node (lf 5436088337) (lf 12080382004) (lf 5436088337) (lf 5436088337)) (node (lf 4228243499) (lf 8781397859094644441110) (lf 4228243499) (lf 4228243499)) (lf 1794139) (lf 3490121)) (node (node (lf 48930482233367) (lf 15704342624) (lf 48930482233367) (lf 48930482233367)) (node (lf 3557105689) (lf 7969885243834116915238) (lf 3557105689) (lf 3557105689)) (lf 61029942616135) (lf 3539325)) (node (node (lf 2080595991) (lf 6124994647185017716744) (lf 2080595991) (lf 2080595991)) (lf 7047012361) (lf 7584211047) (lf 7527091320773662916632))) (node (node (node (lf 2751602697) (lf 954855487496159272) (lf 2751602697) (lf 2751602697)) (node (lf 7046832169) (lf 7010483400919983849484) (lf 7046832169) (lf 7046832169)) (lf 114912791199888) (lf 3473693)) (node (node (lf 1812127763) (lf 112162400469046) (lf 1812127763) (lf 1812127763)) (node (lf 26941055115281) (lf 8781623039076013375510) (lf 26941055115281) (lf 26941055115281)) (lf 6241869909) (lf 3391835)) (node (node (lf 119307280507017) (lf 1035940071327137868) (lf 119307280507017) (lf 119307280507017)) (node (lf 855786745484361882) (lf 7969930285327948841008) (lf 855786745484361882) (lf 855786745484361882)) (lf 1071984270166999238) (lf 11274616843)) (node (node (lf 1318945) (lf 7969714090555602108424) (lf 1318945) (lf 1318945)) (lf 58829979623499) (lf 62129722695729) (lf 954846690329395224))) (node (node (node (lf 112710479126669) (lf 112161729380396) (lf 112710479126669) (lf 112710479126669)) (node (lf 58827831877675) (lf 8191264172823892541452) (lf 58827831877675) (lf 58827831877675)) (lf 102762974726248130400632900) (lf 3260715)) (node (node (lf 86321931657363) (lf 100063075106870) (lf 86321931657363) (lf 86321931657363)) (node (lf 3959857203) (lf 7969849208440028119066) (lf 3959857203) (lf 3959857203)) (lf 122610177917086) (lf 3539301)) (node (node (lf 120407194837147) (lf 8634112170965712289876) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015844192430) (lf 8781623061066245931070) (lf 105015844192430) (lf 105015844192430)) (lf 15638257893) (lf 786439)) (node (node (lf 1466531) (lf 7305766411889671651336) (lf 1466531) (lf 1466531)) (lf 51132727140421) (lf 1859763) (lf 94568469331996))) (node (node (node (lf 1302673) (lf 8634058105779951190060) (lf 1302673) (lf 1302673)) (node (lf 1053944579064422562) (lf 7674566191972782178324) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 14161600663) (lf 3391803)) (node (node (lf 84022336846697872777953286) (lf 126457528238156) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12148162708) (lf 7674737335355692335136) (lf 12148162708) (lf 12148162708)) (lf 15369789603) (lf 3482023)) (node (node (lf 85837127663781805736280084) (lf 1071944680097038368) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 15302557893) (lf 130857656139946) (lf 702645112269930520)) (node (node (lf 15369412781) (lf 8560262102494514708488) (lf 15369412781) (lf 15369412781)) (lf 5436465223) (lf 7449862207) (lf 918820092333621276)))) (node (node (node (node (lf 10872832134) (lf 119858042454056) (lf 10872832134) (lf 10872832134)) (node (lf 8486285992611741450374) (lf 5903651734897633214476) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 6510223439) (lf 3326223)) (node (node (lf 11879456909) (lf 12080513076) (lf 11879456909) (lf 11879456909)) (node (lf 7449600047) (lf 8560145016600784257046) (lf 7449600047) (lf 7449600047)) (lf 12765570287955624935450) (lf 3375437)) (node (node (lf 2214797333) (lf 15301738596) (lf 2214797333) (lf 2214797333)) (node (lf 34638576050203) (lf 8781623047872106397734) (lf 34638576050203) (lf 34638576050203)) (lf 108203214782563847118798918) (lf 3441023)) (node (node (lf 6375596055) (lf 7305586267904576503816) (lf 6375596055) (lf 6375596055)) (lf 7047159877) (lf 131407411994799) (lf 112160387203096))) (node (node (node (lf 756688309946753158) (lf 1053934678895755304) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 11879653543) (lf 7674566187574735667212) (lf 11879653543) (lf 11879653543)) (lf 1728595) (lf 3244321)) (node (node (lf 14161191059) (lf 125356540198966) (lf 14161191059) (lf 14161191059)) (node (lf 11215841098488869093392) (lf 7674566195271317061658) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 6510321741) (lf 3539291)) (node (node (lf 720660063086346376) (lf 8634103159368411021388) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4094074925) (lf 7674728344649111994430) (lf 4094074925) (lf 4094074925)) (lf 1071983720075411622) (lf 11543085067)) (node (node (lf 88521357631641) (lf 7010510420318724866056) (lf 88521357631641) (lf 88521357631641)) (lf 99740291233317385788735498) (lf 13577312605488510992432) (lf 981868289167409176))) (node (node (node (lf 112161729937549) (lf 125355869110316) (lf 112161729937549) (lf 112161729937549)) (node (lf 102816082665643) (lf 7010438369321756573716) (lf 102816082665643) (lf 102816082665643)) (lf 119311307530389) (lf 3506477)) (node (node (lf 117108525670547) (lf 116560715481146) (lf 117108525670547) (lf 117108525670547)) (node (lf 12148170915) (lf 7010528447911373914144) (lf 12148170915) (lf 12148170915)) (lf 53332689952801) (lf 3457383)) (node (node (lf 120409073901723) (lf 8634112174264247173210) (lf 120409073901723) (lf 120409073901723)) (node (lf 860289795624386718) (lf 7969930296323065118788) (lf 860289795624386718) (lf 860289795624386718)) (lf 128108541542568) (lf 15435874315)) (node (node (lf 15235080355) (lf 7305793433487435923464) (lf 15235080355) (lf 15235080355)) (lf 100344827939107644646129676) (lf 958549) (lf 810733702350274588))) (node (node (node (lf 1433735) (lf 94565516967980) (lf 1433735) (lf 1433735)) (node (lf 90673421238059478307651596) (lf 7010528441314304147476) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 118761350283414) (lf 3244351)) (node (node (lf 10256632915856606773254) (lf 14227865684) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3691307031) (lf 8781695102167609573408) (lf 3691307031) (lf 3691307031)) (lf 1053968771944571042) (lf 3424627)) (node (node (lf 88521223397517) (lf 5682227753418909384712) (lf 88521223397517) (lf 88521223397517)) (lf 12027736546106338197510) (lf 7315742821) (lf 8412471985918548705304)) (node (node (lf 125356406571170) (lf 5903624713299868942348) (lf 125356406571170) (lf 125356406571170)) (lf 6375989323) (lf 210014103650366) (lf 954848890426392604))))) (node (node (node (node (node (lf 155653) (lf 98967321215016) (lf 155653) (lf 155653)) (node (lf 88859811084653856798556166) (lf 7231790286609372577804) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 14027448523) (lf 3482023)) (node (node (lf 927837191354318982) (lf 1035922479812231212) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 96768634470540) (lf 7674566193072293806102) (lf 96768634470540) (lf 96768634470540)) (lf 53332287332377) (lf 3211591)) (node (node (lf 12282159251) (lf 14630518874) (lf 12282159251) (lf 12282159251)) (node (lf 104465887019174) (lf 8781442903887011250214) (lf 104465887019174) (lf 104465887019174)) (lf 13134604257418382426180) (lf 3219847)) (node (node (lf 86321998758028) (lf 5534689829625983565832) (lf 86321998758028) (lf 86321998758028)) (lf 7047012421) (lf 7584194605) (lf 6715389545532692463640))) (node (node (node (lf 319495) (lf 11275206696) (lf 319495) (lf 319495)) (node (lf 3288670247) (lf 7231817308207136849932) (lf 3288670247) (lf 3288670247)) (lf 62128917192781) (lf 3293463)) (node (node (lf 11879587985) (lf 954862083492184116) (lf 11879587985) (lf 11879587985)) (node (lf 11745452199) (lf 7969876227838769135638) (lf 11745452199) (lf 11745452199)) (lf 120410684874907) (lf 3375445)) (node (node (lf 5972959257) (lf 954875277631717452) (lf 5972959257) (lf 5972959257)) (node (lf 105015911276715) (lf 7674701315354766327856) (lf 105015911276715) (lf 105015911276715)) (lf 131407277777095) (lf 10200743947)) (node (node (lf 14966595743) (lf 8781325793804024987656) (lf 14966595743) (lf 14966595743)) (lf 7047094281) (lf 131407076245678) (lf 126454038577176))) (node (node (node (lf 221195) (lf 1053934679298490408) (lf 221195) (lf 221195)) (node (lf 128104447402121) (lf 7453250294686092181516) (lf 128104447402121) (lf 128104447402121)) (lf 14295916691) (lf 3227943)) (node (node (lf 14161240211) (lf 918834385984782390) (lf 14161240211) (lf 14161240211)) (node (lf 97318390276241) (lf 7969759136447480545306) (lf 97318390276241) (lf 97318390276241)) (lf 1826911) (lf 3490145)) (node (node (lf 1269787) (lf 8634058127770183745620) (lf 1269787) (lf 1269787)) (node (lf 4228341807) (lf 8560181067388035842110) (lf 4228341807) (lf 4228341807)) (lf 7584161895) (lf 12482723851)) (node (node (lf 88521290514576) (lf 8560036922513145774088) (lf 88521290514576) (lf 88521290514576)) (lf 128656686547147) (lf 974947) (lf 8634112137980363456536))) (node (node (node (lf 253963) (lf 8412634126500250615852) (lf 253963) (lf 253963)) (node (lf 102816082649251) (lf 7305604288900155785236) (lf 102816082649251) (lf 102816082649251)) (lf 117112082825364) (lf 3309873)) (node (node (lf 117110136348821) (lf 12483166266) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550824099) (lf 8781442900588476366880) (lf 12550824099) (lf 12550824099)) (lf 1859683) (lf 3285391)) (node (node (lf 981886983818403986) (lf 128650377511008) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 5704884293) (lf 7969930297422576746566) (lf 5704884293) (lf 5704884293)) (lf 13355938164705535279146) (lf 7516979211)) (node (node (lf 15369314467) (lf 8781532959386884407304) (lf 15369314467) (lf 15369314467)) (lf 114362968260804) (lf 1908953) (lf 119857237147676)))) (node (node (node (node (lf 548875) (lf 100066832859176) (lf 548875) (lf 548875)) (node (lf 127004935774371) (lf 7969660049559096819724) (lf 127004935774371) (lf 127004935774371)) (lf 13893198023) (lf 3293449)) (node (node (lf 3288473609) (lf 112162266251316) (lf 3288473609) (lf 3288473609)) (node (lf 4228259887) (lf 6494001593950499291158) (lf 4228259887) (lf 4228259887)) (lf 14564368537) (lf 3342663)) (node (node (lf 1677910037) (lf 14630649946) (lf 1677910037) (lf 1677910037)) (node (lf 3691421737) (lf 7305793449980110340134) (lf 3691421737) (lf 3691421737)) (lf 15638241477) (lf 3441021)) (node (node (lf 2214846487) (lf 7674512142180183867400) (lf 2214846487) (lf 2214846487)) (lf 5436399625) (lf 1957999) (lf 8412526029114077249560))) (node (node (node (lf 1368199) (lf 918826690477129768) (lf 1368199) (lf 1368199)) (node (lf 7046766631) (lf 7969687071156861091852) (lf 7046766631) (lf 7046766631)) (lf 101553901350691461298487312) (lf 3293467)) (node (node (lf 1204243) (lf 8634058110177997701172) (lf 1204243) (lf 1204243)) (node (lf 16040452263) (lf 7674755344256643710998) (lf 16040452263) (lf 16040452263)) (lf 120410617757850) (lf 3490133)) (node (node (lf 119307280507029) (lf 954875278705459276) (lf 119307280507029) (lf 119307280507029)) (node (lf 104466155454618) (lf 7674728336952530599984) (lf 104466155454618) (lf 104466155454618)) (lf 131407143526567) (lf 83571944325144)) (node (node (lf 12819095703) (lf 7231844327605877866504) (lf 12819095703) (lf 12819095703)) (lf 12101532535098593296392) (lf 62129856913457) (lf 918817893310365720))) (node (node (node (lf 42334217805837) (lf 100067101294636) (lf 42334217805837) (lf 42334217805837)) (node (lf 128104984289417) (lf 7969849200743446724620) (lf 128104984289417) (lf 128104984289417)) (lf 1744981) (lf 3424553)) (node (node (lf 46731190542357) (lf 954863184077553718) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318457376912) (lf 7010555466210603302938) (lf 97318457376912) (lf 97318457376912)) (lf 12913153249393756454942) (lf 3424613)) (node (node (lf 85232590957989897410068490) (lf 116555749523540) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911309487) (lf 8560226103384309628990) (lf 105015911309487) (lf 105015911309487)) (lf 62129454227497) (lf 14630469639)) (node (node (lf 2886000675) (lf 7969786148149640167432) (lf 2886000675) (lf 2886000675)) (lf 44535388921925) (lf 679987) (lf 7822176177757792567324))) (node (node (node (lf 647215) (lf 8634031084182186917932) (lf 647215) (lf 647215)) (node (lf 1053937981860438178) (lf 7010483405318030360596) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14967054487) (lf 3277113)) (node (node (lf 954862087519248530) (lf 119860458373196) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4094074901) (lf 8191210140623480274976) (lf 4094074901) (lf 4094074901)) (lf 7181492323) (lf 3408241)) (node (node (lf 18143888236557) (lf 1053968764158951526) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377247941) (lf 8560262142076933308496) (lf 125908377247941) (lf 125908377247941)) (lf 131407411765419) (lf 6715317487938654404632)) (node (node (lf 12148121769) (lf 7674755336560062316552) (lf 12148121769) (lf 12148121769)) (lf 114362968211596) (lf 892989) (lf 128653330300956)))) (node (node (node (node (lf 1204359) (lf 102265856147496) (lf 1204359) (lf 1204359)) (node (lf 127005338427555) (lf 7231799293808627335180) (lf 127005338427555) (lf 127005338427555)) (lf 16040714439) (lf 3244303)) (node (node (lf 5436219409) (lf 125356405981236) (lf 5436219409) (lf 5436219409)) (node (lf 7449468971) (lf 7969786155846221561878) (lf 7449468971) (lf 7449468971)) (lf 52232909840411) (lf 3195211)) (node (node (lf 1677910025) (lf 917600) (lf 1677910025) (lf 1677910025)) (node (lf 171527438237736) (lf 7969930279830390702118) (lf 171527438237736) (lf 171527438237736)) (lf 61029942616103) (lf 3359103)) (node (node (lf 4228112411) (lf 6493929528659879837704) (lf 4228112411) (lf 4228112411)) (lf 5973352517) (lf 7449960551) (lf 7822239225953552613400))) (node (node (node (lf 2751668233) (lf 981877084186689576) (lf 2751668233) (lf 2751668233)) (node (lf 57727649128457) (lf 7231844329804901122060) (lf 57727649128457) (lf 57727649128457)) (lf 114912791199888) (lf 3490077)) (node (node (lf 10134659219) (lf 116560447045686) (lf 10134659219) (lf 10134659219)) (node (lf 62125695672361) (lf 7010483408616565243930) (lf 62125695672361) (lf 62125695672361)) (lf 6241869901) (lf 3440987)) (node (node (lf 88520954912905) (lf 1053954470105055308) (lf 88520954912905) (lf 88520954912905)) (node (lf 4094124085) (lf 8560262124484747264048) (lf 4094124085) (lf 4094124085)) (lf 1071984270166999206) (lf 92366493253639)) (node (node (lf 53328528777241) (lf 8191075019440519381000) (lf 53328528777241) (lf 53328528777241)) (lf 99739700883462732043010058) (lf 62129722499121) (lf 8412670144302153367576))) (node (node (node (lf 112711552966797) (lf 116559775957036) (lf 112711552966797) (lf 112711552966797)) (node (lf 90067113590792198824411146) (lf 8781559983183671934988) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 102762974726248130400632852) (lf 3309867)) (node (node (lf 99516071190675) (lf 1026920778115612726) (lf 99516071190675) (lf 99516071190675)) (node (lf 3959873587) (lf 8191291202118238208026) (lf 3959873587) (lf 3959873587)) (lf 53332690051153) (lf 3359079)) (node (node (lf 102814874558611) (lf 1035944470044786772) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015844192414) (lf 7674737355146901635140) (lf 105015844192414) (lf 105015844192414)) (lf 128108608659625) (lf 786443)) (node (node (lf 1859747) (lf 7674701293364533772296) (lf 1859747) (lf 1859747)) (lf 44535388872717) (lf 1728691) (lf 7822194192156302082076))) (node (node (node (lf 1433745) (lf 981879284283686956) (lf 1433745) (lf 1433745)) (node (lf 1417261) (lf 7969714097152671875092) (lf 1417261) (lf 1417261)) (lf 14966907031) (lf 3473723)) (node (node (lf 10256524826167014998022) (lf 128656551526476) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1499191) (lf 8560181050895361425440) (lf 1499191) (lf 1499191)) (lf 15772475619) (lf 3506545)) (node (node (lf 85837127663781805736280076) (lf 936845487368699952) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 125358554316997) (lf 130857655943338) (lf 6715371531134182948888)) (node (node (lf 98967590600866) (lf 8781623031379431981064) (lf 98967590600866) (lf 98967590600866)) (lf 6376005711) (lf 210014640652382) (lf 918820093407363100)))) (node (node (node (node (lf 872488965) (lf 11275075624) (lf 872488965) (lf 872488965)) (node (lf 8486322021408760414342) (lf 6125012663782550487052) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 7583965263) (lf 3162391)) (node (node (lf 14026940557) (lf 7822338320538517733428) (lf 14026940557) (lf 14026940557)) (node (lf 11879702699) (lf 8781505945485701529622) (lf 11879702699) (lf 11879702699)) (lf 12765561280206010400794) (lf 3440973)) (node (node (lf 1677893641) (lf 128658296356966) (lf 1677893641) (lf 1677893641)) (node (lf 11584834534455804051498) (lf 7969849217236121141290) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 108203214782563847118798886) (lf 3473791)) (node (node (lf 6375858207) (lf 7674521149379438624776) (lf 6375858207) (lf 6375858207)) (lf 5973254153) (lf 131407344877774) (lf 116558433779736))) (node (node (node (lf 83572548509830) (lf 92366493712424) (lf 83572548509830) (lf 83572548509830)) (node (lf 11342766217) (lf 7969714092754625363980) (lf 11342766217) (lf 11342766217)) (lf 6107603027) (lf 3277089)) (node (node (lf 10403111059) (lf 126456051843126) (lf 10403111059) (lf 10403111059)) (node (lf 91882494582086001678942224) (lf 7969714100451206758426) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 6510321693) (lf 3277151)) (node (node (lf 972865490711134356) (lf 1026932872743518284) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 4094074909) (lf 7969876249829001691198) (lf 4094074909) (lf 4094074909)) (lf 1908841) (lf 94567060471852)) (node (node (lf 88521223381137) (lf 7231871349203642138632) (lf 88521223381137) (lf 88521223381137)) (lf 120410416455883) (lf 13577312605488510795824) (lf 1026904284635856920))) (node (node (node (lf 112161730035853) (lf 126455380754476) (lf 112161730035853) (lf 112161730035853)) (node (lf 129204361732267) (lf 7674521155976508391444) (lf 129204361732267) (lf 129204361732267)) (lf 117112149942421) (lf 3522861)) (node (node (lf 117110136283283) (lf 12483035194) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170899) (lf 7010555469509138186272) (lf 12148170899) (lf 12148170899)) (lf 53332287299617) (lf 3359083)) (node (node (lf 120409073868947) (lf 1053962167089184858) (lf 120409073868947) (lf 120409073868947)) (node (lf 4765294659) (lf 8560226106682844512324) (lf 4765294659) (lf 4765294659)) (lf 1925227) (lf 15704342539)) (node (node (lf 12013887651) (lf 7453367386077380771848) (lf 12013887651) (lf 12013887651)) (lf 100344827939109294114897932) (lf 958517) (lf 100066027552796))) (node (node (node (lf 1695879) (lf 8486529189186280128556) (lf 1695879) (lf 1695879)) (node (lf 11068532865973856059404) (lf 8560226080294565445652) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 122060287819926) (lf 3277119)) (node (node (lf 10268893331) (lf 125358553464916) (lf 10268893331) (lf 10268893331)) (node (lf 7986405415) (lf 7010555472807673069606) (lf 7986405415) (lf 7986405415)) (lf 1876069) (lf 3506547)) (node (node (lf 86322065875085) (lf 5903588682303826657288) (lf 86322065875085) (lf 86322065875085)) (lf 15503843527) (lf 7315742797) (lf 8486258962213521129496)) (node (node (lf 125356406571176) (lf 6124985642184786214924) (lf 125356406571176) (lf 125356406571176)) (lf 7449731147) (lf 3187075) (lf 1026906483659112476))))) (node (node (node (node (node (lf 286725) (lf 7822230227550390878248) (lf 286725) (lf 286725)) (node (lf 88859811120685952419553286) (lf 7305577262904345001996) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 14027448519) (lf 3178761)) (node (node (lf 1187857) (lf 1053936878321745964) (lf 1187857) (lf 1187857)) (node (lf 1433647) (lf 7969714098252183502870) (lf 1433647) (lf 1433647)) (lf 5973385241) (lf 3227975)) (node (node (lf 12282224791) (lf 125358956118106) (lf 12282224791) (lf 12282224791)) (node (lf 104465887019158) (lf 7969849215037097885734) (lf 104465887019158) (lf 104465887019158)) (lf 13134604257418583777348) (lf 3375485)) (node (node (lf 87971467526284) (lf 5682263782215928414216) (lf 87971467526284) (lf 87971467526284)) (lf 4765294601) (lf 7315693645) (lf 94568200896536))) (node (node (node (lf 581639) (lf 7822338313941447966760) (lf 581639) (lf 581639)) (node (lf 26940786663433) (lf 7305604284502109274124) (lf 26940786663433) (lf 26940786663433)) (lf 7584096337) (lf 3326231)) (node (node (lf 14027071633) (lf 8412670159695316156468) (lf 14027071633) (lf 14027071633)) (node (lf 12819226795) (lf 8560172038198548529174) (lf 12819226795) (lf 12819226795)) (lf 122060489244874) (lf 3391829)) (node (node (lf 5972893705) (lf 8412670172889455689804) (lf 5972893705) (lf 5972893705)) (node (lf 105015911276699) (lf 7969849220534656024624) (lf 105015911276699) (lf 105015911276699)) (lf 131407277777063) (lf 83569326358535)) (node (node (lf 10671579287) (lf 5903651732698609958920) (lf 10671579287) (lf 10671579287)) (lf 7047159817) (lf 1076488969238724782) (lf 128653061865496))) (node (node (node (lf 352267) (lf 98967589650476) (lf 352267) (lf 352267)) (node (lf 11879653513) (lf 8191120057635816423436) (lf 11879653513) (lf 11879653513)) (lf 1794259) (lf 3260711)) (node (node (lf 7748434236364146507923) (lf 954863183003811894) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 797232803100295312) (lf 8191120065332397817882) (lf 797232803100295312) (lf 797232803100295312)) (lf 6510338139) (lf 3514795)) (node (node (lf 50031738724379) (lf 1026937269984690260) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228309039) (lf 8781541996272953114686) (lf 4228309039) (lf 4228309039)) (lf 62129454243881) (lf 1053944574500093963)) (node (node (lf 88521290481808) (lf 7969759126551875895304) (lf 88521290481808) (lf 88521290481808)) (lf 128657491853515) (lf 974931) (lf 1035911484695953432))) (node (node (node (lf 385035) (lf 8633995055385167888428) (lf 385035) (lf 385035)) (node (lf 129204361715875) (lf 7674539170375017906196) (lf 129204361715875) (lf 129204361715875)) (lf 14564352199) (lf 3424565)) (node (node (lf 810733705035423890) (lf 102262098362426) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12550824083) (lf 7305766425083811184672) (lf 12550824083) (lf 12550824083)) (lf 6913040483) (lf 3309935)) (node (node (lf 981886983952621714) (lf 8634112179761805312100) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 6778626117) (lf 8560226107782356140102) (lf 6778626117) (lf 6778626117)) (lf 13355929156955920744490) (lf 1053967664244621323)) (node (node (lf 12148121763) (lf 7674737322161552801800) (lf 12148121763) (lf 12148121763)) (lf 936861435992506508) (lf 1900760) (lf 10469769244)))) (node (node (node (node (lf 286739) (lf 7822239234749645635624) (lf 286739) (lf 286739)) (node (lf 100617059377319) (lf 8191020978444014092300) (lf 100617059377319) (lf 100617059377319)) (lf 14966972619) (lf 3244301)) (node (node (lf 5435957257) (lf 116560312827956) (lf 5435957257) (lf 5435957257)) (node (lf 7449485359) (lf 7969741119849947774998) (lf 7449485359) (lf 7449485359)) (lf 1777817) (lf 3408201)) (node (node (lf 18143619768329) (lf 15301640288) (lf 18143619768329) (lf 18143619768329)) (node (lf 3691421721) (lf 7674728331454972461094) (lf 3691421721) (lf 3691421721)) (lf 127558718603460) (lf 3473789)) (node (node (lf 4228128799) (lf 7969660047360073564168) (lf 4228128799) (lf 4228128799)) (lf 7047159879) (lf 62129856929895) (lf 810731503327019032))) (node (node (node (lf 1630343) (lf 954855486422417448) (lf 1630343) (lf 1630343)) (node (lf 57727112241161) (lf 8191048000041778364428) (lf 57727112241161) (lf 57727112241161)) (lf 14027440332) (lf 3326235)) (node (node (lf 1543675923) (lf 1035926877858742324) (lf 1543675923) (lf 1543675923)) (node (lf 16040583343) (lf 7969930271034297679894) (lf 16040583343) (lf 16040583343)) (lf 999919527894007962) (lf 3539285)) (node (node (lf 88520954929289) (lf 981896875395989580) (lf 88520954929289) (lf 88520954929289)) (node (lf 104466155389082) (lf 7969876242132420296752) (lf 104466155389082) (lf 104466155389082)) (lf 127008828350631) (lf 10470088732)) (node (node (lf 14966579351) (lf 7305631303900850290696) (lf 14966579351) (lf 14966579351)) (lf 12101532535098593280008) (lf 62129856716849) (lf 918817894384107544))) (node (node (node (lf 80999653353768227677749252) (lf 819749697698054188) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1044931881915957384) (lf 7453376395475658784780) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 51132995625029) (lf 3522857)) (node (node (lf 46732801155093) (lf 1026920777310273590) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318323159184) (lf 8191147086930162090010) (lf 97318323159184) (lf 97318323159184)) (lf 14967070927) (lf 3457381)) (node (node (lf 87421711769747) (lf 8486529211176512684116) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015911309471) (lf 8191327250706466537534) (lf 105015911309471) (lf 105015911309471)) (lf 7047258153) (lf 14630838362)) (node (node (lf 1368227) (lf 8560081958509419560968) (lf 1368227) (lf 1368227)) (lf 44535388921869) (lf 13651122103079349665842) (lf 756690505747988508))) (node (node (node (lf 81605370723245044590002182) (lf 954857686519414828) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1053944579064430763) (lf 7231844334202947633172) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 14564253847) (lf 3309881)) (node (node (lf 954862087519273109) (lf 13690994764) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 11363716799950764785684) (lf 8560145022098342395936) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 15504023779) (lf 3441009)) (node (node (lf 15944730714125) (lf 855771897982861344) (lf 15944730714125) (lf 15944730714125)) (node (lf 14228750533) (lf 8781623070961850581072) (lf 14228750533) (lf 14228750533)) (lf 129207851638955) (lf 85772107743256)) (node (node (lf 15369347241) (lf 7969930263337716285448) (lf 15369347241) (lf 15369347241)) (lf 1695823) (lf 761917) (lf 10469900316)))) (node (node (node (node (lf 1335431) (lf 112161460944936) (lf 1335431) (lf 1335431)) (node (lf 127005875298467) (lf 7453160222693544607756) (lf 127005875298467) (lf 127005875298467)) (lf 16040845519) (lf 3260687)) (node (node (lf 9731940489) (lf 126455917625396) (lf 9731940489) (lf 9731940489)) (node (lf 4228243495) (lf 8560081966206000955414) (lf 4228243495) (lf 4228243495)) (lf 12765570287955625001034) (lf 3244363)) (node (node (lf 48929945346057) (lf 126459138850916) (lf 48929945346057) (lf 48929945346057)) (node (lf 171527438139416) (lf 8560226090190170095654) (lf 171527438139416) (lf 171527438139416)) (lf 57731273252903) (lf 3383707)) (node (node (lf 6375596059) (lf 7010438362724686807048) (lf 6375596059) (lf 6375596059)) (lf 7047094341) (lf 110620845065368920025317422) (lf 819738701508034584))) (node (node (node (lf 79790579942186610048679940) (lf 8486484150990983086120) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7046766601) (lf 7305631306099873546252) (lf 7046766601) (lf 7046766601)) (lf 14027440272) (lf 3522845)) (node (node (lf 10403094675) (lf 119858981978166) (lf 10403094675) (lf 10403094675)) (node (lf 62125695672337) (lf 7231844337501482516506) (lf 62125695672337) (lf 62125695672337)) (lf 6241869853) (lf 3473755)) (node (node (lf 119307280490633) (lf 112157703012428) (lf 119307280490633) (lf 119307280490633)) (node (lf 4094124077) (lf 8781623053369664536624) (lf 4094124077) (lf 4094124077)) (lf 1044962122311188646) (lf 92366493253643)) (node (node (lf 10625473221738958618640) (lf 8560009900915381501960) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 99740291179273090748661770) (lf 62129454063665) (lf 8486457120597125791768))) (node (node (node (lf 94568470151309) (lf 119858310889516) (lf 94568470151309) (lf 94568470151309)) (node (lf 90068884478223274941366282) (lf 8560226075896518934540) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 102762974726246480931749908) (lf 3326251)) (node (node (lf 117108257235091) (lf 8634112154473037873206) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282405043) (lf 8781650062872800903194) (lf 12282405043) (lf 12282405043)) (lf 53332690018385) (lf 3408231)) (node (node (lf 120407060603027) (lf 1053958868554301524) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015844126878) (lf 7969885260326791331908) (lf 105015844126878) (lf 105015844126878)) (lf 15638257833) (lf 15301927012)) (node (node (lf 11476983971) (lf 7969849198544423469064) (lf 11476983971) (lf 11476983971)) (lf 100344827939109294114947140) (lf 15168323762) (lf 98966515908636))) (node (node (node (lf 1695889) (lf 1026915279752134700) (lf 1695889) (lf 1695889)) (node (lf 33538393350187) (lf 8560009907512451268628) (lf 33538393350187) (lf 33538393350187)) (lf 122060287918278) (lf 3506491)) (node (node (lf 10256632912558071889926) (lf 13691125836) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 4228309031) (lf 8560226086891635212320) (lf 4228309031) (lf 4228309031)) (lf 15504007331) (lf 3359091)) (node (node (lf 85837127663780156267462668) (lf 1071975466422616152) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 125358554316997) (lf 129207784521898) (lf 92369177608216)) (node (node (lf 125355869667490) (lf 5534689831825006821388) (lf 125355869667490) (lf 125355869667490)) (lf 7449747535) (lf 210014640652350) (lf 954848889352650780)))) (node (node (node (node (lf 4630585349) (lf 125355600674856) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707362447494) (lf 6272586616372495335436) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 62128917192783) (lf 3211543)) (node (node (lf 10805715081) (lf 918833286473154612) (lf 10805715081) (lf 10805715081)) (node (lf 11879702695) (lf 7305793441184017317910) (lf 11879702695) (lf 11879702695)) (lf 122610245066955) (lf 3457357)) (node (node (lf 5972893717) (lf 15435956326) (lf 5972893717) (lf 5972893717)) (node (lf 11584834534455804051482) (lf 8191210146121038413866) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 131407277777123) (lf 3506559)) (node (node (lf 10805829787) (lf 7969669054559328321544) (lf 10805829787) (lf 10805829787)) (lf 7046995977) (lf 131407344877742) (lf 119856968712216))) (node (node (node (lf 92368641532038) (lf 8486529186987256873000) (lf 92368641532038) (lf 92368641532038)) (node (lf 15637749927) (lf 7453232280287582666764) (lf 15637749927) (lf 15637749927)) (lf 5704933443) (lf 3293473)) (node (node (lf 12013723795) (lf 128655075131446) (lf 12013723795) (lf 12013723795)) (node (lf 11216124826914795126800) (lf 7969741122048971030554) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 6241820749) (lf 3318163)) (node (node (lf 972861642219094152) (lf 981901273442500692) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4094009373) (lf 8560172060188781084734) (lf 4094009373) (lf 4094009373)) (lf 62129454243941) (lf 12080021515)) (node (node (lf 725166411895472272) (lf 7305658325498614562824) (lf 725166411895472272) (lf 725166411895472272)) (lf 129206509478091) (lf 13577312604388730732592) (lf 1053925882802733080))) (node (node (node (lf 139275) (lf 128654404042796) (lf 139275) (lf 139275)) (node (lf 102815948431523) (lf 7969669061156398088212) (lf 102815948431523) (lf 102815948431523)) (lf 119311307415701) (lf 3178801)) (node (node (lf 99516339658901) (lf 125356808634426) (lf 99516339658901) (lf 99516339658901)) (node (lf 12550856883) (lf 7674638256163890004000) (lf 12550856883) (lf 12550856883)) (lf 12986944728738600517712) (lf 3391851)) (node (node (lf 837756402579759250) (lf 125351842578528) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 5033730115) (lf 8191327254005001420868) (lf 5033730115) (lf 5033730115)) (lf 61030076604459) (lf 917511)) (node (node (lf 15235113123) (lf 7674728314962298044424) (lf 15235113123) (lf 15235113123)) (lf 114912724082885) (lf 974951) (lf 102265050841116))) (node (node (node (lf 1433759) (lf 8634103141776224976940) (lf 1433759) (lf 1433759)) (node (lf 11068532865974057410572) (lf 8781695095570539806740) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 122059885166742) (lf 3309887)) (node (node (lf 100615985504407) (lf 126458065109076) (lf 100615985504407) (lf 100615985504407)) (node (lf 34638307581975) (lf 7969786164642314584102) (lf 34638307581975) (lf 34638307581975)) (lf 107598678076773038304280644) (lf 3252619)) (node (node (lf 720662262378037388) (lf 7231754255613330292744) (lf 720662262378037388) (lf 720662262378037388)) (lf 126457663250566) (lf 7315742765) (lf 8633832914803465977880)) (node (node (lf 1368103) (lf 6272559594774731063308) (lf 1368103) (lf 1368103)) (lf 6375989319) (lf 3252619) (lf 85769423945756))))) (node (node (node (node (node (lf 155659) (lf 8043591156435308150824) (lf 155659) (lf 155659)) (node (lf 88859811120685952352403462) (lf 7453151215494289850380) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 14966989007) (lf 3227913)) (node (node (lf 1140957193) (lf 100067638165556) (lf 1140957193) (lf 1140957193)) (node (lf 3288719403) (lf 8191075027137100775446) (lf 3288719403) (lf 3288719403)) (lf 6510288921) (lf 3260743)) (node (node (lf 6715326495144419672198) (lf 126458467762266) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 100617260679318) (lf 8560145025396877279270) (lf 100617260679318) (lf 100617260679318)) (lf 15638241507) (lf 3391869)) (node (node (lf 1302559) (lf 5903624711100845686792) (lf 1302559) (lf 1302559)) (lf 5973352519) (lf 7315693613) (lf 7822194189957278826520))) (node (node (node (lf 1122439) (lf 918826689403387944) (lf 1122439) (lf 1122439)) (node (lf 57727649128487) (lf 7453178237092054122508) (lf 57727649128487) (lf 57727649128487)) (lf 6510223377) (lf 3195163)) (node (node (lf 14027202705) (lf 8634031088580233429044) (lf 14027202705) (lf 14027202705)) (node (lf 16040452267) (lf 7674737329858134196246) (lf 16040452267) (lf 16040452267)) (lf 122060489244826) (lf 3424597)) (node (node (lf 88520954929301) (lf 8486457149184428113996) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015911211163) (lf 8191210149419573297200) (lf 105015911211163) (lf 105015911211163)) (lf 128108608413863) (lf 83571944194072)) (node (node (lf 12819095707) (lf 7969687068957837836296) (lf 12819095707) (lf 12819095707)) (lf 12101532535098593296452) (lf 62129856946225) (lf 10201464856))) (node (node (node (lf 614411) (lf 7527082324569524437036) (lf 614411) (lf 614411)) (node (lf 15637815465) (lf 8781415867995595816972) (lf 15637815465) (lf 15637815465)) (lf 1728659) (lf 3309863)) (node (node (lf 1220629) (lf 8412670160794827784246) (lf 1220629) (lf 1220629)) (node (lf 97318457409704) (lf 8560054946807259938842) (lf 97318457409704) (lf 97318457409704)) (lf 6510338127) (lf 3375461)) (node (node (lf 50031738740763) (lf 1035944469373648980) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228309023) (lf 7969930293024530235454) (lf 4228309023) (lf 4228309023)) (lf 7047274537) (lf 13690830859)) (node (node (lf 88521156264080) (lf 7231916385199915925512) (lf 88521156264080) (lf 88521156264080)) (lf 128657491869899) (lf 811091) (lf 1053925883205468184))) (node (node (node (lf 647179) (lf 918828889500385324) (lf 647179) (lf 647179)) (node (lf 129205167022243) (lf 7969687075554907602964) (lf 129205167022243) (lf 129205167022243)) (lf 14564352151) (lf 3522869)) (node (node (lf 954848893111279762) (lf 1026922977138868282) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 6863008549520194945170) (lf 7674701306558673305632) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 7181475939) (lf 3342703)) (node (node (lf 1286173) (lf 1035953266137808996) (lf 1286173) (lf 1286173)) (node (lf 6778691653) (lf 8560262136579375169606) (lf 6778691653) (lf 6778691653)) (lf 131407411962059) (lf 128650377510923)) (node (node (lf 15369347235) (lf 7969885227341442498568) (lf 15369347235) (lf 15369347235)) (lf 114362968260748) (lf 958557) (lf 125354795368476)))) (node (node (node (node (lf 548883) (lf 819747497601056808) (lf 548883) (lf 548883)) (node (lf 127005338443943) (lf 8559955859918876213260) (lf 127005338443943) (lf 127005338443943)) (lf 16040714443) (lf 3162383)) (node (node (lf 3288604689) (lf 119858847760436) (lf 3288604689) (lf 3288604689)) (node (lf 3154468903) (lf 8560036930209727168534) (lf 3154468903) (lf 3154468903)) (lf 14564368537) (lf 3424585)) (node (node (lf 2214797335) (lf 15435874400) (lf 2214797335) (lf 2214797335)) (node (lf 3691323417) (lf 7969876236634862157862) (lf 3691323417) (lf 3691323417)) (lf 1892455) (lf 3506557)) (node (node (lf 6375612447) (lf 5903633718300100444168) (lf 6375612447) (lf 6375612447)) (lf 5973270537) (lf 7584211051) (lf 100065759117336))) (node (node (node (lf 1122313) (lf 8412670153098246389800) (lf 1122313) (lf 1122313)) (node (lf 3288670217) (lf 8781343810401557757964) (lf 3288670217) (lf 3288670217)) (lf 114912791199888) (lf 3375389)) (node (node (lf 1812111379) (lf 102266795671606) (lf 1812111379) (lf 1812111379)) (node (lf 1450033) (lf 8560226081394077073430) (lf 1450033) (lf 1450033)) (lf 6510321755) (lf 3359067)) (node (node (lf 119307817394327) (lf 1026932871938179148) (lf 119307817394327) (lf 119307817394327)) (node (lf 102816283967642) (lf 7969885249331675054128) (lf 102816283967642) (lf 102816283967642)) (lf 131407143297191) (lf 10469212171)) (node (node (lf 14966841503) (lf 7674566185375712411656) (lf 14966841503) (lf 14966841503)) (lf 1663051) (lf 62129722695761) (lf 8043735262827291246616))) (node (node (node (lf 95118293082253) (lf 102266124582956) (lf 95118293082253) (lf 95118293082253)) (node (lf 1400875) (lf 7674755338759085572108) (lf 1400875) (lf 1400875)) (lf 46734814781461) (lf 3195179)) (node (node (lf 46732801187861) (lf 1053942375477149750) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691421747) (lf 7674701303260138422298) (lf 3691421747) (lf 3691421747)) (lf 14967070879) (lf 3506533)) (node (node (lf 102815008792731) (lf 1026937270790029396) (lf 102815008792731) (lf 102815008792731)) (node (lf 860289795624386718) (lf 8560262132181328658494) (lf 860289795624386718) (lf 860289795624386718)) (lf 7584161833) (lf 14630469643)) (node (node (lf 1400995) (lf 7231979435594699227144) (lf 1400995) (lf 1400995)) (lf 42336231399437) (lf 1859795) (lf 6641602571436743295004))) (node (node (node (lf 1187975) (lf 8412697176895033917484) (lf 1187975) (lf 1187975)) (node (lf 1053944578930204834) (lf 7305631310497920057364) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 14967005383) (lf 3359035)) (node (node (lf 1237015) (lf 125358016593996) (lf 1237015) (lf 1237015)) (node (lf 12148170901) (lf 8560172043696106668064) (lf 12148170901) (lf 12148170901)) (lf 15772459235) (lf 3457393)) (node (node (lf 18143888187405) (lf 936836691275677728) (lf 18143888187405) (lf 18143888187405)) (node (lf 15302492357) (lf 8781650096957661364312) (lf 15302492357) (lf 15302492357)) (lf 130857656139978) (lf 8412417942723020161048)) (node (node (lf 15369412777) (lf 8560226073697495678984) (lf 15369412777) (lf 15369412777)) (lf 5436465227) (lf 1711431637323710524) (lf 7822338307344378200092)))) (node (node (node (node (lf 1335443) (lf 116559507521576) (lf 1335443) (lf 1335443)) (node (lf 6715398561535624495238) (lf 7674521151578461880332) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1712209) (lf 3293455)) (node (node (lf 10805715085) (lf 128654940913716) (lf 10805715085) (lf 10805715085)) (node (lf 7449468967) (lf 7969849206241004863510) (lf 7449468967) (lf 7449468967)) (lf 12765570287955625000986) (lf 3342667)) (node (node (lf 5972893719) (lf 128658162139236) (lf 5972893719) (lf 5972893719)) (node (lf 1531963) (lf 8560262118987189125158) (lf 1531963) (lf 1531963)) (lf 61029808136231) (lf 3408255)) (node (node (lf 4228112407) (lf 7231799291609604079624) (lf 4228112407) (lf 4228112407)) (lf 5436383241) (lf 131407411994831) (lf 102264782405656))) (node (node (node (lf 92919001391241) (lf 8634058103580927934504) (lf 92919001391241) (lf 92919001391241)) (node (lf 10920940892388331929608) (lf 7453205258689818394636) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 14027423888) (lf 3178785)) (node (node (lf 12013707411) (lf 12214599734) (lf 12013707411) (lf 12013707411)) (node (lf 62125695639569) (lf 7305631313796454940698) (lf 62125695639569) (lf 62125695639569)) (lf 6510321749) (lf 3490139)) (node (node (lf 119307817394313) (lf 8486529206778466173004) (lf 119307817394313) (lf 119307817394313)) (node (lf 4094124061) (lf 7305793463174249873470) (lf 4094124061) (lf 4094124061)) (lf 1071984270166769830) (lf 11543830572)) (node (node (lf 10625756950164884619280) (lf 6494001586253917896712) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 99740291233317385855918090) (lf 13577312605488510992464) (lf 954846691403137048))) (node (node (node (lf 112160656195725) (lf 11543511084) (lf 112160656195725) (lf 112160656195725)) (node (lf 90068884532267569981440010) (lf 5903633724897170210836) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 102762974726248130400518164) (lf 3457325)) (node (node (lf 99516339626131) (lf 1053942375879884854) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550840499) (lf 7969741125347505913888) (lf 12550840499) (lf 12550840499)) (lf 53332690018337) (lf 3424615)) (node (node (lf 120409073885339) (lf 1026940569324912730) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015575691422) (lf 8560181070686570725444) (lf 105015575691422) (lf 105015575691422)) (lf 15638241449) (lf 15301640203)) (node (node (lf 12013854883) (lf 8560145008904202862600) (lf 12013854883) (lf 12013854883)) (lf 100344827939109294114947084) (lf 958565) (lf 8412526031313100505116))) (node (node (node (lf 1302663) (lf 1053936877919010860) (lf 1302663) (lf 1302663)) (node (lf 11068532865974057410602) (lf 8781370836397368541204) (lf 11068532865974057410602) (lf 11068532865974057410602)) (lf 122060287918230) (lf 3522875)) (node (node (lf 10256632915856673923078) (lf 119860995244116) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 4228309015) (lf 8781587015776552484896) (lf 4228309015) (lf 4228309015)) (lf 15772442787) (lf 3391859)) (node (node (lf 88521223397525) (lf 5460866824533992112136) (lf 88521223397525) (lf 88521223397525)) (lf 1630279) (lf 7584194667) (lf 756688306724732952)) (node (node (lf 125356406538402) (lf 5682263784414951669772) (lf 125356406538402) (lf 125356406538402)) (lf 5302214727) (lf 210014640521278) (lf 8412670146501176623132)))) (node (node (node (node (lf 73735) (lf 126455112319016) (lf 73735) (lf 73735)) (node (lf 8486322024707295297670) (lf 6493947545257412608012) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 6510223437) (lf 3227927)) (node (node (lf 11879456905) (lf 918833287546896436) (lf 11879456905) (lf 11879456905)) (node (lf 12819243183) (lf 7453367393773962166294) (lf 12819243183) (lf 12819243183)) (lf 122610245066907) (lf 3490125)) (node (node (lf 2214797321) (lf 15704391786) (lf 2214797321) (lf 2214797321)) (node (lf 11584825526706189451290) (lf 8781623050071129653290) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 128108608643271) (lf 3539327)) (node (node (lf 10805829783) (lf 8191029983444245594120) (lf 10805829783) (lf 10805829783)) (lf 7047159889) (lf 1076488969238724782) (lf 10201333784))) (node (node (node (lf 92369178402950) (lf 8634112146776456478760) (lf 92369178402950) (lf 92369178402950)) (node (lf 97318121824393) (lf 7969741114352389636108) (lf 97318121824393) (lf 97318121824393)) (lf 1745107) (lf 3162407)) (node (node (lf 14161207443) (lf 12214730806) (lf 14161207443) (lf 14161207443)) (node (lf 11216124826914795094032) (lf 6494019610548032061466) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 6241820701) (lf 3375457)) (node (node (lf 972865490711134344) (lf 8412697198885266473044) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1564735) (lf 7674737351848366751806) (lf 1564735) (lf 1564735)) (lf 7047274597) (lf 12214255627)) (node (node (lf 725166411895472272) (lf 7674593206973476683784) (lf 725166411895472272) (lf 725166411895472272)) (lf 129207314784459) (lf 958563) (lf 83570400690200))) (node (node (node (lf 253969) (lf 11543642156) (lf 253969) (lf 253969)) (node (lf 129204227498147) (lf 7010456383720266088468) (lf 129204227498147) (lf 129204227498147)) (lf 118761551708356) (lf 3211569)) (node (node (lf 117108525703317) (lf 126456320278586) (lf 117108525703317) (lf 117108525703317)) (node (lf 12282388643) (lf 7969786161343779700768) (lf 12282388643) (lf 12282388643)) (lf 12986944728738600517664) (lf 3441003)) (node (node (lf 981871590655615122) (lf 1053968763756265568) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 5033746499) (lf 8560262135479863541828) (lf 5033746499) (lf 5033746499)) (lf 13355938164705535475786) (lf 917515)) (node (node (lf 11611218083) (lf 7969876220142187741192) (lf 11611218083) (lf 11611218083)) (lf 114912724082829) (lf 974903) (lf 112160655638556))) (node (node (node (lf 1695903) (lf 1026915280557473836) (lf 1695903) (lf 1695903)) (node (lf 11879686315) (lf 7010483406417541988374) (lf 11879686315) (lf 11879686315)) (lf 1777753) (lf 3350935)) (node (node (lf 10671562903) (lf 128657088397396) (lf 10671562903) (lf 10671562903)) (node (lf 105015642841255) (lf 8191147093527231856678) (lf 105015642841255) (lf 105015642841255)) (lf 13134604257418583777378) (lf 3449251)) (node (node (lf 87971467575444) (lf 7453115184498247565320) (lf 87971467575444) (lf 87971467575444)) (lf 5436399685) (lf 7584194661) (lf 756688307798474776)) (node (node (lf 56628540153895) (lf 6493920523659648335884) (lf 56628540153895) (lf 56628540153895)) (lf 7449731143) (lf 3318163) (lf 94569274638376))))))
set_option maxRecDepth 524288 in
private def p24655 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14162eb850489fb175c27e44ff8bae13fa01cc02900711b5e37f86f88d971bfc36b468f8dfe1a3a325c6ff0c951b1637f86ca8d031c2438346698dfa19a2307c7010c1d19de34086768ccf1a04333465b8d02196a326c6810c9918d634086348d871b1436146b78d8a1ada355c6c50d551a7e362869e8d231b1434846338d8a18ca370c6f10dc11b6637886d88d3b1bc434e46cd8de21b3236dc7150db51b4e38a86d28cff19fc37346bd8d7a1b92336c6bd0cd91aee37186ba8cd71b8c335463b8dc618ea2f7c7110bdd1c3638785ee8e0f1c1c2f747058e0a17ba385c70d0bdd1bee38585ee8b9b1bec2e641b58112007c0da4c9b8632064c148834898fb008c63e4c2d816200846164c638056318a5cbc0a1172d32660528bac842f00ac10b421f8056087a10dc02b043508660158218843b00ac10e41078052041a637c0a117492dce0158b729877025401d4c23855a31620dac1b50069049e0cf8029024e308a32bc6f10cad190e27785748c530bd43214149808a064c18c86290291193e61d864e86fb004c1be41bf834606fa33ccc350cf118a63148256982f1344328c445095518a632886288cfb1af433e4643852a008c0c98c6f0c86305a64bc191192b0be432346438c861bf433c46978cfe1a5a649c1a91905324604f803d804e00f2647c19f010532360e681f49917104429c4c33804630ca644c09d007518562a1843680db18540364c87814e321620280829907029c640c407010500e6094803898ff011462546398c7206da638c35f18e130c6618806c98fb0a3c60b4703814e31ea341c6830d271c0c3494c7b8536020a619c2f5040d210e0368c3301e521064208593108531e6015829d010531d60c9804318e931de17e864698eb02c4639c2fd1895186630c806c98e315741dc460f8c1e01b2624c06d0c1e1c046244c199832080a37bc7090dee1732637c319069130860868089044a0a24323c01f187a1af43238201001a00146104c3d803e182c3118c3c986330c4102467b8dc619ea612c06d184a06da636c2730589194e35e865298d7020421a4c4f839e0a0a345c67f0d1518460e781f28c1b184403641b5989e06d2303c6070c191bbe01586ee98d3069c633c29f06a9094e022825291c30ccc4704c658e2e19c638486708c7330d431c46518dc61942350c09905020152300c6010d41318e14e821698c301c403b80388ddf0a743774c5f8e2e1ac638486b08c2f185c03646a58e121a9262ec1a706b1316e169834106393166204808298af10542684c558396145c1034c5380da30c460b4c518dfa190a627c6390c0f1bf43034c4d821a06d2625c02100da30cc07c4c498cba0afa337c7150cdd2e1e05281c48577304415d46f58b9a17bc5c386f4988f17dc389c5ef170e1c4a622cb790d8d187e02280230396187c12a864118871c0c3274c319862190a620c0230c3d180603686010c31184e309806c8d0b1bf43424c3f8c8e1af4344461f8396080a2fec35f06f117ee010808b045e044c036860f0c2617ec2fe86050c3e30f601a800301e130ee381865e9873100c0414c37986601b2331c66300d930d637e861e9867187c618c6fd0c25198e30a8bcb01e117fe2ff8662981f00d40368c0f0c0930be3718628985b0644078403b804e00ea615c0270071189e3818626985301b431387030c2118fe0118223040206d431f87010c6d309e0da806d184b303c31b4c238166041a310c6210dc61912610c0f1006a186e30d87010c09307e2ff8646983b0aa41834c1b8e2e1b7638486dc9833191c03685ff0c2d305e0e58200982b02ec0b24c1385723046036865d181f1c043074c0d80e60d62605c02b05521bbe0e68216807f009c01f460380560aa40e6821886a7180c377435186a601f41a841d983ae07642ea4c0982020c1a603c05107d530160dd818498070b541784c01977200625fdc43f09122fea5ffc5df0bed2ff606e8bf897f7038c2304bf985ae0bc25fbc4dd17eb1a9438486c097e710fc2458bbb81be1182332c5ef177619925f8c2d701c20bc237cc6f90b991a9e37f86a697df03042ea46af8e2a1aba5f6c0a305892fae195832d05c609aa5f4c6ff0cc92f9e00b84f897cb0a941344be3854609aa21bc5f30b6e1c4c38a86e8885b10b403a843697c307440e7832e97bf0cac19781cf17bb0a941354bdb88e611bc0624bd9804e027c122803897af009c124803e97ab102c1e34bd385762f4631f87010cb92f3e038807509a12f363438bcb8dc618825e4c02d08162f1e1be8bc58a3e17525e1c07b00312f062bf8bbf8bae14145dec5ef0d962eee37f870a977307440e985d4976f00b4205837c976b10540414bb38b9e11da5d8c09d175f009c09b803a838f02cc07341c1838e01c40e04bad880e10d25d5c2cb175301f40e14ba7804e027c122803c974b009c124803c9747034c0f2801897430a842d14b9f88160f025cec407086a01c42684b9b880a2e66016837c972f101421a4b95804e028401e4b9383462e4620384d0971f009c050803a971b0f7420183c09717111c5c4c1e900312e1e38a8704970b0a9c1364b8383aa09a25c0c57b0762158a364c7090d912dfe2f786570de21c325bec4b30762126a5bdc4af092d2de638a871296ef030c0af4b75867a217a221c44300312dce0ea82a3043d2dc62c084b907a9) (q (ReplayFast.packedGroup 6 0x4bc0e24c278b2e13cc29847d7831a309a24fc49f02c91ece0ec82168f17124c0a54655832202c407c461f8042066430b460d851e081a15bc19701f10ad61dd8cd68563011c2ae81cb05621c3c101861f0c920ad433f859485630ac412a8655188619fc30682b70b290ac615982b10f07366c2ca476f8f061e2c3b780cd0fed1e2e06480cf0f651e0e3c587d7019622923b5c78300961daa6ddc43f0ba936e61b38db789ce13f26dac1011b6711142528bb708f936c60d08d569a9715dc2628d4b0b8e17142af8c1b0be5352e26285771a9612526d7c57f096e12042a48dad86ce347a227c5c7089e140a6d4c33d1b5136ae1df83e89b53162402583db8e161a741ed4d2f8afe163c2738d2f0abd125625784c50929369e08f812509c12a6e029828294bf1b1437646f595360bd454845e18bc213ac37a4a17896e176452f4a139b4e285c1e58a129b4f0f341e78aa09b4b356426f4d259a4a363a6d1cb790be917362e68da18d56114252fc2d30682297a6cfc58b0be9367606381829b371af430b4d9989ce13fa6cbc54b09fd363e2418d818876114a356c6670d59147628e85d486a71c2c1a985b68ce71b843394cfd8e161b3427e4ab399fa1582389c7130be9297e19a8d809463297c6c78a6b02da28c252fca5f15653656262849694532b44574816b14951c660b7816914511b5e36b87189b270d4c3854d039a061bea6c8cd2508a1297e52f816f1441363e0b4816b140128ee0b68a3a9b1b0a8c0ea82188c37186c0784d8b853a073411c8218905f20bc1b288249b13040421f8d8788ee11e46c2c4111731360e2be85930d021c5c6b64d818afa0944382866f0635076e0ed81dd0ba935fe2ea81dd065d35f602282870c2d35ee0e6823d04311a0e1fb835f06f21a0c1dc4d7987f60d7c28b83789aef02c43274d759a720f1a6b9c04707f2183a6b8c2950336184a08ac11501ed35be0d3832702b935b62ee85f49ad7068c0414d67853609fc580c1cf04d127366b389cd04522c026b4c09d1855359e1188223045e270a6b2c57f1a85358e2228d049ac3139c2814d5f8d4e1b7a6aeca0b022a27d26adc0a5012e2822551c3a1072e2a8a303c52f043d0136303804c9ab31b0c3864d57854a020a6aac57117a902b605680b113ed210e06081648c9f008442142b980ea01cc2d04253850e0ae432782529aa701d401e4c37831630dc07b4d51864e2f926a7c5611a9b0cfc12783289a971adc38e86b50dc2163c2af82cd8b8617ca163c2cd00e60b1a6a4c0530309351e5bc85f29a8b0bdc5464d4389ca13fa6a0c51b0da61b1a69fc4df1a7b1b0c38e4d3b81ba0bc269cc445094d34de05a815c9a6b163c2fa4d33854a0d5a698c4891a4134be27e8d2d8d8a1b7a695cd2508ad34a61ef842c9a4f1c2c1a985bc80b3026c02c4d258d561c32691c4c5095e137a690c44108c133962bc8ce49a3f1a9436484fd0b8e11422b1c5770ac534760ab81829a370b546884d1986da143268bc43f08c134560ab8d13877e12aa688c1010609343e130832e8ac7163c2b14d0d89de15ba685c3bf0949342636d86989a0f1b0426e4d0582ae129a24cc4c50931340e35384529a030a941aa43d7884616041eb4cff89e2006267ec6db0e0933ee20b84dc99f311042524ce38962338a67bc0cf02e933d6130857099e71c14168866f063d33c6130832899df0984676c2d7065133ae168831e99d3073c1354ce7808e01046734ce5808e01146724ce788460f5a672c4e70ac90c8616983410641338e21d849a98bb0a941938c5c8d13008c3448685183e184c670c0090405337e05281c299bb068c0528c80979b00842fe8bcd01f10d26145834899b713cc2b74cd98516185c33e8348949b294c28b8a4c99af133466ac4450949334e0d280bb02b9334606082d702b9330e04f8cc2999f02d40ce817702b933360fd81f505b20bc2665c1a10389332627b8018998f14a42ea4cc585fa326a661c24b0079199633282ec998300a40d58082997f06b40834cbd89de143265dc221007932e617a8c7c991f00a46474cb786aa32d61ab82dd065d32ce14f81af19052ed60d78bb49963168c2d084f30ae9308e0d58029184532be2878b98995b10546524bb5855a2ed2655c621040932a628385d48a1314242ea4ca7977207d25e9c2890a2616ac5e98202994b0ab42d14ca383c20062650cbe103e5327e2ff82be993b2ee40fc4c8788262e6263ac5ad057d31c60d58c558166041a618c4130105308615683549833005c05e82f103f12f1e04a803c9757142c1b84b75806a186c6164b71855a0d5a099c09d026630aa0dac11f03691c5638686c309b91c4634f870c8293043461640af815e052231fc08f0c7d1c3e0118c188e13008c6184707805a2f1a0a4c29102911c060238c708dff0a5463a46fd804a31522fec3f90bf91be60518baa8de300b464346e78316308230fc28f0c3d00d600f80348a03175c28045038bae140a100c0230401095602282548297010c0a5404d808201321dac04707690de60128378840f008c10342038046080a102c023040903e601080f881e7008407940f5804203d207bc02101ed03c601080f08767011c1d943b7808e0eda372c42316e10bb62ed82ec88af176422b44558bb21152229c5d908a5095e02282568773011c1dc44518bb21142371cb750fd9) (ReplayFast.packedGroup 6 0x12bc25c88ea9dbb1f8c25787e49db70b746dd4ed9867e0cb276bc39f07320e345a94ed58ba20ca2769c4b50976240a768c4b909761f7a36fc6df0d96146a767c5931d4e306c6b64ecd85ba1752765c5870d013b261b38da19b6e36843674ea59d4a1f52758c33b1d613b1e25884b712053b1638e8ec38b2617742f94ec18876364270bc2111c2d3afe19c8e989d7b12c4481492d896212f425b892c9d77050c1964cb582be32d41964eb98d8a350a750cea10d9d3ade0ab84a70ba62f7a75ac2dd060d3ace5db84749b2317646c84eb186721f42757c4b70fc93ab608084769d570c443c24ea984220c1a751c5791d453a9e27585930abd211e2be857b108d3a9619e884492730ce442948659272161c2c28864927321f42c489389d4715f42bd886296ff031c750469f96fe09ea1ecc04b0e1a1a7c1ec47f591f212ec3f047ef9d463a943f784b90fe93a9625d84c112453a8e25e84b7097e1fc2750c6ab08ad3a7e20583c29d3b2d1c5a0837f167532d60af8cb49d370ca40d3815e9d33139c2bc8e97977a13fa74aca21145e17c45164e93839e0062748c44308c2036400c4e8f878e100c1f54e359c6a1f9a746c07f06ad38e671c88969d1701d41e34e8986662362738cbe91ce13a1e19988e29cbb005c72e4e8580fe0f1a741c1a706a93a06212854f0b6d113e22b844f08a139fe0dc80829cfb01ec1e34e7b814a0602719ce2d1c6539e620783c69cbb09c404083c69143228472e88a69cab395444c4e778b9e11d273ac1a51ce702ec0af4e718b920bb2737c0a5086939b620785a09abf357c2294e6b8aa23832734c4e50a7a15fc67e46018aa21802733c4251ab1399636e8e638dd616da730c4250b6d397e2ee85910be539764548d4b1145394e72989549cb7029c1654e59923e164448d4e5786761f8a72ac33b0fd9394e2c889509ca3208c18588be92c3163c2c9896092a7163c2c98952915b163c4564e4f88761252726c01905ca392e22385d49c93111c081847c9c8f01f40e24e4596f23902721c06f003139062c88d6c9c7f0cec3f24c37804230da71ec47f0bc938ee69684fe9c730cec3f54e3786ce358271ac1b30f4138ce44483370fa938c60ea82a304e138be1a08c5b18ca17d2456c593115933ce1998cf29c5b0ccc19d87dc9c570a9c2d04e29833a070a6d4c4c11b51325e1148c96983302cc60c4d418a7a35026ecc5dd1bb132561148c949b9f024c63a4d71804635c26c4c48b1b112f360cc8bcc97a7089c5e94c419882373a6c7c4b11b1d352e2c78d4a8f1706543c54db98af236e2713c19901f11266257849899cf1604673470187ee1c0237ec2930df917f601285fc826f04dc6b44df1835237c26f3c1a91bcd35862bc8d609acb14f46b246078556181a712c1af16e1337e0d18cde99d70ccc675449f8352127a52ec52114b937462448dd097070a8c5c14e2382ae12a2710c1571c3f129c2e9832e99d7010c0228cea9c3b0a9c0414e1b8846137270cc3390e71385e16e83028a8315042c38d429c2b005c0fb4e138166345c1b84e11839a086a6f0c5d3060d1bbe16b832a847308e4377460d8396183255dc3330f1128ee352845290d721ac2c189549307378451d8aba823b04744c1404d882217545cc852d0099383e04c82810591383627685309c170cbc13f8bde809b11cc183401b80360132704c57f0a0a381e52f85b8893f030c24f4e058c4203da701c24704fe142c700c1cf03e937fe0d48d369bfb17546fdc4f5003137e619783589bef148c6434be383aa2f8a043c29505ea1c22026c087009a00d26fac0c3094605926f9c11f011200d26f8c40d094213426f7c1ab06ad16760e6821e8b37166c040859c9a8313946b285911a8129762e7824103b20a7410c498d931a044c52e4ded8b0a13f26dfc5171b7d37ae0bc80569bd312c421d84509ab335642704de78942057a6f2c18b011e193a6f1c2f318b937860b781691455377e4d589af06fe26b26eec37f1335376e17e86e68c0313b4286442b8c0210aa6ecc5910a3100a601680290b9e11f26ebc08b044a0a24307864f0c0a000c01a4dd5871a0e644ec4dcf9b9e2d541d28b569b9f0e6c1ce8b6698830e141c8838f16bd27ae0e5870e93d30a3c620498193d20e044f043cf93d60f3c4c04d8189623602343c6870d0a2f2c309800701e535de273857909fd2ade2e78478946b139427e4a25852a31da4d2c9a5156e05b451a49a582de05a45124987877e15ba4c2c05307d525ee0c88d768e4f1c9c4c3897702d62612393c72712f605b44d2472782de05a44bc47219b9e178c390872700ee01bc08481c51bae3754087802d0052009c4d083891331375e016802907460e2c554810d15e537560168027136a0e244d647278e42373c24687269ba7161c282472b819a115a393c727084a1caa6e8c02d005210fc23c47218e42373e016802908f601ec03b802d005213442228478931f045c4c74dcd821e260a6a3c98f0216261a52bc11f0236044c52b4a83840e188407c47218e42042403d807700de071421a8a828e43123439046bf9a8e1afa6e5c02b00520b541834a838052009c541899b021e26ba541c11f02262a0a6e4c02d0056371e27685349b8b36bc6834349831a0d226e1c2890e1d32560898c949b83030405b817e9b7f0a5c1014dbd8a4e35ea6cdc07f00ea))) (q (ReplayFast.packedGroup 6 0xaac3d946a39242222a00ac2630029184603f842e8af709f426e407b80f61aca2a9c2b310310f5635283d51b1d13c615985b8892f21840a1833f0ddd01ee353807a87630d841f1407b87aa114a014c6e90b6d005603d855100523c7c00a85e31122223444784c5112e166c456848116de2e745b68425113101ee0148015112200540148f1f111a0ec403d801506c200a444784b70876120422886a30d5e2184390814310d90ec61d88029002a222a1d8c0291e3e0ec400ac2d717be053c0a98b89002a372c00c8e7d00f20d5c67643d5818e0bc21d8c891111e0f2425983d5114e0ec445043d58792211c24083d480530ba4014437b8d661a9c6f4427d8d861bca014c02904c7055c49e402984fa00a42f583391dda2154262873710be163c5a48f1303c6353c74087fe805315ec131837b04fa00a478f873b0286235c24b855309e21d3478944f18bb61c1436d8d06892f176c25786810e1a1c5c35b84af098a218476188fc80530dec2bd827d1e3e0b745ef814311ae00a203dc07b09e21432014c2dd17be050c2ed8f1f092e154c38286db0c2200a42868ecd06c210e471e8d908c2321a445589408aa73c7c25b88f6892f12bc262870d0e421adc278849708723b321bdc57b04fa21ac131c2631b9213b4436814f0aa62d2430881cd16e214ca131cdc909da154c1318b490c2207341a5837a90d7176c4a88f1f0e76050c4a18ef510d621c4262886118be235239dc73b10d925462ed82dd17be050c78f8ef5128621ac43888610e421acc27886a70a1a0d8471e8de892873bd4340870d0e2e1adc4a18861121115ee13e853b0aa215ec2f583391dda217c42d858f084a177421b84c3098a3adc42a457b8aae15ec0ab8ca0910b0cbc699832a8af715ec2a8855704fa3c7c7838143110a0b8c0f94885910a235e2f4886b10e215dc2be8861098a220c35b8ec4910b22142ed84b70e0a1b6c38686b710c2341a442c5db110a214c38286db115623f2442c4af11ed15ee13e85db1e3e23fc44281571d6e130c4a884b70aa21a0438b857b11ab23542ef8e590be5235646b8e5f11a9221613e8f1f0aae154447f888502863282442c4b70bb625644388861098a1adc38e895b110a397c440495b8b06247a4acc4b70d021c3437586b7096e21844ad8959106e16447404935897a24d213ec27d127b2f7c43682dd0e7701dc03c83571e45178642b85bb8566206a2bdc2dd17bd09f60ab81430bb63c7c774827d0af612cc340870d0e0a1c5c35b86db122216ec77489030bb61c3435b843b16fa23b22ddc93d12462e044a5427d82ae3af47968911122609f4481858f1dd2176c78186810e2e10ec45b82cf0bbe17842fa890f067e154c308427d85ba24444898ee90bb63c0c38286db0e1a1adc37d86a70bde196c34086eb0286163c797843b19c60ebc2dd873b1156243c13e82b30aa6206a39dc73b09e214341b08e3d1d8116ee29d85570bc616dc20b83e307ce0d840bd8179178e11540a080cd0f3d09f62c185bb082e0f9c024827c9d7b055c75e8f2c9e5f055c4814f2d9e3e23e26a7c6eb0dd21b745bc85f30bf2170c6a7489b897212dc44d4f2b8b1e177c2f94f298d021c5c2f94f27896e1c52790c4ab1e1710341e14d958986358a6c1c0cd1b1d341e42a88ab120d24b60e78f0a9157360c2c984eb1a9d12ce49684b287ab10ec1b1841f07aa37a41d886a51156341a490c43b076212041eac363083e11441ea869d0d5121de21d8b7a896712cc25c84af124112ce49184b31279218621d8d948af721dc2bd857d10c121de499858910ed13c62788b4890db2f845a445538aa63724790486b90d615dc2be886c86f714d42998bd506f632c2792c2b31a4d09de15982768c2318440f9895585c60ca24a1c94312a900a60a9814f02ae13c45e1802916913c8e195832d05c639f2790c1e316913c5e78983289cfb3c5c5a44ce9814a301a03dc06f00f639f421a83e284c733a403c826316913c7e21f8dd11a962d22455c4c511553c760a18bde9e3714d4298820f0b4123ce16b80e305e100a62688028908f211c4794f198762125278bc07904d53c56789832a96933c4c00c815317b92bae78a8b4909b62baa78ac4d709aa2b9a5a6cae9168e13645a64f1385c60b9400c4f119e220c34188880a9e231e3c18587749e1f05fc0c1809703893a3e74783e89e1b0fa404d84349e133c2445b4f0b853609aa784c30d0f3d352e17184f10ba921ce1d88d4a90e321c44ad857d10e521c62bb858310e13c1e5f0855703e53aee1278eba9e0315442f2484d8afa15dc42648f390ba16244794b818b1e0ec45c08f010abe093c19f85c7065a050c5be4f05881210d2781c5770afa21e276cc43f0912117a24ac4af0e0a1abc38586e1098a126424a81430b8e17142b28c47049e3b6224dc14309353c062c7855f0b8617d26cec5db0df61c2c5f4865705da09ec0248d9c9dff123477ec5550bc93bee29d85e49df315245df4ef789023b02777c5570bc9254648f858310b9250e4a18eef12a13bd625b84af12853bce00c82e31bf93bbe2628e5e9dcb10fc772487d9dde160c2bf887c9de30a346094eef92d2161c4424eed867221720b8c1b302e13bae19c885a9dd30ce442b4ee7807a04fa772c48908e93b8e27a85d49dc3026402a4bdd865e2f741954edf9dbe23b425989029dbf) (q (ReplayFast.packedGroup 6 0x3b7e5e180189d9300640a98f149d8b0b746044ebf8dde393e0d0888486f70dec7274ebd83e63aee0e68c0896bb2d7459d4c0581ba301275bc1af06553a8e42984b710ad3a6625b84b911d12d765ae85f116c125060aa89409cff11142ea42c581020b1273ec29b054215c2308c0710c210b1603a82c484df073c1374e6383a207ca4c6c98d0236042c4ce4e61834a02ec0834e3d802e07ca71dc2a504e109562ae82549c6f038c2318e1f8ba60bc2704ce4b1711375e0808c09060a0aa410c4dd3866a316a6e8c2d50ba9325e0898c969b9722d426288b69b930e0c4f34bc38892055479084a5094e0f0c0aa8bc282a3133c0a884a69b8b357c2ea4da39b06175269fcd3f1015368618380bf0ba93676039807106a936666c18b8901ae0bc26c7c0d70031360e16c82db0031357e16f8d5e9aff119c2ea4d5f85c200626a7c407085d34fe1a088129a670aac10c42b1852e0ac2692c0231bad341e25c8d0692b7256c7874d07883e1382679c8bd0b2622ea671c44705c2175265fc101173211ea65bc05307cd328608083089863176c6794c1b91b20d0445949cd820a11f24dbc9cd046a08c411589b697033c444014b7d8182030c2ea4b49816e02e42ea4aa180ea01fc0e24a9d837639fa4b9c5d91e4d256e0d1817e92b3068c0d4818092a3133c25348d5883e23524a1c9731a4d250622484a690ef13bc130857110ee055c70f832d055a06bc65b487790ee13bc130893d8ae215d420783c091ab0d8c2408b5890ef13bc130857100a62a6c15081ed03ce0b2c03780a30032054c0c0487386ce22aa438caa1132e0e2c54e486188f232fc23a485d80e601c41ab485189ce157a3aac03b04991d3614f83568e771b2473146bb86ce2502351c53f1239012629e858d0091098e2c78f2b18361582024c5870bae3a6449e86eb0d92366200ac049002a098c48645c99b461ba2131c26300922442131c6a30b92098c02485f90d763b7c76c83610af2175c38586cd1ac11aee2eb85f90af212cc38586cd1c6e248c1b28d60899701b435d84ca8b93012442b804912261a8c13184e70af201242e4843f09123b646e8846106c2036446a817b1de625842f2853b1b6e1b1c36486db0dd6157c2db83af082e0f9a2e4c90311f212c42e4473789121792351c26300922ff45fd86a31226240c5fd87370bae152474c46a391f21e7c2f68903122610ec3514737896223e2351c5790a920d9c2428da08ccf381c6cc465b861e206a2fccee9112117262eb89131122152475f44e9890221da24bc54d0066211c6e943d58912345a03dcd3f0bed012600a807b123201ec0248263002a245c4778873120902be24685e480f70054024807b015e0f5425785d70e76131424b86810d8223d478c86a3083e23fc26e8bf3090e1e9224bc07b015e125644c833910bd0f56131807b12150b362118d588093005402489190092005443e826307aa245c4828755112613142c784af0bb6235c34082cd0e2e23ec72f843f0912345c06c8ef312290f56024801504c62ff45fd83d4859b13142ec86810bf21c5c16643d5914e0b5c48287a111f61314241842509ba0f543604049802a21f4131807b121602bc24b8bf3095e175c44c891f10be240419c84e70bf217bc38584950aba196c36683af04f63584024836107d1125e0578263002a21f403d890b095e175c3d38899123e217c19c870b0df61b343538d6106c23b646c18900815f2fec5fe826300f6242c26287a71202120c16b83671e3a214203dc01510fa098c03d8bfd091a2fcc24b87210e9a1314257848d17fa175c43e816712a21cdc44b83390bde1c1438586670d5e1b3443081431df613fc2e185c909d2311c17680af1b391cde26285d709ce163c2fc83391df624f43748d4f16f20b747958886892f175c42a8909111e23dc19c84b71df63a6203dc01510fa098c03d885510ba13142c7873710e101ee03d85d7002a21f41318497095e131439089511286225c3d28339019a34924a1c01504c621f403d8497095e1314390894312a117e626284af0d021c1438b86af0db617e44308561067e3aea4a8c87d12a2225c47f83391db20d8477c49518b1e21c6789895a892f24242c7849710e223da24bced906c215244ac8a5f1b6d01ee00a887d04c62fec3a6801510fa2fec1318951095e13145a4807b0f4a120c43b407b802a21f45fd826312a213145a484af0bae163c03d86810e0a1c5c35784970bf101ee131801510fa2fec4a884c505ae163c6a7807b1df624f627385b904ea38ec490407b8b1e098c00a887d17f625442628b49087612bc16b847f127a050c03d4b4985ae23fc2c7895b9a9e25662a48e6092a3242447b89438b1e21c249ec93d065e22b4063824f0872357c49048d5887e374446a487d90fa15dc2be857910fd25062a48e088d7f1afc26f493f891e118249ec17f1e1e01f40d08bea9243139c2b048d78672216246acf13115b35fc5ee48ab977a36da453c4b7095e24fa3a6c85d0e9a214a450ca5f0b7921de2128dc48e9b12dc42a8859087615243a64871884a1524436cdaf1cc521ae187878890d300b4618407b80f62dea428c37b10ed1a8e25b86a3112e0d9c7768ef68d4712dc3518921096e2144240836706723b02432c68d0759211e367869107591d362408ec88e773a8c43246f388ee11e420884d08d67) (ReplayFast.packedGroup 6 0x281c2508e8b02ca15b45f743ef882206bc6ab83ef1fb311a45054fd78ab609c21f7c08500420fbc023806d0c76044426d81b69f533f547e985131f513f563228bcb05f203da7e9c29705f208127e8c2211729354e2938d5317313f3e013809f01053f3618b8fcb82ce0572145c18d0516183a7e4c0450522184a7e3c3a5141d3f161cb8a029f7f0e3c505470385120a3c4ff870313f93ece5e982ad142100ae0158fad839a006215ec02507de011c048837f070e3f045018a0b141a330c4ff8f671f66183c31b865d17ae3efc21282bf057a088c13989fb0a163eb27d9c18b1f653f0e18089fa9f83011c1c48a0f198627fc7b38fb913f202441f88025031e183c7e04f67850a0a1c144828d13fa27ec50881d504863d9a7e0cfb913f213640c78389141e024431b8bd71f7f04240db4fbd8262282a7ddc1cd047608625e9c3fd17a628327dcc38b070e25dc5d88a0a9f6f0a8c7dac071059527ae02289ea9f6711ac4fa4fb1808a011c4fe8a070806355a7d7cd51052e145c1ff858b03fa0ddc63780a1141e14dc3ac838d0076282c5d8813113f227d4047818b05f21c226a8c227044a283c4bb8bd119bf31bc5044bd184460e24507838b12ee092414b8517070e00fc505813113ea0be46e78bd104092f9601380a117692f4e1f88c81141119fe1ee8a02856306bc01385130046104433f8bd3010a024c0478d57141227e44fe82b1140e37c40c18cde8cff16ac2898227051219fc4fb819117c919fe6a889fd13d2192433f85950ab6157450384a117a9354620881af004e355c04e89f903162f9623989f497a716ac289822705120aec0228043001227f44fb8bd304060c9c15282730c9209b433f855b0b290aee14480230e1e185c15d81c903961af413989fd0b2a35445f2855b06462f7263bc9f51aba31da6f3c1b1031606244fa89f7030a379a7d6c23b19193eae7d5846b14160e1c1c78a09171e25da7d5cfa712ee04c45058387071a28247d4cc6f141d3e9e1c78fa588d6282a1adc51706b60ffc1bc4fa388e63e862f88a0c9f3f3e7c4ef838b16b13e7e1bf838513d931360738c02950b3e7419a8888931f22e41a088dc909311942ea47d38fa626c40898a848fa704944c747cf916e0d0446d4787811231323c0cd5f06091da63b487810fa603343e747818192032c42447698f0e1da406787809f3b0ce4199884e95772aec3cb4a81823e044c5404f9b865e069c1944f999b9a1dd26fcc5d10ad237e23e5c4b709761f2a6e6c81b03661f226a3c0c102b9295e52b8dcd1a8d3e5e1ca8b62859b12e41664a6788461382229c43b0196114a4c1c98314cd3e562e88530996308441264a63996215ca4d2c9a514c53e4e22e83709f23084429a8f618ba20c0a76ec4ab1ec212923fbc4bb096e1fda697c3eb07ce0d841d78d2e9da73b4c76e4f8f9f1e097478b4f8f8032056c78a464389de09841728cf50c860cbc207815b078137b62a48dec9f1b0cf425d86809f17130c68543e187c2015a7c4c4e519f922ae2bc88aa9ce739cc4424639812618e2622cd35188a35da7c3c4f30ae11ece130826703e90bfe29c87b305fe17523d9c2a90f6537fe2558dff09493e160ed826a9f0709741974f81872e2cb27bfc36b08bd3c7678e80189efb15fc11788a191421412711c3bf1c453ade0d48eb69ef711141e04f79820211e27bbc34105a60c6a7bac10102793dce05a80b9094d3dc629e84378b22177421b4f6f852a0812563c04500862b1a55ac8df068222ea539c2a704e128ce2ec84bf0d01288e511816d02d228ca511ca2302de2ad2531ca631409299e5058a6702d629ca531ca6f02d6298a7b6c2ad0b413dae087811f024626727b4c2251e5d3d9e29282189ecb12440af4f63875e12927b0c1a902b9373608c81b114ae3732608c0450086287231cc28d1822373a078c18b0c7203c27afc287057d2e461858890969b06b45c84aeb95d62d327aec1d50546085a7adc0b318c2041a787cf0f033e05fa7acc09d03893d5e038803a9eab002c008870e9ea710041fa84dc9ea30aac10e4f4f820204fa7a6c20f01053c866c1801901a60bc275dc2d51d76375a36bc5cf1e42129a2fbc6d70bed3d2e2c7873b1aed37b621083650b6e297c6f64f499a820bd46b2471b867e07f418146d98db21c6a7a3c19b068a304a6b2cd651c81304e04983f31825399627386cd09fd157e732855e9e8b06cc19b8d589e872fd42284f4199ba101423a4f3f833a029461c4f3d84763cee0e682169903028401381af19013ce6151808283bb09b413481dd0add379e05d8de69e6f15ac7154f3589de15c2436c4250afe21b2799c4f319e9386e25c8e1a977b2ef46f64d658e2e1b246b24d338a5e34ca798cc0303ed35062ee8d409b9f0a346e74eb180a60fa2428c57910a124862bc89209d4b3ac47524e798ad639e26dbc5791b6d339e25c8ce68cc700843314cd9831a336231fc2890c7d1a1e0108686987f145c6bc8c3f04093cbe3228609006a0014101497b808625ea796c12b1cc13b2e2eb8eca9e57137469e85f69e4f13145ff4dc99882277c6e489f09e47040c55b4d878206361a78fc103060d3c766af8e4a9e33174c1824f0786d61432760c4b11d813c0e2e883049df306bc1aa4ef79a0206840d381809deb02e40c14e4780e6391a776c19d02c93ba60c080b501d1)))) (q (q (ReplayFast.packedGroup 6 0x1e2032c31512ee01c40328079821200ea032c34d14120c544bb820513f213641f9808d000627ec011818700ca27d40d581a5140227dc14a8043184901961a68a0907e60c544bb820513f2023403c8a05000627ec7ee81a714020a5417e80650a1e2edc5038047186d3f7600189fb062a25dc7ee82891d153f764fb8043015a0d3450483f3011a000c4fd818705f2198a18ac34d1412023403c8a05000627ec03f83a10746282c5078b9908d2143c291846d141a28444fa8f3d1fca0a5c541897b1402069c4fb4065800627ec1a68a09011a01940c3829505fa0c543844065869a2824046800313f6010c03289f7034a069c4fa8a831401041623689f4811b0234048810480f30d3450480791eaf0e2c4bb407980f227d47ee81311ead3f761a68a091fab0e1c5054079869a282403c89f901220fc47ea8a01034e27dc7ee810f12f53f7600189fb051227fc1a68a0907163eda7eac34d141201e44fc83f101220e2c4bb800313f601c414a8a830a2a2e945074079869a28241f8800313f601e40ce81a112ee27dc500808d0dfd3ede5d389769e7b10041fe8a111b7b37dc5024d3393fe359c4fe461b83b609c21a6c07f00e210d20ebc08f011604164fc820512ed00c611e8bee8007000c01880fd847625da03bc28d1fb900c60018fe30062000c03e83a50722282c502859d0a5e2844236807713e900c60018211006225dc11e8a0f07460e4450480b197362812018c23b000701f479d81051e7a27d403e89770062000c50583a5071e283c6de8a04806b044c4bb403193f2068450081a3141a00c4699838c806327e40d08a01033a27dc01881d703aa27f419883191025000e0018a11039a34ca001c977021a02240c38c2d1fc200d400080030cc60a3414980b113fe0d344fe4035821a00c47f08089030e03f401a80070c3503f67f2801f0062061c0448fe116ea303c4fb8299034e2802018c2211f6e27d47ea80fd00613f56110807102123f5461589769fab3f547dbc221062a25dc08980308c4b08c44ff431584423cf2018c07d1fce283c6bd8fe7141e1494508803113ea06ac0d6831480633f9c50785251422149c50283ff12ee3f7c5028a110a1e061c17980f70c4a1a2c1bc80310016003c331828d052627fc7db89fc9fcf08d44bb4d3380fa08642928d33140a283c6e18f3d80e200f207ec07d18c203f479e4fe5823e27e40cf811313e93f564fa819f023e27e2616c3ff08022814336c469141901de11080770342069c0d789f913ee28347ea8043021a327c4bb40778442280414c8077040a090c11f89f9141e27fc08785ab011e0bdc15f8661186a30b44fb85f10cd901de4bb8113140201dc4fc81a31f4101de03b8fe3847a283a7eac1a7035e27dc50680431faa327e2008243047e283c4ff828d0b56023c64f861e9fab06bc5068401034e27dc4bb80891faa25ea7f0c2f31fbf01f479d40ef85ee2802058c077141e25dc03e81cd01de36f450283851406142c798407780ee28444bb80b1187b0e44502466d8352283203bc977011201dc4fb81a9062b3e8450040b181de0bcc4bb8089039a061c6998221187a19b418a407794023f5403b8a0507fe02c203bc1cd14023f5405883f500ee28227eec5ab057d01de03b80ef173604e600c8d5f0a5a392a077c1b101de280409c82f70f1d02c60588043030e0bdc3314fd585260a6414689fd140227fc1a6c239069a359a7e9c23913fd370e1c88976991f028c6474d538486354a6aac24319570e245074c8985ee27d25d7c2210cd7027401e438d8be22842102ccab00f3027403c8baf141501e66aa8a0f00f20e7c50440799aaa283c03c838d140901e67e98c89025a27d46e1810908fe08844fd8205173627f4287866b13d23f544ff818700f21bc27e9cdc3044227ec6aa8a0f004e28442898bb114163224084812d13ea0be47e9839f071a19145048a0517962e6c29985cf0ba203d40558dfc9fb709144ff4e8b974e27fa6e1cd55141e04dc505839f172a2822335c1cb051235545078227021204b44fa82f90402191433583149957027411d803c97db32ac07b4205882602740138db1054e28040418c8f052a068c0ce89f5141a0bf40568e270c46307c5f689ff0446081428785a297db091413f8bec9aab02745d2442b942216b41fa80930a1e0a147d189f50042065c54189fb054614b44fe8d7d0d7a16542ae85f1140e28346aa846908552a0e0cb802105fa00243098c4b18a200341034009800e00245414d4f85522eb65e889fa8f0701140e58dc30cab0884112803d12ed10ae08a8a110a1e0114142807308e612844fa89f70042064415889ff0856353c7858a090ab616b404987828857143c25089f7056227fc5058045050a01cc1e4842b175a2822158c285053a0a7c4fd8a0103960bf4158442b832200842d680930856121c4bd42b1840e188432a4115942201cc1fa840114122eb450640798a1e27ec0e58a0b13ea045450082ad0332283403c85cf08de14e203cc9f5033228340c889f700d2143c0e58a0b022a280414f89ff055a2844040807908f22ee400c80c10e0e283c15883a512ed04561428073032e0bf41038645179603dc08a8109007625da724c18b031a27d41808a00995b03042ea8017055214ac10f8c87195a39225f7c391141d0fbe0168327093e10440d78d5707de) (q (ReplayFast.packedGroup 6 0x27fc7e7808e848b02f405f8089006227ec6bd8a0f0a3a168a11fc5a5141102260448221006227ec03a803d011f08a44bb4089806227ec044823f13fa072c1f68023017627dc02180bf01fa023c50284110816104c50684ad140e28440ca84930aba1864387835f0d2e144c41b82990aae283a047c3b5011208fc4fe83ed00ea064c500803113f602ec4fb80fd080a308c2038a051422283428b819513d5022601889fb017602fc001808d17c628245088405080e100c50284ad0c5a023c4bb808913f209547df408f93ee02345048403140e101c5068493080a28440478c6f0a6d023e10289f9011e27fc4fd808d141210145028517048a20d211fc0bb13ee08fc0ca8189141a27e42088407140a0ee67dc8a08847f08fc2058403140a0ed6504807507160e1c4bb8fbd007508fe05d89f7008603f41f6803113f6008c0368c2f0c321a5c11f80ab002e281c1af8271062e1e2c50684111f5628121afca0714220fb402180fd0046186434b86170d7a156c6868299092628342088407140a282428b835f0b2a10841da429987da0ee41db835d07920dbc501423f87da02ac00b8413082a103c5028a0d140e124c3c5835f047d064e01889fb004602ec4fb8043017a03f40558017067e064c14c8be3186630bc2b383ed082610542078619140a2834503869709261e2c1af831917de0ee22b3cc33185e0a645f180bb13ee0cfc01889fb017e02f400b8d330a1e331c28e8a05141e35ec2b3819301fa02ac0e5831913d627a40a583f70c8212445038c43078e156c12b4d7b8006089c11689ff1f9e25da699c5a30531159e4fe85670ad315a42ea4c9b9d161752619c29917c602ec4fb8193006227ec0118043017e02f407e806d1936283461983f1195b11cc5024c33817a02fc14c80bb13ee064c02180fd006227ec0118be300da004c00183ed0106326c5068645067e005c5048c83014227fc4bb8225186628141fb8a070b46143c4f489fd0ad6159a64dc3fd140a30ce6638c8697c7004c0018085011a020c2048a088533004c0018a1117c60214046829901052fbe2ad856713f92f8e50880bb13ee064c01889fb0046010c07e86070c2e184c60f86851f46281428b8379002230ca316cd5104523edc4ff4607817a02ec20083ff141a2f6c5024567865609c2180c6170cfa326a14cca09080e3e82148cd551ead00c608180bf017a005c10f8031140a0a1e29685d4806302fc05e8017043e085c05d89f701fa00c2125c38b141108fe1dc83171fad00c66d0823f006225da11fca1107fe00941bb822100860814125824313f227fc5078189011e185c2ff807681fb0a140098003050e08fc50880170c5a03f410f8597010614945078291140a0e24149ca090142370a07ec23f142218b417080fd0a56392a07ec291140a18b41428017043203f46bd8bee847f0a4450282870c5a0a1400b858b051a27fc1498cdb043208fc1208bef12ed0a4e14c8a01050a000c149835685230a1c3168291140e159c5088299060228022b3c0170c0e159c6714301850a004c0018291140e102c041885d0522281c149c287052627f42b68ce2852318b45f182e1052228041808e0b195a2844149828d1a6532b62238cad01890a46170828705320a4450889fd0ad2392a642c01301423212705c62d17f20ebc7058a110a5e321a705c287002e162c1498d0d13fa09840fc4be3875e0a1c3168285002e087c3038cda850f18b41438a1105260a344fe89ff04fe2f8a143c2870812104c20a840f141228142d2ca0d140e0e2c7e08976850f18b414280170006169413889fd050e27fc7e789770b3e14942978c3d141d169614280130c5a3c4c22385a51b4314ac2ea462d850a27ec14b8a110c5a16844fd828f13fa368400982971422005c2b48e4c9b4327ec001829514020a3c68089fc8c5b27ec14789fd052a280414b8a11050a005c001862d06b209c417085691b4118b614b8a11081e281c2098a0506be10545068013051e27f414489ff052a280403580ab062e3c4c19389f709261e2c31686970772156c7054703852e284400184090e053a2e20785671ae9381601080231f8627d263ec3f507fe28243788a04981b0e2c5024a5d87160e8c1d08a05141e282c52e884897cb008c022808d04520bd463e8c511ae23f24506819713ea11ac5c3c3a114150fbe209800305423f3a18ac2a118b109560978b868497092c11f8536835b0a4c12a41a9880e028421a40658822009c0018d8508d2282c03289fb0a4e283c1cf8a0901423d345ca418780060a1414681ac80cb104423989f508de3614287820513f2009c00180651412061c0468315141e147c291870714220a5c4bd8a83035227dc5008221064a00f46e28c0c862b061c0328a09082208144fc8003015a06a41428289035b3f3c4ff41a99b0a143c23989f5031603dc500808d13d625ec4fe83ef13ed061e0328a09040a27e423989f503163614287806b07ea28446fb8a0f015a0be45f640f785fa38147b740ad844e3a2a032c20513f2104423989f5031636142878027000602840328a1117ca280417e808301ee0a9c31189fd00f3307c3064065840a27e44fa818b1fa23ea2001c187000627ec1a68a09011a0c544bb820513f2019450681ad035e06a44fa8a0113ee02b414a82fd008601e4331841901e101e618a897700e2) (ReplayFast.packedGroup 6 0x10240888a0e860300d41488a0480db004400b806d141e0c040eb89ff0482318c1708304860300444fa8a0100da283c2928a11010e00d450283ff0527064407e80430156312a12ac01113ea010c0c880fd00420c02036ca01028600d450280110026000c29d80ef055601b41f683f102230a4c041406d802200d40a1853b01de0aac5f189f50322010c01080fd015601b45e5808701f103be7ca85310b9e031201ac03501de021c50040ef822209544fd80ef041e14b401a82f30026005c0018e4d06b108ce00882f913e903be01a801113ea03bc07a40f3853e0a944ff89fd03ae08944f540ef81e625dc0778111006a0bcc00889f50042005c297852718c63d7410b8a11141e27fc4fe82a90b56075c1198a01032e35f42ff8f5e81e703cc12a8331847627ea12ac01113ea0be401a40f3806a0bcc00889f5002e00f4039821701e903be01a801113ea095407780f312ee0fb400980030662020c1568114866302840328a0907e6283212ac0f312ee08144fc8011021e27d2079c01113ea095408980f284ab0fb4088803505e6005c001825500e60cc45078233045a27fc63c89fa8663149c143c22913f509561108003042e27ec1168225141e27fc2918c7d142103ce03080690222143c00889f501fa02ac0798bcb1e5e27ec29785271422283c6168254848b28046ab89fc832b00444fa801300060652088c1111731065665980a7140231e417e89fa822300d4179801113ea005c040821f01eb0be44fd403581ea1044506801113ea0fb40cc84051412023405580fd0816281c0238663021201d401d803481eb00444fa80fd00062e642878111141203d44bb8205190a02844fc803d0076062c110820f02122fb44fd40f5832a27fc2238b99002227d405580f508d228340cc80f91796044c0eb850f002227d407e8f6913f60a1c29780c1142227dc200897a81eb06544ff81d71732143c223801101fa282c23b8d5d01ea2f2c7b489fb0a4e3f1a0cac1111412004c0018195014e1bc418a8114822300444fa8245141a11a45058111074225da088c20500ca04444fc42bb941a11a45c34245811a2e642878447002227d407e80ab03320fcc6258043001227dc4fd80c1050d03d600889f5015611a46ae80f4832b00444fa80ab032a0a7414f829b13f628044fe8b990a1e0adc10dc6210c19065600889f501fa02ac009800301061bc47e78085014628244bb89f9021a062c331804313ee030406183a30e0e283a043c011191100c6315867d1989004607e80ab017602f405f89f7008600c40ca801114220a8415682a7055627fc50089fd13f6075c18c8023010e28142398a0d1936281c3c583f91851021e018801114220a844ff82ab13f6088c1568a01054e27f465c80310022284415589fb004602ec4fb82ad14020a9c4fe831903960a844ff81d7032a020402180fd015619046288c430c4e184c12b814b07ee156c0434011806200444ff829f05360a7450089fd13f6086c32082450a1e0bd4306424584361904018801113fe0a744fd829f14020a6c4fe8245140a0bd437e4245806202041be421b817627dc018801113fe0a7c500829b13fa0c6414e89fb0396065404080fd0156310c31382570296156c2ae808789220f1c5034011817e02f400b801113f6021c5028245050e040c10d4245810e281400889fb006202041078b98810f00444fd808712ee08bc00f80bb13ee075c0ca804301fa0ffc30b85ff048a075c03b8fe2848b02ec4fb8031002227ec1548a01054627f418c808712ee02f411783311025021e05d89f7006200444fd82a914020a8c4fe8319017a0cc40398cbb0476204a008c03100e619540eb81950062020405d89f7008603f41228a0d080200444bb8299140a32bc0eb89eb13fa0a940438a0085332f447d78a088023065401180bb13ee010c07e86130d0a185c60f8299140a145c0088dbe853300c404080bf017a1c1c507846d04ab0e945054245848a0ffc65642458046075c0ca8031017627dc02180fd0c2e307c1228a01032a02ec4fb804308e6281428b8086848b0a944fe81cb1b7e32b20cac031010201cc05d89f7032a062450689f9040a25dc2398a050716064e21a8a08806302ec4fb8299140a00c40ca808988e62832018c01300060224041825513f2356c1da8a11191e27fc2d683f5048a02140c98a01006227ec05d89f70086147415d4255876a284430382548a3b0a645028089195d095605d89f70312022414c8a05195e00c44fd8023017627dc02180fd0026000c0448083010a01b46178255140e09140c98a01017e02f4055870913d60bcc4fe8359062e052c24883c7095b15b42ea4299876a28441228013000602240418085006227ec05d89f7008603f428b83ff053227e40c486890e1e0046008837884ab0ed450883fb0026000c0448083010a064c500803113f6008c05d89f7008602f407e80ab04aa28140818bdb06b2283418b819518521e2a12ac3b5142200c44fd851704a90ed60018193140202ec05f80bd076a17540818df8876b02242d04255848a004c0018089010602140c98a01006227ec05d89f701fa02ac1fb82551f5628321afc9f905333ee46ad42558046010c0ca870900da0bcc6178359062e1e2a122c089006227ec05f80bd1af6283c1228707140909160018089006227ec1228a111aa2))) (q (ReplayFast.packedGroup 6 0x168a055ca0b18de25dc1c78dbc810f102403cc0a70869017e4bb8c3d12ee075c4ff82a114220a7c5008fa313ea075c4ff829d13f608b41508a110a260a7c500805f022603da035c6f107462822034c16513ed01860538314802725dc009803593f600c6008802a80270184034806b1929004601a8a05006227dc00883fd07ee28346f88a06802300c44fb801113ea03f405580130006021c506807901e628440888415010603bc5048d5b192602844fc89ff12ee04346f240ef80f2021c50680f314220444077801113ea03f4055819513f2062c12a40f3810e283403c80ef006227dc01a8a05002227d407e80ab0026000c0a589ff192628240798221037e27e40c5838b12ee3f3c04f840d1856281c08480470c9d06fe03c8087141a004c01889f7029627fc6498a09032b00d47dc8a0481e701e40438a0d002600c44fb814b13fe324c5048035140a03cc4fd851701de00444fa80fd00da062c7dc89f8829700d450280f313f6145c0438a0d00f203bc00889f501fa004c6a8806d0316052c4fc40f9849625da03cc0f313f600d4502801113ea03f40df80790436284428b8a8314020a7c15289ff13fa35446a789e9141219243458d7906b6281c5c68a0280f3020407989fb010e283401a8a05002227d4055805f011a075c50489ff032a0a8414d80f9142227f4311851700f1086e07989fb002227d407e80ab055a0a9c50089fd032e0bf463f41bf81e627ec0438a0d006227dc00889f501fa02ac2508a07008e06fc10d8a11055a28040cb8c72843706fc01889f7010e28342508a07092203cc4fd8035140a00444fa80fd0a2e2a0c3418a010aba0a944fe41bf8102021c506801113ea02ac02f808d03ae28244ff819505420a6c07c8a1113fa187434981be829733741dc40f381e60a8c4fe804501fa0a744ff81d7002227d41548a01032e02ac0a5825513f106fe01889f7006a281424884a10e02281a0a5c20512ee03cc14e89ff03ae00444fa82a91402065c15189fd008a01cc0438a0d006227dc01a8a0501fa02ac3278109037e0e2c0aa8b93141103ce079814b12ee00c44fb80c3006a281400980171aaa085c10c8dc50a4232aa0a5c035140a0e2c079c087141a03bc00889f50026000c5048cdd080e27e4041818b014225dc0868087141a00c44fb8035140a00444fa80fd0156193c0238385140e280c2508b8c81df004c0018085011a020c2038a08810f03cc4fd80ef05e6021c0eb8fd2810f00c44fb808701de0bcc00b80f313f60aa410f8c5d13fa01142878217002227d40cc8035140a008407e80ab0026193c30c82910d1628242fe8a07021e3cfc4fc40ef81e627ec04382a9002227d40cc803113ee030c06080fd015603bc6258045008e27f45038327095a38c2077c035140a005c0eb8be301de27fc10d8a10810f03cc4fd8035140a004c00b80031402021c0a58085011a075c50489ff062a0a7450880ef043714442878a0f048208620a5ca01015600444fa80871c4e30d407989fb0332008407e8c4b1f9227f41518111071903ce11980f313fe00d4502814b1422145c10d801113ea066407e80ab01de0024625421b802227d4055829b053e27f450082fd0436389a0a5c0f313fe00444fa8199006227dc07e80ab00060a845f181110c9e312c0a5810905e60bf44fc8a0101460d3c0a981bc822300c44fb8017008a011c4fe8111140d052e07989ff05422f8c00889f5033203f4055825481e700444fa819901fa02ac0eb80f312ee08144fc823f1422052c12ac10f0c9d052e00b8045008e27f4503814b0ad629ca11fc1d7002227d40cc8035140a03f40c8c5171aa201b20a5c03113ee00444fa80ab062e0c9c50082fd1c4e19e41a440f383ae03ca088c40f0ad609c40ad83c681e700444fa80fd03323252036c6891eaa0de2018c03101e6284403689fb002227d40c880fd00060a845f181111f9e32544bb411181e6284401a8a05081e1054204823e806300444fa806d13f60be44ff803100da27ec01a8a05002227d40098003022228040a583ed07e22f4c0418d5b12ee1b9c4fc414b93fe075c008829313e9044601881d700da27ec00889f50dfe00d4502801113ea004c00183ed07e2020c50480a11ab625dc6ed89f88063075c0798a1100da27ec00889f5032200d450280ab00060ab41538a0113fa0bf418c803104aa052c1fe849118ae2832079c06d13f600444fa8191006a281407e851707fe0c0415889ff03ae0a64088897705fa03cc50042b1860200d4502806d13f6145c00889f505360ac44fe4301806a281403689fb0a2e00444fa830105f203ba180c01113ea01b44fd82f9022300d450283ff002227d40c880fd008601b44fd85170156198c3848d5113fe00cc7db40ef806a281400889f50156004c0018085011a020c5048407080628345e68a0680db00d4502801113ea02ac0098017000601b40778085011a075c50489ff053a31e418a8c83043e08642018a11141a0bcc1208a07141e14445e640ef828601b4077801113ea044415182a913fa280417b82548223010c00889f5032203f40a1806d01de02ac00b821f05e6312a077c035140a004400b83ff14220aac088821e80db050c008801700da0aa4077821702230b8422380c481df050c0088035022208f407741118602282403682a9006a281400980030a4a) (q (ReplayFast.packedGroup 6 0x282450883a5010d002e00389770022000c1c78a0b00ca002c17980f113ea041c235812f01e62832078c00b006203d2005c00b1412001c4bb8009006227ec14482250722021c5088385140630fc5038403011d023628b808c80cb03c41fb83fd140e019450640f180162824004803113f60a240038977044a075c0368191011b14540438a1080cb002c5048407000e25dc1c2867f085d00961d18a0e8017001c7ab400993fe0024507808d001627ec2938d8a8017001c4bb822900ca28244ff808d005a002c0038977000603c44fe89e90c82310c012808305420a7c5088a0107ea2f92012c1cb004a27fc04680810816104c5038a1118da06b2078c065141227fc0048a0f000e25dc077ce031f8900964ff80090049019603289fe811f0f74218408d811a01960328434811b281400380f880d7001c04740658012009404082ca804b091c507400b8012283c123800b13f6143c0108a110a2e28140128b9b14110096012805f85360b2a012c08d0042284400589fb0a2e28142878bb7140e0fec0238297000e25dc4fe81cb173236141628a0d04e606b41d086531416187c082402185420b2a005c50f1b150026004850f0042002400185130a2a284450282a110d10026004800712ee00b461e4009800e25dc11a800b142214ec003800300ca00244fd8537004a31ec04189fd00be0a7c02289e9140231440038977074a282c2348c2d1ae22832004c06b00122812056c109020d01ae0038977053a000c035407783b20862032c00712ee00945cc8c3c804b001c4bb800301020e440358a048017001c4bb800300c20a84504800b010500866c589fa8017104c60640099b86001e0568077000e00246438a10800f001c507800914220fbc4ff80270022143c29789fb0512089c032800914220fbc4ff8007141e14bc4fd8227051200840508a090b6a002a004c009000e283c012850f0a2627ec7dd8073007902b65048009172901de5028007195500960128075004100960038a0f004a18940128007141e000c04f8c79015a27ea012c003004a27ec03b89ff013e31e203bc02513f6073410289f901de283403b8a01031a06a450483f5000e283c2d5800914121cd4399863880ef001c50785ab001208144fc82a91902085c5048e491c0a0fd403b40ef800e283c2d58009040a27e401380030802063c2f88a010552020c10b80a11c0a282403bc7350c7100960038a0f030e00944ff85ab0016009c00880658cc2314410181c90031009604f8021807a00267ed8221000e283c013800303ae002450480a1004210140418285004a284411d803b13f604240118513037e019403b8a0d0cc217fc2008c5119c2185a012c20513f2009c0048a090142000c010840501060ab4500818d055627ec15389fd03960a1411080110076042417a8629040218fc4fb864502ce19ec077815c804300245048a05004a00840848b8e804b02840038a0f004e000c28a851113f628441558c588043281401089f5001228240508221000e009c00180f1004a0114023875913fa281c20180831e720a9c29b40f187fa0652012c20513f203c450080250142075c0038a0f0516197403b8f05142103c601280a103ae001c507820513f2009c0018fb1184628442d5828d07fe002c32f865d0d26183c0c78189141a27dc5a684071be212446ab8a070e0227f2010c0210476280410289f9031608840038a0f13f6145407b4021840a27e40c58009141202840eb8221000e283c01380031f6200844fd87030a2a0be47d78fb30e110086001802701423ec4110820513f20aa46408083141a102464f8a1080130024198400f8c722842004c007141e00244fa8389140a11b41cf8a0a8017075c15f4009800e283c00483891409002610289f903160a240118007141e16d40eb82210012002c5058c4907e619b2005c007073e283a004c047140e010c4fb804513fa019c10289f903160a240eb8bb70a1e002454182f318ba2802003c249000e28446de820513f2052c4fa810f040a27e40a589f518de28240468ba713fe3d9c1f8818b0d0e002c6f28c37001e0bcc1bc803d0a1e01cc10e80f480172e9c4ff8f67029627d46378a0907e208144fc818b011a1a1c0038a11057a281c2078045001627f41bc82a70ad6143c2cf4007974e27fc6378a09000e28147ea8a0518de282408889fb1aa203f2003cc6f14120fd45d389ff1ece023410289f9029627d40c58021021e019450684d9043618f431b85ff0c1e373c0228007044627f407889fb05e63d720a5c14b19bd086e0eb81b6837f08144fc818f032b06a4506414b840a27e40a5818f141a11cc50282bd1bce281a0a5c14b198627fa0a5c14b1ece08140468195140a06fc0848065141a0fcc10289f9021206dc31b8f670ea61d4430741bf93f2023423684731416283409183f30e521c946124195870e282c0988bd6829708144fc84d909b63e945064111804e00447d640fd940a2eb410289f9051a0fc4012808d1aaa373c2ff803f026227d40c587310c2d03ce0c789f881df0c5c1a440b193ea065c63b40ab871e02c2043cf0500de021c4fe81cf00220062043c08713fe105c5078f051ab627e40508977081203bc4fd80fd13ea02ac144822f003e075c24680f281fb0be437340f3808a0044001846b020e28341798f3d031e314a077c0730a4a) (ReplayFast.packedGroup 6 0x15bc11fc2a70b4508ce2e485b6845b1644037422789da1752112c0a30389087623c80b310c1086e168833305d901de1828307055201da103ce450d8d08161b08ed884070b5470442019abe3af20ecc4451a15075e240885283931b2c6ec41bf896e12041b3844e835b138c2e18d9f0ae106a600785cf1a2506662ed84b7090603340cc85db096e033433241998b96340a0cbcf610a650656664857483270d9c1b2892a832315e4439418d8a4a3d420c5c7d1066a1f720c3c33d10ad00b60168d8282bf1764695414b93ba0f344ed414794262a7a090c121028e20a20a4c01701cd051e1b1882e825f035c6fd412186ce20ba08ec0b9003104562b086730635044616a8dfc821b02d40af4105898a1afa07ec5430a9220f207cc4f7001d03de09a8b8e81eb005c0fa40f38a96160c2c88e070a8103c621185b681df0b541828103003102c60568211042a00640698f30815b0b5460440ab8156032c06687d881571fe406488a8811f10346b5408d811a296c08d899a811b042c089898a8113022454381131365022608f810f133d021e75384eb0dbd02167cf839713cd01be2bf853d09ca16dc52f84fc80db3dac3e9406b887e3dfa034c2b5174101962458d1680b30cf42c483d880970cf42c4804b09821a7a01ac58d0a8616da018c361075e3ac2012c25105a60d0419a831a80270d84282401184c215d2007c3bf0ae900361f183e901360152005c98d022e049408e40098f1e0d043cb400787be0162002c59b0b46103c2ba4003806a002c0018011052a0a3c50089fd000a27dc0c28d6e800b00244fa82f900060a3c4fe800500de1c0c504828913fe00340038977001627e4086808516ea00745018e0300490036003897700620a1a005c005014627fc00182890069000e001800913ea001c0094003806a001c4bb800913ea044c0358003001a002c002800913ea062c4fc8d5b0332283400389771f720e847ec8a048017002c4ff800913ea001c6928976801b00244fa8005010a001c4bb80450086018c4fe89f71bc6191a005c00913ea0014042800712ee028c4fc818b1929000e00489f5000a021403a800712ee007c5008197001627fc05380a3141227e4086800313f60bf4512822d001e283a001c00b13fe000c11c400b8006001c4bb800d044a002c0e689fa801b0014042800712ee007c00489f51402065c034861318a230d401889fb05fa019400682b680d300140378011008a3a4c4fe406585fa0802005c00500e6001c4bb8221044a085c4fd4003940200140378011001627ec001804513fa075400c400385e600244fa8197000a02140038977003e183c3098637186a019400489f5032e0014042800712ee007c00880031412356c05389f913fe052466c89f71f9a1e1a032c00913ea065c003897705e601942fd89fe80cb0014042800712ee007c00489f5032e184c61a82f30022000c05189f9021a052452e89f705ba3f2c3eb400f801e184c3318c51001a081c1c5850f17322812007c005014e28240038977008a03bc4fe400b801207f41844009800a00240538a09000e25dc1d08a0b08da3032004c009140a11b450589ff006227ec144800712ee08940028085074228246ad800b13f202ac31d81210a1e3cba005c009140a11cc506846d141627fc0038977000a02944fc8121031e135c10d4009800e25dc4ff803113f600247d38a0c80130a240038977044a00141fe8009031e0d7a004c005010a001c4bb806d011a092a002c009000a28240058a05000e25dc00789f503320aea007c0051412002c502800712ee11b45c34009801e27f40028a09001628140168009000601945cc8d5701062804153842a80cb001c4bb801f0012075c01889fb0512002c502840b140e08942088a0d1ae619740028a09082631d4508400f800a2824032800b140a002401889fb0512001c4bb822503ae007c02289eb0a1e321c007400580ca002c502802d001200c44fd8289000e25dc11281d7000610140028083054e27f4034808f13d501a6002800b140a00b4202800301060ab40444005801628142028caf010e281c508800b140a1014001802d000a02246ab89fd0aba00c44fd81cb00ca0024144800712ee089400889e90c82310c3498257062e10c41e483b70922051c0344005810e281c023800b140a1014032802d001200c44fd8289000e25dc11281d7000602b44f58005048902b60058a05011f1014657400580ca002401889fb0512001c4bb822503ae007c00880030e1e1c2400282f305fa303c05689f4811328040cb819b011227d2043c00b140a2edc2878a11010e28040058a0500ca00240eb803113f60a245418fa313e9021e0058a05080a0194016800712ee002401889fb03ae000c6ab89fd176e143c047878314060e6c505846d08d227d40cc8a0c80cb01940798a0880cb03c45068009006227ec14481d7000e25dc1128065010e02c4500800b140a00b41fa8bb5142103ce001800b140a00b40798a1107f6281c08a8c3881e703c45068009006227ec14481d7000e25dc1128065010e02c4500800b140a00b45da40f1801200c44fd828903ae001c4bb822500ca021c0588a0100162814016800307e610041fc8a091422281c1568c38810f0fb40438a0d07e6064a043c00b08d22812032c00b140a001c4bb846d08e6282c50683f30802))))) (q (q (q (ReplayFast.packedGroup 6 0x620cbc29f0542065a3c1c4b9096e2492166c58105991e0619d88928ee33c8c37f473b8fee12fc3fd47358cca300a399c11d0ba91cb616b8bdf17f21ca605a80e6835b0cfc0d6465f86c2091218ec2d71a1e054c32f4145866e0d0479384c5028a0c7438b4725867a3b2a390c0530301165e2cb859901051c3e2cb8c270816336a384c5d719f90f4e36386db12410f3e06d843f0df90f2e0708c02829701cc5d44147828e044c0a583cf07960f4c4bf47079cc23c3a0b6c72102d9112e390844a8e071c8478e40658e420192289c7210a251c063908c0088571c8421542c38e420b0a1dac7210769100639084008acf1c842b342b18e420ac2100c72104010a66390829881631c84058408f8e42023a077c72101dd0476390811c8dff1c846fd46fd8e4237f2097c721025d1bd63908da282231c8408846f18e421e02373c7211f1d1b7e3908dc48d971c8467f46bf8e42393235ec7211e2d1ace3908f408d5b1c84790469f8e423b7a349c7211d911a2e3908a9c8d131c846cc42038e42080a343c7211d211a163908d828d071c846af467f8e423c4a33ec7211e2919ee3908ef28cf31c846d846738e42355a336c72119b919963908ba28cc71c845c446618e422e2a041c7210105110e39084428cbf190467a449b80a63ac40c183af093519762bf8e648cab014c0c146538afe30c20cac7211a26056c1df83270329193e1308ed50021026673e80990591192620a8c168bfb1c840ab85fd1a09191e5db84a480331c8400c46458baa19063908cc88c7f034c31ec721194518e669c8e611b6518de13e80f08c5b097402987211d9200641938ef487ff1c847108d0504ba0ffa315c19d02ee06f2314c7211b1d018639085c904c200442b985d11f3601820a5c14b12f9189e4d0811f15111896089810f1369188611786208c4716142728bbc8c43088c4df461f9502265c30ec10f1355185e17b86f48c270bdc17a8a8e8b4b1694583460d930e173c685460789ca14f427e45fd8ba60ffc133832e8be70984687832d0ba20b740d78b7119e9116e2eb8e6887bb17442e985350d663e521dcc2a5077108ee2468eee82db2d2422d8c0082d336dc6968850827304e40b6816b14e104e600181691471009e01381cd047600f410b80731f7604e41ee452b87063e5a28acb5f16ce0dfc5b543dd839a08ec01e80731f760f7401382170a563c721eec23b007a01cc7dd8027007e073410b83dd0a423c7224ec041008e289a237c49d081a0f02229c34111c5112e2ea83ff889200620a3ca13028e28541e98aaa87bb07347068f2103ed095672d808100f107560ea82551b120ffc3f0425583aa1cb41ff85150fc1075639681d50fc2019421f82b71b1107563f6848d0bca04043f2872d089612dc12a84451bc21f8c0ea847b1aa6149c7a787e9036216442ee810483ab04042178de11e321114223846f035e13442298cb500ea07540e18f2109b509563f6848d0bca04047568479082209541ee85f30ba201322f9cdd11d9a38b43ea42558fda09542bb85510fd62edc277824087bb112c1f987e50bb21a04360871707ba171421d87e3091a04042cf84c3188e17cc70d833f0b16163c3ef8f03130e1faa1eec5d908960fcc34086c11a06031c3f2835b091a040409d81b1013a0f7469187e28bf713dc12f85708b9b044c08589888b97296408d89948b93098414145ab92c2258a250c4a11765085e01e8073042d169617c8a988b3f111423b459597f2300c1a8457981561dc4067878c8acf0d4478988848ac31744299455d80aa0f9a2adc0531d1d15061df8cda82c70c2c459416182c6058473a80c300fe14c65cc847c8a47175c455431d8ce21ac418e85cb16f514762c585198a9221b228ac43f056e01961da80648a27357c00c84f71b7514465cc89cc88a711e478c845306a913a62e885cf0206031226dc10101d604ea250cd85156d114e23c842f9e320aa46f044019abe10021edc3db0fb90d761ae83b28857077c00c4401983a1e021edc3410fb505be51986c10bb20d8c20f848102be13840b783da87ff12043f243fd96f235b21fdc3fb15ba16ac57b43fb8b6a16a457143f98bb2176c44643f78bb2176c40243f38fea12fc75743ef87da15fc1eb43ed9046226418887a687c315dc48b43dd888a38a44a881c287b324642bc891e85870b041618082852f0a5c488421b88ae1ab410d43d791261e84188881c879b11ac6698d388793334c23b43b98ba6186a1dbc34117fd0ed606a8018871b12c422942578bba095a1bec30b10d50de62bf8f7086bf068c0e2435b891a3dd21a7c017178509ee19c827a857b12fc15e434984e62a12198c1291eb50c562078f368603010460841a5834a305217ec09b07c10b462ec85cc84c715dc13142c583aa255213dc58704f50af619d8cf6857712e41eb42b785be3b8a158c56f0aea104c70e42a3812e37aa14cc1a71aad02160428f9f071e0e1c1c089dc810b021414c839b0726279214ccb5307422762042c08516a90a5e3d281b30fd50a4e25c8a6685231314795428f8b2208ca078c58101e10a361b08846851712dc274428586fe0a12143c33d0b061bea142c4e50a7e1462042c08516c509de2c1827684af13ac2c9851a84ab1f9c2bf87ec81e70acc079424b89e613d41384247817a0b9a122c57f0b1e1cec6db42418aea) (q (ReplayFast.packedGroup 6 0x111c05a8b4909c6051c1f2c88500fe3adc298414783de10b402d81c106a2051c01d8249004e01d45cc876b07ca1eb435182848f5b2b9c1c48ae48d47152435143e5956a14fc4c7414783160d442c2842d0fde07041cb8b99176e020403a82c90b3a14ec29688ef050a0f944c781470f5a2b9a296c5d71d2d0e5e1a883970a5a00224abcb99190e2edc04081dc91a7070473081c7183211b416b82ef020e01c401d88d292771a140e3492f83c224aa491c79d098a1e7a473ce6118e20caa469c35100060f6c1cb438593aa0e145a0487f95b616d457348718b22257a147c5dd051d219e320887c90c7253c6c089568b0b16142c185810afe218a2c2c58510fe162449d45858b0a161c43340258e2a0094382483b962e088c599476b8ed61eac41d810f15e60dfc577483b954a0dfc554476b955e2c5457a8a5505f2043c3b5479183ca1e4230ec87f12ba187446943e587ca1eec0a3892e90570d941b389228c3b253c4b48a1711cd14b6438861c849b0bbc0f089ef0a3e14b412643a5905611da1cfc9bf13ed0e661cc8223137d0e661cc839f07360e84595439f93920e4c4e3439993f2272a1cac83b072a0e941cc839f13b926066e48c411baa26021cbc9e113fe0e141cb8b3e93c32ce44e7838b166d1c9e27989ee8007269439383851446000c4f0816b14c127be725801893c329b41c28a6e90770e5441d839b072627ba41dc9e107422d6a415c07f18a9209e413841f084a20aa413c83b0842209a4cecaad15462672500c9cb16620e2c59749df802a099c676439593be28041ca839713e128064f6839d16d527fe4e8837f13a51eae3d687bf08421eaa30ecddf0c3a043c6ee89988f5b107c21287ac937726f41c089ba937f27fc4df839b161927fe1d08393137527f670089fa800b00142b849fb8c8215c24efcb5f16b20e8c4ef49f99f022cc24fbc9c1161e0e5c58949f593ea088c11489ca93eb27041178afc93d727ac4e046278c4e0be417a8a968c4f351458246258c4a189a4f5cb0f070a2c42496c27f125921c608989eb10e1187630e887093d70e5c1c28aa693d310942bd498198822602468c58f0465116616b8bf908b2174446849e786ce3a846dc457b8af616f20c8c5d7032110ce0528432838f071c178445988b2175227ec5d90e161b341b384fd0b8e3642260c42509812796750849c81fb152c07e49db8d961a0c6dd446386d6118a440c5e91101204e40988029317262c4434933896e22da494c929097a12dc499449b9b0237a4063849a913b334444e465d8cba1c2a4ecce57111d27361978f9b02191e562128794913f107c44f419f833e041a4a4cc0b1eba33b2494c92909722522402c80501cd15e62be857710bd02ae2bc80ab0f6d26ce46f8894928f109449742859c6a243201ac58d050a00d2359c0810d65181e4a38ea4853b13b42504197853a065a24ec57f0c0d0d7e052835e8773010c24e432386460ee2260c4bb1e89021e2c9808680b3130402c4105895e04124d5c2351ef9157e2bb855e806b15dc01a49a1888a37fa4cfc2951505265e2c28dec931b15fc7a5498b8672212a4bfc76d067a1e124bec7db067a212a3cbc76d066e1e5a4b1cb4313ae0e1459e492796b22cb42d68b608f530d9c1b287a891cb0b6c31e48d189ea249a009c0131c6d0096337887912c6234401288e49197234425b88ca8f731ee425787be92f7244c25b890092ef111437e496b85aa0844466c307020618f2463c8c7096e23324a8c80306721ffa46fc33311bd252e7758894927324e44464947802a0d2224dc361093523767438898904b237419988928fbb1f7441684b91049251635680170c7918fe31f8bf88ff325143fc84bb1295251625b84bf0ff9249644a833b0fd123160a080b3027d1e063c087e6895310242d041a7834e2dc20acc159118a12a42e98eb6918b056425548c39d6e2212332c66517f116762ce824c8fdb243425b88fa88c7173c23186ca8f071e0c3f6892e914724943f3485b8fd20cf442d489d9a6e0bc244dc89b114612f444e48c19182230c25e88c4919f07843c848c9919e12dc46448c1897212dc460493789863352490c1af035611ea3c8c6850c520bc21a4cf9d069221123b5c76b0f211fde19f8d9e8e771fdc39d89448f9724843e5882c926b054c3498183065e05fc062804f1b3619e2230c4f508c124c62768f0685b30b6406d492b8d0a249e06d82f0924b0cf442c4921897e12dc3e648d789da1afa455c8d711251cce06986ff0e6522a637f85328433073410c48739692039a409c3331025213e439884e9107111c6c348819d86214475348738aee160c44047fb8ff624c425e894690db21b44a584b9125521b625b8934908f211c434486b89da338c434c1e300312186261894090a3130c7b14831907612dc418484f92d615f444142b985723c12231c0d908c5211e2778ce280ef040c03b483d969204f241bc1a7184120d609e866b0275122e245806a905f01d403f81c2905321240158dc6900b2f9c5a447fb896e12e449347f597ce338a0c5c18b066e0cf442747c1926e051c3e047ed897a25120a8c44502a107760ee85728fbf2e5409f47dd896e12f441346df88861b7a3ecc3771f2911862e780db08c11f4e22187d28faf13d42e787d3876a11823c6c37107c51e2e660813e8f0f1a0c18140db81b6) (ReplayFast.packedGroup 6 0xd9c49c49db884a273e2c883529393091420b8d2e8a031aa43668500894304042508ead1ef22edc12049c78a6e30847c849bf92ba26fa0c7ce891119007e2a485ed084a0a2c6d7851909021a3436086eb1ea60eb427085bd003e022c0c78ef086e712341b98ec492bb3bfc246895c937f12341b984fb0202378431b4995884a26324c4c48f1df9254e68583bf048123962fc84951296109411645418a82225a0eec3bd03b914b62eb852c815b02b40068c8c88a31b24352895308a10b7e76388e4842b0b7c10a8c0892db36b4429496b91fe12dc4884963896e13f24b0c4fb03f51ace3598e6e92bf220c00c451184221a0c78f842a880310042884065887e0adc032495584ba25524aec883085514461aa8ef900fe144205cc2d5189a071c05c8307060a1494293852105fd255e16a81e5038e03bc301830692a7171c28049498d063c7a4a3cda7075925161b3836511d124ee27d857f07b124d61aa8f18925f12f447c492b80a63ba46a44241848215ba472c8f7095e23e20accd150b9e056246cc941003114b637d8e710a59234e04083bd03ba0f8e1de840907c519262018e6e84cf15c4133801882b30efc4c38e2302ae056432446bd8d7a1a4a2c3c5870a59233e1118d4091470794356487990f20b94215487f84c20ca235ec2670d7906561df80110c9e173c0ca487984c23ccc2cc8328835b0b5c678826103590ff66a183fd0d8d21d620b898c90e70ebc12785748a47148c7c4891a90c7173c25345978b2e15c242dc00d007d216600689488c6f18dc64e40878bba021a402c37708f51fd607581408fdf03644ed47c1887e345c6c380e488bb040409d44438cfe1a1c221801908ba24d237ac29f059500166c68004809f013c73d463f801a3aea31ecd7f060d18de0068ca68c4700343d9458581a600621e9c3d31aed140e2128f24852716042bf88ee83df003470841eb86d2188a0f0c1e51255049607a89fc804b18dc149400d804a25ac00640db8a9213f2006c8cf0019015638d890e801b049431f812505ae07845fc811d0baa036c0f581ef00aa23944028729047a0cbc2f2856d1f2600320c5c6f510b104960128125031602b406988728317009416a812501b6239410681eb03de039c223818b0fe913064f3891e86e708f42f2419384c227320c5c0e7016623620b7c487098104361568874818b176447d4055919e015202dc421128d01560f081ef004a1c0c27c887f05ae00940f0870300aa18f40ad832f0ada194202ac87f17f2031c16b81eb00b607bc0f089cd021a009443c80c50e06009c11e84e30ada1904495837302060c1419f85e508fe062c2c2816f031616143f7842d10b61c3438587170d561b3402a8e4110c6064c28140558b0a01543e0418b8316228a43fc02503de234c43f48e5804a0b540e3830691a70494469802505aa07ac062887901ce071c10680b911b30c1477c895708f9234e0f788cd86de3b620b7c5d70fde1f9c47d890d02de23ba3f8c42508421fc2461c3c10ae521fe0f087f5003121e616a88cc818b0b5468d80ad020221e410680d3088e031431f8e8290f302b410486410e0521d67418ef9094d1c6e6b2871b1a8121ce104801890e3139428d4241882a090242dc5850fde1a0242cc95d0b0621d21c6c90711fa1e8c1c687e88ff3236c25b88d88f7f1efc2c1858712311efe42f857f10b106a61278143035109ae2228f8a821b2f74086807d04d63e6a2fec157118617f23d6ce61110a06ac195426389ce098a194c3291f360d5a396c72d1312047c535472d823604644d446f58b0e15fc43c43858e5a1bd41c2476b9b6e28d43e1472d966e273c1c78b3a8deb0e6c1c089d082d30ebc0b446e3905e39ba36cce9d0db22ce41c38b368db30e041c98b3e8b9b152429f87c48b9717342e546a381023a32012c8cf004916ae30e84b70b562584438461d92a6394a295c6d91c8114a624088fa8a2b01cc03a85a288d30214124839788d23b5c1cb8b5b070e2d5a234c5150a562d641c48b54872f0e4c1c08b64849b029c1644025928a00920c5c6e31aca216a0a4c37107d5049647282f0822f02d400c4113822e2a5c08989d4822f045c0928994828f2d1c044c9d507162d02012c1eb028e24bc396892f028e00941f281ef1dfa2012012c3e5125e051c0f7887d0316009401d8c3b01ee027c124887306e2138c1f587ef00aa0d440e082850c3a263c43f8aec80ab175c29685490e16064c3668502804b24bc0a481ef028e070435180e7023a0dc40128ee100aa026c37a8397049a2f9a012c1ef0112039c1b8887d08fe062c1a881c107d621cc20b8be70aaa3a3c7b984c308d2009400489630a521cec2a487f88a53070429482850f7625b46d245298bae152438a87be804b21f40c583510a6218944c785490bae1fe4012408981ce0dc40e0842d072e21cc2348be70a3e14a404446a385de071a1f2c68505e1036e0f080da828f07ac0a34089885a0d4404480090f562ce45a5839d13a502261a880890c4a0f94298c531023e043c4ca453194fe044c4d443e5931e15240c98a810be2278a0a3c1470d0a0bc449781c703de07841b880e7017202d4689872707ca255c23e8b9d179e01541f54147925e051c49d8efd03c21a1400c82f1088e02d41f289570439051e0f7842d00b624bc0f0837111a61a1400c82f10e4e))) (q (ReplayFast.packedGroup 6 0x13cc381428b89e63b142928cf4838f12041b38daf0516109434684c3100a0e9a097c0b9003e13ec24785e500ca1562088c2d50382071c18380270c4902e61f783a9015a079416a87271806047414a8365062623e442d80c70172179423f8703022204bc08181c107fa18942a5891287fb15341fe43ef852a0fbc1d443fd93ce1ef2189c0ad0752300c0f2829506ca047442d80c705aa0fbc39384510bca11fc3818111025e040c0e083fd062615344f386250f8d0c4e2a5831288a30794601811d0173007c05c43fd9202084447f43ef803e02b43c8895686cb007c056829507520d940f28c03018e0b543bb882d06ce121422b86a90d9a358441c811d0e4e191406b895686cb007c14a8364817302e40978dd087a7152c2c88eb90dda233c2dc43a9852a007c13e83ed075215341dac2b907570eac189888c87570c44189879a87530d9413e42b786ce36bc15b43779b22171c384431386ce36bc21282b78d1a26ac1d64295852a07860f080ac852b0a5400f84fb07de0fb41bb854d091210fc2f282b708be0d8418983a905ba3b6c33d8bc51e450ea63438e3286ef15241bb4313887e0c4a1bbc37705ba122421f8edb0bca2f143b84377803e204c244843f08be0d84189c2b70e12138c36f4295803e13ec2ac8736846f1e8c188889481e7205c25b881a815b13ec07980ad052907f64f088f88317123c2208d21056e0ed2079c295003e0c4c1e980f309f6062c42b89130f3e23e42dd854b006612141b385050d9e1b44348864d075208dc1bb81fd0d76162c28b890f0a7213cc2c7891081e713ec3df80f31202153415c84b706ce14143678b7f180503ce16a854b057210941fe803308a20acc24b85bd06ce1bac37686e90d92192c3478b7901e613fc11b83ab11fa138c2e181fd06ee0c0c3fb853888a33a8c429896d06ce21921fec54b0f0a1e6c159836711410f4e189801f10360d963ba881710460d761b38daf0a921a343608500862713ec18943098f4e1e143b6897f0a9e10941598308862710fc31b43098976349a147cf991036208c14787c90976399a170ceab10890ae624384810f350a5600f8960851f121c3ba427d90362244188879e83d71db418887d481fb13ec07e41c98efe1ddc108877c821b14ac12b405585ba063c687401f821a01540f5801f0392247c13e8511123909f616e853f0b2617ac1fe8d4d07a5015608681eb003e072428882dd00aa1c6c108891a8393003446e827d112e22444df800d1576088417981c884fb0ccc47088db042315244ca41c983921a543348312803f07ac086800d003e0b746788d0f067e08440c7827d1ca908461088efd0aaa13cc424853484fb00340c78d651249063e0a9842a803f09f419f800d021a23740f58273003e224414a82111dfa155427984890a6614740c7401f801a04342f582210666359446d874311be3bf4244801f031d09f6006810d03d609cc46e827d11220a3c006810d11ba07ac139827d052b0a540068894852b003408688dd0b221464289818e84fb043419987410e86236c110827d11be0a3e1088efd0aaa0c242368f9084fb17ac29e8d430b2235946a086c70d920a545bc86eb1cbe16dc2dc84c9182507ae086800d0692181c24a82dd04fa0cfc0f5800d0bf217ac29e8425051d09f600683490c0e385c4728513127107ae4a582111dfa3ad42798d7e8393139c2c785ed0a92121c212899704fa09142af84c7098a0d720dfc3650459066e00682e101d104360f5810d037e0ae449d845108b615242eb819b11fa258c4e786fb09ca0dfc0e4445b9276244c480891d090613f2228c1eb127604340df85d7091210fc77d845f06c2148a15cc1eb021a06fc4df841b0eaa0ae422d89db0f610ae63db87c70b9a06420dfcefd08fe122449d81bf13ba15242eb865d11fd06fe49d85d70df61b1438686ab120206fc489410d83d6043415c841b0b560b7c222897b0a920b7c0cd88fd11fe1ed4214c4e506f221442af441b891210fc1a5c8830e010ae608682b9137e0b2215cc5e9137e122421f8ed91df60d843b586c716f21b6c15c85e90ed61b1c5bc834b1cbe08b4269879e8697243c3e1842504890ae63dc87c711021f12086c4fb04223bf42aa848905720b7c1f9810d02a211b44e342b98422385c75a834b08da14dc15c8f6d1cda335c3c684b285931ebc3cd410d84223ad418383091bc204342b0426b884a251a0f5c7a90592144c13581eb033715fc1b38549090a3b0422884e5093a1b1c3678b790da61a4436185010bba16441168e411cbe146c20d84290ea61d440cd8295099514062428425096e251a228c90f096e27720f5c913123a139429f8367090a07ac25b84fb08a2140447a86c1121611141df8d0b098633ec3c6426b91fa24042c884e5132e23e4474842513b60de413582de92c708b43dac42511f11ea64df82c90a261d543d487a708b70d9c22d87af896e1e7a3d4c7b10f6e10944ed822d06f212bc3d484c303b21eba3aac90f0f8a17342bf87b50902258a289c4891106144a164c9bf04223bf42aa84f30a6a14cc671884908da166416e83091b3a1d5421582c88a0314046f449db8a7e175c2bf89da83d7175c25e81ea93c70adc3434207840e1272170c2e101663aa24f0c367177d007e1b3801e89fb14fc27e49dd8afe036a13ec57f084a137413e85b69273) (q (ReplayFast.packedGroup 6 0x109411b80fd098613140e38db3020606ea106c5cf00c9070e27687028377079c00c40778fe21ff2032c68300ee0062026c05b003e1e0448683d712320404246806503c223ec21284810e7606ec222859f1ef2013426184cd099e0b746a38715182e04141df82928377007c48283d71232243421281b9891a040414a8149898a2fdc6c040698522348a02dc00503da01a4002805b0202123477f85e502920dcc0e181b90376086c2508f791d5a2edc20880830586013460b820d02f232841918282843710bc49a41c384923d3a0a4ceff1b12123444184db105e32fc0d181c3006e03ac1ad405b885a007c0028919121a23bc02d8149119a078447d84810a2224542c084b901fa130c26289051ac620940cd4149803e24340e082850f0225bc166847f09023bf410a88fa80d30014147895d003e01a4029892b154239bc0a44069921a23ec24087ed03c203b4142876f0f02086c034810485232fd46c0410587c22462034c2850382243448c878104360a4453480690aaa1c3c53a80790b5e29c2034c919122a16442ee8a77020a01a448242918b4e16cc2d88a7714e229d420485550a2a10d2147c43f09123bf41a5428b8aee1a0211bc237103d08061df8edc80cb01946c441fd9e6a225a0cdc4250421056e2a880ae8157160c6c984f0800b02ac10080048157001411d80aa81fb137469e8e5e8157007c4868005091a3bfc6c48efb003e02ac2f488a7096e36d44a7894d0986109421b40ab803e00142468eff1b1207844558d891df6007c48c801f02021094055887d0b06128443d81d7088a3c642ee886f067e0a42055c425003e0d4c2c78529084a040400f8715098632fc23d8bb3122e01d403f840b056100ae2c88614800b007c05583d700560584002855109da17946718e631051001613e80ad096e056c15c80fd07da0014303819b0a9e150c40f419b884a160c0cd4005815a12dc0ad83ed084a03f42c1801f07ae13bc0fe8e7f000a071c2f284c50a7615ec38a82b312a107f600f83d7015a12dc07e85d305ba0d24277815b07da10942c18715098a071c4a98d190a76066e2818197939e207a002c1fd1afe0c1c154800482c31fbc1ea40ad815a205a055c02b015621ac423801510d2040c22384010de102ae015801f11561efc48680ab0aaa3bf423f848903c21fb40cd821b0362061461d8cb1032e383a055c01f123224343df88ab083607843f68161112602ac26c89150423150c4e741618fda0a2c48640ab8bb61a0438b8e5f122900ae10880ab0aa213b42f2886b1c7a398c015863c815708440e080ab04fa243c2ab85e51226164424480ed0a86211c2cd8af914fa04643cf40ab9d4a02ac09783ed097603f42c1821502b60ae4733828f03660c220adc5d9015a0fda07ec2e10ffd02ae10881c10aae17940f184890e0603b427780fd01560c4418240fd8422058416e855703c61c0c27785cf115a179424483f301da11fc75281c101fa0fe414b815b05fd03f627785cf0592056c73a8d591b4a105c261847d17322f5403a803b0aba03f20adc15b10d1058610885570bca070424480ed02c202ac1828847062315e414b4305908e166c4278a770b2639620b0c2110aae179424483f31d4a05841fc86810e2e0c141e68db30986211c14b8ec30fd206cc3d143058aae1794244847f108e0a5c17fc70d0d021aac38b838d1d86131449181b30fc5058610885570bca12241f9847f1d4a07040b083cd1b66130c26f86c30e1a0b2642382c882c308442ab85e5091211fc0f18ea50382211c16481610e050b262cd85d90c3a25c20b0c3f31b4a130c0b080ed09d221a2055c7690b0602aa108cea5003e1efc48682c9003e0f5c77e847f121a0844142848903c2086a164c01f04221efc1428ea5042a0a2e0f085290437399c48c421589121f02108c4bb0fcd07f66bf830483c317642ed88a481fb295c3d540b1816218fa05cc985196e0d841d7837a815b2234188879a803f03f400f80ad0172062e3c883f281fb078400fc0fd017202b40c5801f05be23e425e83f311da014c48984fb03d6152c0fe8910803f007c3e58831105a1f74258883300a620b427d81eb0a920d9c4e488388317084400f84fb091e17940c5821101722fcc769421181fa007c13e41fd90ea34ba0e3c211103103f605c84b7097202b40e385e50a7603f448083f305be1094474890109f607ac47f84e70b1e00c612280310abd07ae02981d586e236aa07ec0b901fa12ec5f981d48317062c2ac41c7891a03f605c84b7097612bc00f80fd038e17941f6812f0a7607f410881eb0769084644783110f3907f640c881703d711044f141c7817212dc00f8489102e223418882c881fb007c1f6801f09f603f40e3412f83d61f2207ec0b908fe12dc00f80fd09120eac40b40b9815a02e439a812e838f15642f241918afe0f4a097c12f0172007c27d848d0bca15640e382150321071e489801f091a179427d85590afe23e41b38891091a179429d801f03fa141417583330d9e236c35582dd1d8a115468885250a42149c21c82fe832302e424685e5025e02b40e389010902226427d801f0ab214ec0c888dd05d60a2c260419186ce13ec00f85590a7604040c8891f0516238c14a821a838f02e424685e50a7604040e38210852b031c41a4211817204bc24685e509f6007c2ac821111fe) (ReplayFast.packedGroup 6 0x2fe416b832f016a16442c7877b0efa13cc133414796320be4558405f80be040a005c00b023b217401e40579632088c59a400b823a002c0a381f303ee015c068814a80af051c14f81f306a20a94005807d023a07dc14182ad1e6a3c0401389f510ba1a8c02b82a3110a0b9421981a11ca206ec4138b6c823b009c0a3829f13ea2e04005835110ba1a8c4628141015e04740f981f70a0e142c21a85d508be0c9407587211036205c46a881483e7002c0f941a18362009c0a3829f13ea20042ef8b81055a0a941a8833f10122fcc00789fb00f6005426184c507fe201a005c14700fa005c10c8109020e002c03681a101c908660138147053e27d415682a50eea202c2ef8803002e0cfc057853b103627ec72888210aee109446841a182ee159a0a3c3571bde068409f824e804f302c10c8f3b039a38440138073010217947808527086a051c69f885903ed086611c8219005e08bc11a8b331e76384403980810a4e10d45004219804e272c11889f11e76302c0e68e11043201cc04089d51e0227cc21a89ed0b5a07dc45f885908a5093e0368f110f1107ae1598802838b2fe433180b517b906ee2c8858f107d06ce0dd8014835f0c9c71d41a98ad62e120b4c491078d054633180ea81f30bbc07540ef8bae15fc382403189ce014c69784170061003e1f9800f04e603bc00a87f912f606bc16983f3001e09cc077801512d605a407c40ef82a2003c13983f3035203bc16f41a985be06bc0a887f9077e17b41a081a90b1618342b984c3049e2ffc6328f76835f00140e2418b85aa0456222864481f309442c785e90bda0c6c08a86770b861c7c69a408f811e19b465b40f382ae09840d9400f801e3a8a077c1590029003e16f83f3001e0544068818b01e6055c07782dd065e3854316870081e70b7c0c583f302a203440078e150032003c0c583f302a2034470a80f3039e07340e88a9b01f20abc0b08c6712ee16ac18185e9118e232c0d788c90a96199a079c18b001e07ac5c880f281df055c390867f01dd07ae25b80f3061622320e2c933116506be40684b7101d054674c892f11d9003e007815110d905a61a087f882a305a4007c3f301a2003c0028151088a0ad41618a9b03d6186c039843506e226120b4c1af001e16ac002800d12521fec2a1844503da1e0c14984290986109466a882b02d106be2aa81ed001e001400683f3035e07ac718825b09ea092c039807d1dfe0714495869e84b714cc29a84131c5507ae1f983ff049e0fcc26181eb12521e0c4368263118107ae12e81570e4203bc1728018835f1554007800507e607ac0ab8e21065a096c35181af1e360b0c3288a9b1d3d07ae007800507e60a540f581df0896096c0aa842a84b7173c36b872109562a6c0d183bb058507ae00685d103be0b9c0aa8b490caa0d3a007c005001a0fcc0f681eb0aaa13cc387829704b6003c2b885750b3238946f8846f065a17540ef82a884b7003412d826104be112c154c2e7018237045a4868b12b50a5e14a83f283d700341f981eb052b077c46c41eb87e6130c0f582938bd2179c3c1886d1182226c3fd85df059e139429e83791cbe1c5c36486f7146a11341e888e88353177c2f683410bea1c5c3388f770352316a11bc0ff1ce503460688d490e4202d40dd40d181a208dc0dd84ef169108de029818301a213bc5be81ba81a306ec11b805301a2060c0618155018214242ad423795420a4c65b80a5046d0a4e0dd8aa1078e014c0aa84491282060c1af80b70a12261211bc435196d06ce2f98e2081e306cc11b4025884a03c401286ed023e1a3c1d6427d801a19aa082c14704fa0412081c2d70205086629282ab043107862eb81e0852306cc25d84e0851f184c2d2427d87420e3c59f426f8b22177c5bc86d31c820bd4438426d81c2387c49f4249891a1172123c64708e908de2418068844b00141a8421b90ba1bd210ac22b046a26e2106c1d1048d080e084803e83d311e423d8445179d079600a826c838f0e545cd89808387005413740119a1e174400841b98bb60cec38540ab867a02aa0cecb490cc603a2088c1110f09058603e8fb4825f18ac75f411185661e9a082c9d1070e274a081c329053e33b207ac22500fa02c2077ce4f065502c605182ca815b2a847374065830a060c0ce8f58809b1054645401f8b8a3d0a002c065000a007c2768202803f0014058800505aa0194006801f009a0f3c05681e50f2200644f789490a4220743d081110a9e2462056c01f000a003403282d5009a0f3c47d80f5058e323437f83071afe00fc40e89f5090212143dd4065800a019400681e9041a080a032c00505aa01942f280ad12920c1c6bf81d30c8213e2056c00d0c0607340774065800a00342ac405b87f62bd457c85ad15c101366018005800a01940f381c300b61794246804c80b70194002855100b612340f3895e80b701942a8804d80b609f4026806502c202b425b82b902060fb2080c40d09a10196026805b000a007c48683d717e6123447d806506ea23bc21688d480cb007c48683d71232109424685e50ab22fcc47d84b70902078408081b9120a07ac222859f020a3de426187150a3e3b34412404d800a01340f3804d038604bc02d8dd70ba6019209cc139157204e438c8a64825f04bc0e1804c825f016c13e804d042a0ae402d83ed025e12ec081c00500b6)))) (q (q (ReplayFast.packedGroup 6 0x62c190873e8317300c06b818a834f03cc0378746828f011c0208753028e1a643af82bb0e8d051e3a786af0086011c24c4121834a2e7c23e83c100fe37d2078c00516e501be037875a819b3a1472e816480df011c0208045057634242b1401184c2193c00881a70ae500a604081dc804b0094066806f061a226407880050212121c090889306ba22342a48425005222542448efc8243048444a81a10986131431c888e8243155c2ef81e3028e13b40f68931108a0fe400785830d7e22241a483410e250096066806f061a2264078888b0846121c0908737111a0d8c1ae889303c6051c0128543112a0db430041478b16163c2c88897112a07b40a341218aae155444981bf112900a62bf859104de00a2066c06f061a2242037c10900de033402b800502d6155445d406f819a01bc19d810900ae00140b580f90aae12ec45f89db117101be066806f01e2042402b8557000a03e43ed88bf117210942bf85dd005636546e5406f800a22dc084805701e2155c28780cd000a22bc45f88b902420ccc21289db00de081400740f1800a042407842518bbe054206cc3d5087e0364380424f976200ec04a8184847307dc0e9825f127908de00c867f1f0508d64aa8014836f0ce40db41d183a2073c74d8be0846301cc6354229890e1094148421d888a2dda10ccb991b0a10fc1d2421596c62db428b8b12840727ac4dd839b071e2c2a02dc8231f32016a0f9c7a7061e22fa0e5c1cb044608a44c941cb932208bc54541c9952208a44d141779ace188c496410f866a043a073c0b502ee039a0e2c43f043903162eb80c483770a0466641b789ca161a0d0c5dd084a00ac2f480fc833300343ba4163800a058a0c4c487090a23e20b8c005170103e60028f08816f02dc07c416b800a3c420afc47f073105462bb88d08193032419d84bb02e1052610a89d704522c1a00dc6a50d62006a0a3c4f30aa23cd429986bf170501662a38033007e270a025c04b10e60162097c81b024700145c888b68227176c19c810f8b061c32085c49d0d921bac3638b790afe1644720822d1cbe3d1c2dc40f19e222e04187888681c300141ac40318b1e00c2045c0051e1222443cf800d0cb6015e00288b70126015c0458039000a179439b847f11660d9c45f8daf0a921a34360826a819b001444340cb800a22ca049c039000a024c06580d101221a244c588b3110e212c78880cd10d200e400288b30906022c45f84250b0605244b988611169032e06580051161032e0458039000a032c08c812301c2221c7888737116622fc1b1858102be07b44c540e18d12024a065c093011600e400285e50e6e11fc45983631a0e107c21686c10d4a1cac22b8887018e046c085885b0e0e266a049c737011600e400288b30fb6176406580f1116a024c44381f10cc625f4425801705b611242ea84e309da13bc45e8cf3038a21345598251115d024e00280390fb61cdc4598f11067607b442581990b0622fa048c4631e0d022e39b800e80af001445c4039800a1e3a011c4a316ed00760f386430031006e21d849a801700e4005802700ae34fc582801d13aa008c093812f02262c94049801a804700e402b8d3f001600744ea8ae9023e006c06e8774803b015c00580270662189c101877301ba006e005803900ae34fc00d810f13a9006e00580270072015c69f8b050046006c5928289011604bc574880b0e621f243ba862705f60384669881715a228a425f8189003a1814304860b0c1e18ec2ff81b7057e131c20e8f2a803b37cc00e8b3b05fa2d1c1d18bab169d006e02b800b004e006c09380908037002c01c80571a7e1a845258161058e34dc1398a29003504be0458289024e333c54b8c9715a1043e005802706620246313880a80af009c02b89f50122054437c809381ba03d2048c0270016015c0a389f5007206c404880dd001201b40b08c54812306c44fa83db0122270408f80090d4204fc51f8cd302d62af2048c2f5045222bc6b389c50632269c669806d027e1e3a02bcc910016009c19886270e7e00e44578133025e20ec5ca81a10686024457e8b1315ae2a34049810f07e20fd402b8b10812304bc41d873f04462b7c5498b310122043c1f883f5165e015e6fb8056821f043c61b41a1960a088c592415195ae08a44d84147960a08a44ea4039801633b45fc86ef039e045a005c02710ba0d44005805f007200f44fa412f846208ac57e4121917e164445d403986a2002c16b8bf9025e034c42e81211a7608dc22286fd1bde0ab4152805f0072051c59a4039824237bc15682a5025e0d440058bf910ba00e416b8d3b17e20c5c19f802702a225d458c8b1f13e6072c045880b10461f2440b82530bbe12fc13a85830e2505461a8800b05ae2fe409780d3024234ec11b84450dfa37bc15682a5028f27ec0d0412186a2002c16b812f1a762fe40698bf102a204bc1a8800b0cca002c1a8812f17e20b5c0dd8bf901a60ca469d885d007a0ab44e6805f0d46009c0fa837103a604844c3880b028e25dc0d04121886204844ce839f124e0be440841bb825e217435186791dcd06860dd8840825f21741a8800b00be2fe416b86a3004e30ac0978c7100da27d43b981a103e63c043bc87b3039107ce3bf8ca50ef616440a341a180160d445fc885d185631c416b812f00da009c02f89f50ee60ca415681470efe) (q (ReplayFast.packedGroup 6 0x17439e80470e7e001c39c8041008a18c432b830b04f61cc411d875680bb01bc0038739067a0114006873100ba18c432b82770ebd01763a980470e7e01bc0038739067a010c0208045097605cc0ba81b1018e2fe41a8874300c23ddc0a286770e9e1c7c5ff84c309ae1364222848d08ea2d1c5cb8140808f01bc0038739067a010c02087530976011c0b981750362031c12440478c5e1abc31886e10c6a01bc3a984bb000e1ce419e8043008e1264031874f0eb6019c39e805d07961d242ec863300de1d4c25d80070e722fe43a1810f0ebd019e319800700ce1ce202ec2d501a6045200ec00d00490006000804300821cbc39e82bd0e91001e3a980010e5e00740008043008e017419b833b0e861d3c39e82d709321ad4370807d0eb633bc0c9833f1806001c39f407d99ca07c43ab405d80ba00740008043008e010439e874f09321ae431a8677057a032467587490e461d0c24787d3002e074202ec4bb003a010c02380410e9e126435c863502ea031c6018bf90e7e05143a1401d800201743a9872f09761d7c00e8195077e1d0c19b84451342194468582011a62030426180170e92175439385d909de1d643ab85910bba15fc794401d8ebe1d4c000872f097601743a38ce70b021a6c34c869d0d8a2de433781b90e7a0034398807d0e8600740d68d970ead01f625d8043008a0cdc18f85c10e1501be000872e80bb000402380450ea61cbc3ad875f097615dc2b1858f0dc21b7437581b90e7a00347408730800f010c023849918be3c9a000c05d0002005439c8753000a001c3a781590e8e162425c806f0e7a176c70c875f0e22339a037c2d70bf9001e002873f0ea6017439c80010086011c00382d70932131435b871d17fe0cfc19589df02a5001e003873c80cf044c3af4007895e010c023875f02261adc24c4001800a000402e8043008e1ce43a187530e7e0cd41a08c5b0cea19dc35b871f09322ffc49b874e8003017402180010986001439c87430e7e0cd462d8c65076d00063a18001000e001402283510e7e0d0458e4063808e01142be85650b7e17ba000c067000201bc0bd800702f20114002835115b229e41a8804502321c8c2468063163501be0038041008a019c1128a4080cf0184002873e80c30d043a14007800e01740e14007800201742b68b0100fa09946fa85d501820062000c05d000e06a402e8007000207940408d748003001c02e8043008215b40008a2d15aa34a45698099159a16b43af4001800e01745c1806100020a6c126400182ce010c02086491a52286c50f8a1902fa0004515806389ae1d4a000c00100c6010c02080f712f2088c0da406180c2010c00283510e7e1d0c1a08ace80c3001c2b687530ebe108c3a384c5130e1d3a003c043008a0c0456280611592001c0378ac100ce2b0c26a875280df0f7c20188c310c615c2003c04500862b2400387610b1e1d8a003c043008a0c0402e80071582135456180678bc62b1c2d4875e80c3010c0228ac5060201742078e8b1a522b0403387530b421354150806080cf0c0402180450ea6026426a8061957e2b0c2f18ac70b6a1d7a02ec0c3028e02c41dc8041008e0114521806100ba29246ce829880bb011c0588041028e01740668a5280bb03cc061806f00c2051c05883b9034a03c4023804114a220dc524805d08fa111c0b28eed0c2228dc52784d90ea5017602380410772069450a8045148608fc02e8067008e0104287852f133e28f2079c0b101a23ac406c8370819b03c40c740c380de01840a380b101e201040238045148602041dc807f02ca005c13880c310863a0c5248569008e01040d340b181e2018403780b1010201fc2078355029e040406683bd024102c6078806100de051c079814f0602062c0df8a9b016205340d741bf82420c020d7c42b02c102c60b282c3016a02c46a483c083170a84141414f828e0c04030814f18d20a0a0a7c14701e2062a079c06100de39e40798d010202210c6fa84ad0199040607881470086010474a40f381e201840378e79028e010c0208e851dee3a542fd814d003103c60a3895900de01840a381010772210c24f85d509a2010402380451486020420a8411049603c43ac406180de051c0798061029e04040d7414f80c2010c020804500fe053c50e8261078d06be0a3806f01e601840218041008a06bc50e8a2d04b20c54517800506ae17c451041af81e606bc1938a9b000a1d320d7c95502a7054c00c4061808e010402283e714860ee4030825d04b206bc2548a4914a62e740c7418b808201145238a450be22902079c0f30315069e529818f8be229420c5c1470772011c020804514860c9c0aac25d0d2503ce037814707820f14207887704c20c74180818f047101be0a3806f01e6055c1dc8043008a010450e825d04b205540ab8f0b1a7105560ab81811a3a03441dd868b0c5203640aa81a30cda020c1b88c0682ab34744a080e880df03643c8800f00de03440a381e102aa03440ea415580de03440c5814702a9062e02180450eca1d9c3a28653112d0556068818b02aa011c022875f0aee158c370870b104a00c42a5842b1025062e0218041008a0ee450e83bf062a28bc3ad858f0ebd01be3af806f0ea503c652680f11479051e02981470ea61d7c02981a700df010c02287470e8612e4673858100de30c434c873d0cde) (ReplayFast.packedGroup 6 0x18e038826d1132123c29d8559112622442128ed9087e07a41b08df70de60dbc1228540807f00e40218013007e24040318912807f00fc01c822100ba01f4021801301561f8424688f9084a23ec062813f0c4e1f7c5e3837107d6228c4a288e91b52075a055c03f00720174007802f00fa14ec05587e5121a15fc1b38bbf1146061a055c0390086004c031c481091a189a02ec04111322234449806f112100fe03e802f0a7601042a8803f11320fe444688950faa12fc2c880ab0056211201fc02f0086004c01f8913120212042f18626807f088401c802f00c60114021801300ba00fa031c1f1058d01762a88221026a00f4313809f0a2a07c402e82b300c607fc2c88b0280c723f4240890e807f00e40218062807301f4017853b00260c3c002837d03e61db401c85510f46164401f879b0bb212fc05581f10f0900fe009803906fa010c1ea8489087e0b6414e85d48073004c187807d0eda00e425d879e807300bc29d807d0442004c18787a1000a07cc2bf85d706fa00fc3cf8045084a0abc01c87971a4d01ae009830f000a01ac0f9407d8442004c03e837d10b6011404c868901c606ec0c2409980260c3c3cd8221058e00140f9801306fa0c3c3cf806f03e21e8203ec02f008601f42f1813e80fb010c009804100c6037c06e8135111a189c240889080c7123409d404d83fe16440e482f716110116021801303960be417b804c8087010c04c822100260c3c002804503e6398408386ef02c20024031879e80d71e840c887a280c701c41108c2b069a10943108b22808b010c4518044809b26e41178afa808b010c02680dd04420014198826d016e01140fa81d30256004c2ea837108e201f202ec1d710ad01361108ccd008b010c04c8662808701040268891013200bc44c802b0aa2224c037888d087e1c02015c013044201042ef830f0f12224444c8425112a1564246804300c612bc26280fd005612042c0888d00d6222a021c8950bbe10942228043028602c42c885df084a00ac2f580450dce2222021c4450ca234e41d784c3008600ac44b85811a26222a026c04d00260c3c0208789044200bc29d805d00c639d45f98845113222340f5858309622244262848113d10176026814300260c3c0208789044200bc29d82c7108a22640f5848d0b06224421285bd0dd619c46e9888902ae1f5475284bb1f1a1c944a183f9112601ac216404d805e004c0208221058e211444c81eb009a2bec0ff88950aa207ea026c01300820c3c3c488911132088442281eb058e03fc17a834111120cac19685d30ba202cc239804d182e017458185390b222252026c32b0ba20204026840d04822faa059cd3915fe13140314099816602fc05e8017005e08841788ca903ed00be009830f0082030c009802f05f2088c1158221000a02e404c8595136e0cc454a40b9802600bc17a822304560a3c0a48b2901922f62017c0b9005e26dc110800502c21d3405c802f136e08841638013061e01040a480c1018502e6009830f008202e4061c0af0f1102e605c89c300260c3c110800501860cc45fc8351160e0024064c1310bc9030e05c89c300260884002811d051d02e605c80af044200fa05cc9b701720524009830f0082088416380c10a9e2262060c27f000a040c0578008817326dc1108005043502661a8885d00bd01f610182f5070900e60bb8cec8027004c00288be80270014020807d017201f4009800500ae030c2a88039090e22ec0d084c31b963b945db8cf880fb01f400280c30132109400980570aa2003c45d80fd098618e46e54099831203ca03ec0050192010403e4013800a22dc04c80c1019a153c110800500ae030c2ac84250072009401988b90bae15fc03780cb01ee22bc0b787db00260a3471b40f7800a2fe422c800a819b0104110800508fe033402b85590186121c3c480f101e712043c940f188c21a146dd40cd819a030602080c0819b0014064c0c3090222ca061c005116d030600280b984da221a04cc0051172001403788b280fb0884002848d110e002c1f2404180fa0c2c110800502d6010403184af013222e42a688bf0afe01bc0b1848f1a2e2fcc06387db067614b204cc30b00fa00140208dcb117e0014185822102d602640ad88ba813308840b5830b000a068404c848102c5010603e830b000a08840b580b91172153445f806f02c6123c2208bbb08be1f6c1b0833b008102e6110816b015e0014185822102d6154445f88bb091a111404c816309020684058c4c3048d02662ed848b17e622c476887db0b020cec0cd407d85d2048a033c2d7139a073c4f74063800a22d4033879d0616223c13688f71206242c037890502b6242c110830b111e019c3ce890304da23dc037890503e2018c1638481000a384448381ff091a2bf2037c4250a9e120415b4067800a0c3c45a40638aa62152030c559015d01660ff82f31c22016202ec2a70ad63e12023c2a50cf21e2a022c5df1c5d010e275858d0a8a157a020c4bb1781006e00d80b90d8233ea003c3bd07c615ba000c75f00021c8c03780070cb21b0c1148752800f010c398806f000e1ce419e8041008a160c15982788087000400e872280030174023800100de001c39c833d00860104030874f096a05d406383d480c301740238001091e01bc0038739067a010c0208d21018e05d425d8752808f))) (q (q (ReplayFast.packedGroup 6 0x4c5fe819910b60b5c00287ad11e6016c022885900be189403e861f07060e744de899905f2015a03ec8f30d120dc202dc045000a216416b800d17f202bc2f2884908ca1c040e980d7016a221403f8161069a2e6403e8cc700b5039e1a6888481cb0874442404581ca2fe416b8005001a239c5fe804501fe1564442821d195103965fc80e517fa00142f182d7001a039c19481cf0b09039e039814b1dcd03962f1801310b60664036800500be23cc0e040e380662baa00fc369003e130c07184c5075e018a071c3690dca1a6c36286a7089d007e26e801f1e55036e24080da81bf02c41e4801c80df130c262806e81bb12046f4405b8382016a06cc48108ad0356030802c81731eb405e8106816f005c1718be1039e3e6c7b2406187aa018405c8039087e122422f8061017202dc06a84771c26036407240d58912001403081c51dfa361204cc1a30189018621f80b7017201844c4809880c3037406a80b70032077c03040dd887e02e405b8c9c817302e4244800504da0f5410c81c48173122407840b789123b64047c50b0bc9010e2ee84e50085013612e825901660cac39082e51c86023c0268236810702c400e80b70172020a069c4811d81018e0588062819f033c1c583891369033e4d683a315e50336276816d07a9032e48e853f1231032642e86a30869031624884d0818712440b2401d894e0072060c3bf003902fe251801c8173133400e40b7899e0072059c157003902c6222801c801700340054027800a009a049c093011502ae006882281333854380408d804a1e9a043cb211596124c593404d92820072023c047009901f6342801905e21ab44db80b518c22212037c1d9003901ae76782f5010d019e1f483eb080601e2031c4a50039017e16b8bf901ce3afa02ac0530b920154160867f10fd0166009881a809321f43038680806b17545dc86850cfe0b9c106883c8067004c69f401d80921e7401985e3003a00d448380490f3a001445a8059103100ce01985e50aae017a01ac0331e0201243ce89030066242c2128005006a1224276819d049e1c1c04680ad14ad0126019823b00bd00ce0198903084a242a019c90b120a012401680630f3a00cc0124063920a01744838eff00bd00ce242854906ce003440c8903006636bc4324049806a2fec5f9804880bb012c11683611db200b2025c36704590126012879c806b240c02f8063111e019c16785db006a1f8c25d805d0092155c485890909de07b465e885506c20a1c0258be911d60bb41b580cf0059012648287e300ce0124186879c809312ec485805d01de02bc29d855504de241a01ac2210fc612ec033806300ba009403585db0e96242c3ce828b0daa1bac2ef823b1dfe02bc48289070a76012401a800080d7018c4474067800a22d2031c00d00bf004c40c405d802627640068818808f164c023404d92ca163c4b340478b2225a200dc4c50035011616b8bf90b0a034c27a897700cd010e2ec84c5087617da020c05119d2060201fc8c50fe900e60098170805f004c3ba402d800a004c40b800d004a1e6c016823b11f500b60098817001a00943cd802d1dfe23f2016c9011e9222ca000c0010215008600086188027004c0108221000a3cea009c005004200bc0f782211eba302c6768013061e0aac109802d03e600242ef803905b6006201cc03909da27ba01cc7a10a9631147c387a4805b0084002802f03de084c016873305e100b601082ab000a00bc0f78039005a39aa01cc005004200bc0f7808100e610d410982211816085c01c802d07ba178c0824039800a0084017826d04423d746058ced0026306c22987cf00de263a017c021000a0884708802f00260c3c0208789091e00840028221113222447ae87d71e021794449853b031a10942b888970cbe3b62017c013061e01043c4802f02b60172017c221000a3844010402b884a227a010c021067e00bc29d8013061e0014015885d06a20b5c01c803f03e615442ef87a1188a1e9427986231f36165a01fc03900560084002835117f2034c37f8bfd05ae17542228066807300ac010800506a200fc5fe8038807f00ac01080050d46329442e83510442017c009830f03e601ac3d181f103fe16440888b02807300bc2f1802b004200141a88bf90442002c01c885d00be1a8c017803f0a1610d40af403f8056008400286a300720d445fc885d05ae01ac0698047139a1114380402b805600e60108221000a0472015c04100260c3c3c4848d00260104015889503fe2264187878900420cfc017853b000a1a8c42e8047194a064408681fd112500ae020801311320c3c3c48021067e00bc29d8221000a154444988910afe109402e848f06a2177c11982510fae162c44b8cf503f500860178013061e01041108039007e1e2401580630266011401088950aa2017406f86f8804300e4110802b00c604cc02280a30042004c020803f1132010c026402b8442010401f8013061e1e2401c802f026e123c022805d058e154401540638026010401f830f0f12010c09e8baf007100fe01c8221007e03d46b48044807f010c031803f027a09f401c406380720884099804500c6037437c4063807208840998045014605840de80e3013100fe2f1802e8073010c110802f0026010401c803f091e09b409f8899007a018c2a888950a2a07fc2c886171611) (ReplayFast.packedGroup 6 0xa202dc37116b90146022803300c206c47778efd003232642048403080a003c01e84e10d821a940318e77098a03742b7861d16dd00ce0198eef1dfa39bc5cc8051025a02d2028c47908f6026405840459dde3bf4020c06100b600f648988b70122243a019c0051cde006472381c11dfa018401e8041043e00cc093870680832e64006403d83121e7c21284810f6d00ce019800b0c4e00943ca808c806721746654023883e006200bc01300f10036019804106e2005c365800d0d463294133867f002e24846a581b301c90036022802303c600f433e80271c520032019c04106e2008c0f1803d06a2006402883a1070e00cc4e8405186a2004c69f80888083008c0428ba5072d00de2cd837f0726011c5b44023800a01cc0388041000602540118061006e19fc0c280e503b60ca201bc0170006017c075885d004d008e0118003014200d600c802f802601fa011c00301420064030809500be010403a8071002e078c01b8efd06e203a40328b9907d605740118077083e10943f94023930626941c38138800f00940468789084a03e2001c0610bca000c03a802f1732005c011855906e202142168007016e2ee45f080bf00f5008e03a8003005e023c5cc808503ce005c365807500e201cc03d8be10b46352c13380150045003601f80388007179400280350aae018403a802f1732005c1b880850006001c216400380ea00bc5cc8085013601c40398359070a0034020801702ba03ac00183da806b01b403a802f173200d4042800b002e01c4020806103d20db4083803f01a2014416380a8806b01b4005802f00ea005c36580711732010404d806103d2041c01f8181018602c401a406d8ab200be03e804117721794238855500da04fc017407d8bca15440578085014e026c62785e50aa21554040404180fa01046fb85e480ff208c212881a808301d403e8b990082025c051807f0aa2313c040c00b03f501fe03a807d1732005c0e688a880fb02740528061010a02ac1b8407990461094097404180c2025c052809d00ea01cc00b81e306e202145cc8555041622a42d083eb0856073c31b8f7b14c5001e03e81e3000e0dc421a809b00f2155403d8c4f008214540e981cf0c6e15c40b480be80fb078c0038371086a028477e81c6800f10b41b88409080e100c202807f01023ac4003801501c201f4104878680fb0dc40038eb1002a00340f080bb001e181c38686ab00fe0204070847b020e018c03e80c502fe04b41c28c1b0f9e01bc06940c5801e031c094838518361f3c03780d8800f190400340bb90ce15bc43e40b5810a02be03083708157023c042406f98360d9c4c7405d805a0d9c1b188ee804f1af411a401f86ce081a00cc05d091a004c00280ab00323bf42f28f011016208c013853b103a177c589857f05ea0be41198b4702a22ab42c5885d0d4620840d586731f0d006603080b501560174002802d015e08ec007853b017600645a386a3194a031448e88bb121e245412885df1e5615fc00f891b00de23c2062cb9904290066055805d015e02ec58980b504760014005801905ea22fc45c8087110d02ee11e80b480330cfc02e80ab000a22ec55a82f705ea2ab458980fb058a0062043c061005a0d9c2bf8543001e021c1758376816b02ac0098005103e202c41180270b222c4c5b682f905ea2ab45a381ab16e102ae00580ab1dfa04bc24080d481570174002800b00c202bc0168481025e244c45b890f0aae02467a4890c80bb002c01c80ab0aaa023400e80910f4201743d140ab81aa002c01c801d0f1202443d08057011a027c7a487a31dfa0bac2a4836714f63e4c5ad409f8116024e049857f00c2036c016409380c2003a048c00b011a00743c485db007200142ab80930116177c00487a30156027c10884b9001e12ec3cc80910ed9027e2c1809e8157002c01c801d0f120ce404fc1ed0f0900262ab81ed09da078c004858b0b1e14cc3d2820f1f0e235c134400983da1e142c1800b0f120ce42ab84ed0a1a176c0048713019a003a004c1e311ae0022023c04706ce1872043c36713c901f60618447017611f203dcf0d085901a6201816880b302cc195401d804a002e002800d0026206c02c81b1001a004c00e8775091a018402f814100b6002a02cc06100b2016e240802c80b3004c006801d0eea1234411804506a2016c0058ae91c3e10943598b46803b01141a880610026016c0068109005a0164241807b1b9a0704574805f13521cb4298811b1e5a119c2358069003901ee006805900c200b4241804506a2003c02d805f00fa031c06b80870a6206c466780690162007426184df00f61b042e28a3a810f042409381070026208c1a6842515ce047c4e9407d80be0424022835100b60bc439685cb05b6067a02fc00d172a216c0068bc700be301401e405f801a00f4057826d001a2f1c002804506a201c403a809d013e123444e807d01be017c3e780b5066207a423b86611bee228c1b8812507d60f0c04380130bc202aa03ec04500e222740068075000a305c06280b100fa07a419883e4816b00140228351001a1f3c51880130f9901f63428bc880bf00140228351001a038a02dc045000a00340194045808a02bc030805f05ae00145fc805b0e52039a02dc05f0026016c02282d7000a00343d6885b033207047cc8625019e26bc1c88af080bf)) (q (ReplayFast.packedGroup 5 0x2c00787d11c6621e44c687ea801f003421280190192002c00780138692009c0fc400f8a92000c2aa8425003210b40648333000200c400788af11c20a3c387820b1cde1c8408b8d48801f10b402982310aaa11fc0ef80550952003c008c02d0886019c0aa8a9a801f17b42f583671a3e006c34680590fb20e9a006c003001622440068e3f066624342fc891311b61524007842d11da108400c400f922600c402a8910801b000c000847f001a262400788f912262774486400d8006155404540038002002c2468038800300342f2853b00c2003c000800b002e007c0088003002a3c0400987ff10460fdc4a88583032d005600080808007004400c8001001600540108405086a000c0fb402180220064216800100160014009803901920e1469f802115363ac4026826100d10086030800b0dc600fa00ac01100c2003c000800b1e02004c0978823005a005440f401f80022e5401a401780c22eac2f24011800200ba006c0010016095400b80188003001400080191dde3bf4005800d00c21794016800f085a14ec0088061001e00b400a804b1219005624080fd098613140588eb300c5004648789150afe0d9c06d8245129626cc49280551235003645f85df001622641678eef12323bf448e8001003200344898061001e00b424080431e5602c42618b9b08e9003645f82f508a6244c0008019085a3bf448e8eef1232139445f85df0016226416780cb00c2003c01681b709020d9c42f82d1087600441ec891f1a3e1b5412b40019dde3bf4110800b000a01842f2800f0a76003400a80010832107c213842511ea01042ee88bf123222643ae802d08a60b3c1a2834709ca0d9c0db82d10042217c21d843d0d2e0ecc00883d900d6247a008c0c100210006007889111f2244c3a8890d116e0d9c0db8000801b3bf400a800d000a3bbc77e803d084a2462006c5e5000a105c0068eef1dfa007c020802915d600cc20a841116a204145a0851704862c12019c41700c200a477e8eef17320dc436c4029800a105c7778efd0d462e640578468803f01844898425003e23e200ac91d084a243a006c00500663bf40068361002a166c1f18028802b00341b08033105e1a8c0308eef1dfa00dc2018405085a3ac40248047002a011403783811689012621684031d6215bc46984f70d250116023801500de2d4201bc00d006601847778efd003200a41d88bb7077a00da014c061001a3bbc02e400d806601843518eef008a0034209841100b50036019882f0016014477e8eef00c200f420f842511ea105c02286a303620034014840f196e07e2014c00f03c2016c261840d09be1b0465b80490d26) (ReplayFast.packedGroup 4 0x50002002c246803900160004246808d004a1e2400187a1000e155423f80870f45001e000848d001a0024000848d00063984030800b18aa02e47878e330022027c007400380120004233848d000e004c1a68231020e02f4001855703da0934113859c802700042468014800f002400081310016001a006c34d0029001e01d80a1000d0026001800d0aae000424681ed0012004c00c8231171e09342ce401380021234009400980021234001800d0aae002c0128057011a177c004400d80021234030802d003a00343d1879f0f421e9c212804a802b002c003c0070031004e0058006801f03b40e08351131e1dbc1428a6a801b003c00680010022024c246801d0f410046000800b091a0232007c00d0006002c00a8425001e3a94719878110f215244c68e38801f003400a8425003203240058013001a0054212800f0002004400c848d001602b4030892a802b003c00588988023002c216802b0031003e00680030002002c0078e5511ba12540ef8011085a008c47a401188fe014c00883eb196e0d8422183af005a0dec7c980b303050046029847f0462032400885ed003602cc0278082801f0034000800b084a0064216800f0f0222ac030848d015a24aa007c5490006003421283390676))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24655 : (runProg 6 (evenMask 217) (s24655,get4 s24655 0) p24655).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h63 h64 h66 h69 h82 h94 h96 h97 h100 h107 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u124 (R u121 (R u107 Z3047 107) 121) 124)
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u120 := (R u128 (R u126 (R u124 Z3301 124) 126) 128)
  have u112 := (R u128 (R u126 (R u124 Z3302 124) 126) 128)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s24655 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5073,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z938,Z6892,Z938,Z938⟩,(R u7 Z1997 7),Z3328⟩,⟨⟨(R u71 Z332 71),Z5303,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u82 Z1114 82),Z7194,(R u82 Z1114 82),(R u82 Z1114 82)⟩,(R u36 Z2253 36),Z3620⟩,⟨⟨(R u107 Z529 107),(R (R (R Z5614 u32 32) u96 96) u120 120),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1384,Z7586,Z1384,Z1384⟩,(R Z2584 u18 18),Z3866⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z6726,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,(R u36 Z1820 36),(R u62 Z2786 62),Z4768⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5123 u32 32) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z970,Z6923,Z970,Z970⟩,(R u36 Z2042 36),Z3427⟩,⟨⟨(R u71 Z367 71),Z5374,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1165 71),Z7267,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2336,Z3696⟩,⟨⟨Z564,Z5709,Z564,Z564⟩,⟨(R Z1473 u61 61),Z7699,(R Z1473 u61 61),(R Z1473 u61 61)⟩,Z2643,(R (R Z3998 u32 32) u96 96)⟩,⟨⟨(R u71 Z739 71),Z6762,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u36 Z1836 36),(R (R Z2875 u120 120) u127 127),(R (R Z4832 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5184 u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1003,Z6973,Z1003,Z1003⟩,(R u121 Z2115 121),Z3500⟩,⟨⟨(R u65 Z430 65),Z5454,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1209,Z7338,Z1209,Z1209⟩,(R u62 Z2368 62),Z3759⟩,⟨⟨(R Z598 u92 92),Z5763,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u63 Z1566 63),Z7778,(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2670,(R (R Z4369 u32 32) u96 96)⟩,⟨⟨(R (R Z807 u96 96) u112 112),Z6814,(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,(R (R Z1919 u69 69) u97 97),(R u57 Z2937 57),Z4889⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z5261 u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1058,Z7060,Z1058,Z1058⟩,(R (R Z2185 u110 110) u122 122),Z3547⟩,⟨⟨Z482,(R (R Z5517 u32 32) u96 96),Z482,Z482⟩,⟨(R u121 Z1277 121),Z7442,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2480 u64 64),Z3806⟩,⟨⟨(R Z649 u69 69),(R (R Z5844 u112 112) u120 120),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1712,Z7814,Z1712,Z1712⟩,(R Z2741 u61 61),(R Z4659 u112 112)⟩,⟨⟨(R u82 Z892 82),Z6861,(R u82 Z892 82),(R u82 Z892 82)⟩,Z1963,(R u57 Z3033 57),(R (R Z4981 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5081 u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z945,Z6896,Z945,Z945⟩,(R u71 Z2013 71),Z3355⟩,⟨⟨(R u7 Z339 7),(R (R Z5327 u32 32) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1135 7),Z7200,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u124 (R u107 Z2271 107) 124),Z3649⟩,⟨⟨Z546,(R (R Z5628 u32 32) u96 96),Z546,Z546⟩,⟨(R (R Z1392 u92 92) u123 123),Z7604,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,(R u82 Z2596 82),Z3875⟩,⟨⟨(R u7 Z707 7),Z6739,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u36 Z1824 36),(R u62 Z2792 62),(R (R Z4786 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5142,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z978 28),Z6927,(R u28 Z978 28),(R u28 Z978 28)⟩,(R u36 Z2049 36),Z3446⟩,⟨⟨Z386,(R Z5379 u120 120),Z386,Z386⟩,⟨(R u71 Z1172 71),Z7276,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2345 u110 110) u125 125),Z3712⟩,⟨⟨Z574,Z5713,Z574,Z574⟩,⟨(R (R Z1495 u94 94) u125 125),Z7703,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2651,(R Z4023 u112 112)⟩,⟨⟨(R u71 Z746 71),Z6784,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u36 Z1842 36),Z2884,Z4849⟩⟩,⟨⟨⟨Z247,Z5198,Z247,Z247⟩,⟨(R u82 Z1012 82),Z7003,(R u82 Z1012 82),(R u82 Z1012 82)⟩,(R u121 Z2128 121),Z3506⟩,⟨⟨Z452,Z5469,Z452,Z452⟩,⟨(R (R Z1232 u96 96) u120 120),Z7342,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,(R u63 Z2411 63),Z3776⟩,⟨⟨Z620,(R Z5770 u112 112),Z620,Z620⟩,⟨(R Z1574 u32 32),Z7788,(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R u36 Z2678 36),(R (R Z4431 u32 32) u96 96)⟩,⟨⟨Z811,Z6834,Z811,Z811⟩,Z1924,(R u57 Z2946 57),(R (R Z4908 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z5269,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1070 u69 69),Z7071,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u107 Z2220 107),Z3583⟩,⟨⟨(R Z490 u66 66),(R (R Z5598 u32 32) u96 96),(R Z490 u66 66),(R Z490 u66 66)⟩,⟨Z1288,Z7457,Z1288,Z1288⟩,(R u57 Z2516 57),Z3826⟩,⟨⟨Z653,(R Z5857 u120 120),Z653,Z653⟩,⟨Z1729,Z7829,Z1729,Z1729⟩,Z2758,Z4734⟩,⟨⟨(R u82 Z899 82),Z6867,(R u82 Z899 82),(R u82 Z899 82)⟩,(R (R Z1975 u110 110) u118 118),(R u62 Z3191 62),(R (R Z4986 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5099 u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z952,Z6900,Z952,Z952⟩,(R u71 Z2021 71),Z3384⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5345 u32 32) u96 96) u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1143 7),Z7226,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2295,Z3658⟩,⟨⟨Z553,(R (R (R Z5634 u32 32) u96 96) u112 112),Z553,Z553⟩,⟨(R u28 Z1408 28),Z7614,(R u28 Z1408 28),(R u28 Z1408 28)⟩,Z2619,Z3879⟩,⟨⟨(R u7 Z716 7),Z6751,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u36 Z1828 36),(R u63 Z2830 63),Z4802⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z5154 u120 120),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u28 Z988 28),Z6937,(R u28 Z988 28),(R u28 Z988 28)⟩,(R (R Z2079 u100 100) u120 120),Z3455⟩,⟨⟨(R u1 Z398 1),(R (R Z5432 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1194,Z7289,Z1194,Z1194⟩,(R u62 Z2354 62),Z3735⟩,⟨⟨Z581,(R Z5733 u112 112),Z581,Z581⟩,⟨(R Z1499 u125 125),Z7723,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R Z2660 u123 123),(R (R Z4139 u32 32) u96 96)⟩,⟨⟨Z758,Z6789,Z758,Z758⟩,Z1879,Z2891,(R Z4861 u112 112)⟩⟩,⟨⟨⟨Z288,(R (R Z5236 u32 32) u96 96),Z288,Z288⟩,⟨Z1032,Z7024,Z1032,Z1032⟩,Z2157,Z3522⟩,⟨⟨Z467,(R (R Z5491 u112 112) u120 120),Z467,Z467⟩,⟨(R u57 Z1242 57),Z7366,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2451 u112 112) u127 127),Z3783⟩,⟨⟨Z629,Z5779,Z629,Z629⟩,⟨(R (R Z1601 u96 96) u127 127),Z7793,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,(R u124 Z2694 124),(R (R (R Z4441 u32 32) u96 96) u112 112)⟩,⟨⟨(R u82 (R u65 Z845 65) 82),Z6849,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,Z1935,(R u121 Z2962 121),(R (R Z4924 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5288,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1075 u69 69),Z7077,(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u107 Z2230 107),Z3591⟩,⟨⟨Z514,(R (R Z5603 u32 32) u96 96),Z514,Z514⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z7469,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,(R u121 Z2542 121),Z3830⟩,⟨⟨Z675,Z6345,Z675,Z675⟩,(R (R (R Z1762 u66 66) u97 97) u100 100),(R (R Z2767 u118 118) u125 125),(R Z4748 u120 120)⟩,⟨⟨(R u82 Z908 82),Z6879,(R u82 Z908 82),(R u82 Z908 82)⟩,(R u7 Z1984 7),(R u63 Z3231 63),(R Z5005 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R Z5119 u32 32) u96 96),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,⟨Z966,Z6917,Z966,Z966⟩,(R u36 Z2035 36),Z3390⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5349 u32 32) u96 96) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1149 7),Z7263,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2319 u61 61),Z3671⟩,⟨⟨(R u28 Z558 28),(R (R (R Z5640 u32 32) u96 96) u120 120),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1461,Z7629,Z1461,Z1461⟩,Z2634,Z3883⟩,⟨⟨(R u7 Z723 7),Z6757,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u36 Z1832 36),Z2864,(R (R Z4827 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z5174 u112 112),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u82 Z997 82),Z6941,(R u82 Z997 82),(R u82 Z997 82)⟩,Z2083,Z3471⟩,⟨⟨(R u65 Z422 65),(R (R Z5437 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1203 u32 32),Z7302,(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R u62 Z2362 62),Z3741⟩,⟨⟨(R Z593 u92 92),Z5739,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u62 Z1518 62),Z7771,(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R Z2665 u123 123),(R (R Z4203 u32 32) u96 96)⟩,⟨⟨Z785,Z6809,Z785,Z785⟩,Z1897,(R Z2900 u64 64),(R Z4880 u120 120)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z5241 u32 32) u96 96),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1051,Z7044,Z1051,Z1051⟩,Z2166,Z3533⟩,⟨⟨Z473,(R (R Z5511 u32 32) u96 96),Z473,Z473⟩,⟨(R u121 Z1270 121),Z7425,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2463,Z3789⟩,⟨⟨Z641,Z5828,Z641,Z641⟩,⟨(R Z1605 u127 127),Z7808,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R (R Z2715 u100 100) u120 120),(R (R Z4451 u32 32) u96 96)⟩,⟨⟨(R u65 Z853 65),Z6856,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1949,(R u62 (R u57 Z2971 57) 62),(R Z4949 u120 120)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R (R Z5295 u112 112) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1100,Z7109,Z1100,Z1100⟩,(R (R u107 Z2239 107) u123 123),Z3609⟩,⟨⟨(R Z519 u43 43),(R (R (R Z5610 u32 32) u96 96) u112 112),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u28 Z1349 28),Z7488,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R Z2556 u97 97),Z3837⟩,⟨⟨Z680,Z6715,Z680,Z680⟩,(R Z1791 u43 43),(R u62 Z2777 62),Z4762⟩,⟨⟨(R u82 (R Z915 u66 66) 82),Z6886,(R u82 (R Z915 u66 66) 82),(R u82 (R Z915 u66 66) 82)⟩,(R u7 Z1992 7),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z5018 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5075 u32 32) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z940,Z6893,Z940,Z940⟩,(R u71 Z2007 71),Z3335⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z5304 u120 120),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z7197,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2255,Z3644⟩,⟨⟨(R u107 Z535 107),(R (R (R Z5625 u32 32) u96 96) u112 112),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R Z1389 u92 92) u123 123),Z7587,(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,(R Z2585 u18 18),Z3868⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z6731,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,(R u36 Z1821 36),(R u62 Z2787 62),Z4769⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5124 u32 32) u96 96) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z975 28),Z6924,(R u28 Z975 28),(R u28 Z975 28)⟩,Z2044,Z3428⟩,⟨⟨(R u71 Z368 71),(R Z5375 u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1167 71),Z7268,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2339,Z3707⟩,⟨⟨(R u28 Z565 28),(R Z5710 u112 112),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1484,Z7700,Z1484,Z1484⟩,Z2645,(R (R Z3999 u32 32) u96 96)⟩,⟨⟨(R u71 Z740 71),Z6763,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u36 Z1837 36),(R (R Z2876 u120 120) u127 127),(R (R Z4833 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5187 u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1006,Z6976,Z1006,Z1006⟩,(R u121 Z2119 121),Z3501⟩,⟨⟨(R u65 Z431 65),(R Z5457 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1220,Z7339,Z1220,Z1220⟩,Z2401,Z3762⟩,⟨⟨Z599,Z5764,Z599,Z599⟩,⟨(R u63 Z1568 63),Z7780,(R u63 Z1568 63),(R u63 Z1568 63)⟩,(R u36 Z2672 36),(R (R Z4371 u32 32) u96 96)⟩,⟨⟨(R (R Z808 u96 96) u112 112),Z6816,(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,(R (R Z1920 u69 69) u97 97),(R u57 Z2939 57),Z4894⟩⟩,⟨⟨⟨(R u7 Z308 7),Z5262,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1060,Z7061,Z1060,Z1060⟩,(R (R Z2187 u110 110) u122 122),Z3550⟩,⟨⟨Z485,(R (R (R Z5518 u32 32) u96 96) u120 120),Z485,Z485⟩,⟨(R u121 Z1279 121),Z7443,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2507,Z3823⟩,⟨⟨(R Z650 u69 69),(R (R Z5847 u112 112) u120 120),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u36 Z1723 36),Z7823,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R Z2743 u61 61),(R (R Z4663 u112 112) u120 120)⟩,⟨⟨(R u82 Z894 82),Z6862,(R u82 Z894 82),(R u82 Z894 82)⟩,(R (R Z1971 u110 110) u118 118),(R u128 (R u124 Z3114 124) 128),(R (R Z4983 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5089 u32 32) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z947,Z6897,Z947,Z947⟩,(R u71 Z2016 71),Z3357⟩,⟨⟨(R u7 Z340 7),(R (R Z5341 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1137 7),Z7216,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u107 Z2272 107),Z3651⟩,⟨⟨(R u28 Z549 28),(R (R (R Z5629 u32 32) u96 96) u120 120),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1396 28),Z7605,(R u28 Z1396 28),(R u28 Z1396 28)⟩,(R u82 Z2602 82),Z3876⟩,⟨⟨(R u7 Z710 7),Z6743,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u36 Z1825 36),Z2825,Z4793⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5145 u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z979 28),Z6928,(R u28 Z979 28),(R u28 Z979 28)⟩,Z2054,Z3447⟩,⟨⟨Z387,Z5393,Z387,Z387⟩,⟨(R u71 Z1174 71),Z7278,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2346 u110 110) u125 125),Z3713⟩,⟨⟨Z576,(R Z5714 u120 120),Z576,Z576⟩,⟨(R (R Z1496 u94 94) u125 125),Z7707,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2652,(R Z4038 u120 120)⟩,⟨⟨(R u71 Z748 71),Z6785,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u36 Z1843 36),Z2885,(R Z4852 u112 112)⟩⟩,⟨⟨⟨Z267,(R (R Z5209 u32 32) u96 96),Z267,Z267⟩,⟨Z1015,Z7005,Z1015,Z1015⟩,Z2136,Z3510⟩,⟨⟨Z453,(R Z5470 u120 120),Z453,Z453⟩,⟨(R (R Z1233 u96 96) u120 120),Z7344,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,(R Z2423 u43 43),Z3778⟩,⟨⟨Z625,(R (R Z5771 u112 112) u120 120),Z625,Z625⟩,⟨Z1590,Z7789,Z1590,Z1590⟩,Z2679,(R (R Z4437 u32 32) u96 96)⟩,⟨⟨(R u1 Z823 1),Z6835,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1925,(R u57 Z2947 57),Z4911⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5273,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1072 u69 69),Z7073,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u107 Z2222 107),Z3585⟩,⟨⟨(R Z491 u66 66),(R (R Z5600 u32 32) u96 96),(R Z491 u66 66),(R Z491 u66 66)⟩,⟨(R u28 Z1300 28),Z7458,(R u28 Z1300 28),(R u28 Z1300 28)⟩,(R u57 Z2518 57),Z3827⟩,⟨⟨Z654,(R Z5863 u120 120),Z654,Z654⟩,⟨Z1755,Z7844,Z1755,Z1755⟩,Z2761,Z4736⟩,⟨⟨(R u82 Z901 82),Z6869,(R u82 Z901 82),(R u82 Z901 82)⟩,(R (R Z1976 u110 110) u118 118),(R u62 Z3192 62),(R (R Z4987 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5102 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z956,Z6909,Z956,Z956⟩,(R u71 Z2022 71),Z3385⟩,⟨⟨(R u7 Z344 7),(R (R Z5346 u32 32) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1145 7),Z7244,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2310,Z3663⟩,⟨⟨(R u28 Z554 28),(R (R (R (R Z5635 u32 32) u96 96) u112 112) u120 120),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R (R u28 Z1416 28) u32 32) u60 60),Z7623,(R (R (R u28 Z1416 28) u32 32) u60 60),(R (R (R u28 Z1416 28) u32 32) u60 60)⟩,Z2620,Z3880⟩,⟨⟨(R u7 Z719 7),Z6753,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u36 Z1829 36),(R u63 Z2836 63),Z4803⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z5165 u112 112),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z989,Z6938,Z989,Z989⟩,(R (R Z2080 u112 112) u120 120),Z3456⟩,⟨⟨(R u65 Z415 65),(R (R Z5433 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1195,Z7298,Z1195,Z1195⟩,(R u62 Z2356 62),Z3737⟩,⟨⟨Z583,(R Z5734 u112 112),Z583,Z583⟩,⟨(R u62 Z1507 62),Z7728,(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R Z2661 u123 123),(R Z4177 u120 120)⟩,⟨⟨Z771,Z6790,Z771,Z771⟩,Z1893,Z2894,Z4862⟩⟩,⟨⟨⟨Z293,(R (R Z5237 u32 32) u96 96),Z293,Z293⟩,⟨Z1044,Z7026,Z1044,Z1044⟩,Z2159,Z3524⟩,⟨⟨Z469,(R Z5496 u120 120),Z469,Z469⟩,⟨(R u57 Z1248 57),Z7389,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2456,Z3784⟩,⟨⟨Z631,(R Z5780 u120 120),Z631,Z631⟩,⟨(R (R Z1602 u96 96) u127 127),Z7798,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,Z2696,(R (R (R Z4443 u32 32) u96 96) u112 112)⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z6851,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,Z1937,(R u121 Z2963 121),Z4927⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z5289 u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1076,Z7078,Z1076,Z1076⟩,(R u107 Z2233 107),Z3594⟩,⟨⟨(R Z515 u43 43),(R (R Z5604 u32 32) u96 96),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1341,Z7472,Z1341,Z1341⟩,(R u121 Z2544 121),Z3831⟩,⟨⟨Z676,Z6513,Z676,Z676⟩,(R (R Z1763 u66 66) u97 97),(R (R Z2769 u118 118) u125 125),Z4753⟩,⟨⟨(R u82 (R Z911 u66 66) 82),Z6880,(R u82 (R Z911 u66 66) 82),(R u82 (R Z911 u66 66) 82)⟩,(R u7 Z1986 7),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z5009 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z967,Z6919,Z967,Z967⟩,(R u36 Z2036 36),Z3422⟩,⟨⟨(R u71 Z364 71),Z5363,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1158 71),Z7264,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2320 u61 61),Z3674⟩,⟨⟨(R u28 Z560 28),(R (R Z5643 u32 32) u96 96),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1469 u61 61),Z7656,(R Z1469 u61 61),(R Z1469 u61 61)⟩,Z2635,Z3884⟩,⟨⟨(R u7 Z725 7),Z6759,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u36 Z1833 36),(R (R Z2872 u120 120) u127 127),(R (R Z4828 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R (R Z5175 u112 112) u120 120),(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨(R u82 Z999 82),Z6942,(R u82 Z999 82),(R u82 Z999 82)⟩,(R u57 Z2089 57),Z3472⟩,⟨⟨(R u65 Z424 65),(R (R Z5438 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1205,Z7303,Z1205,Z1205⟩,(R u62 Z2364 62),Z3754⟩,⟨⟨(R Z595 u92 92),(R Z5740 u120 120),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u62 Z1519 62),Z7772,(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2666,(R Z4226 u112 112)⟩,⟨⟨Z795,Z6810,Z795,Z795⟩,Z1899,(R Z2902 u64 64),(R Z4883 u112 112)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z5242 u32 32) u96 96),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1053,Z7048,Z1053,Z1053⟩,Z2171,Z3534⟩,⟨⟨Z476,(R (R (R Z5514 u32 32) u96 96) u112 112),Z476,Z476⟩,⟨(R u121 Z1271 121),Z7435,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2472,Z3801⟩,⟨⟨Z644,(R Z5832 u120 120),Z644,Z644⟩,⟨(R u1 Z1663 1),Z7810,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2719,(R (R Z4455 u32 32) u96 96)⟩,⟨⟨(R u65 Z854 65),Z6857,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1950,(R u62 (R u57 Z2972 57) 62),(R (R Z4953 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z329 71),Z5298,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1101 u18 18),Z7165,(R Z1101 u18 18),(R Z1101 u18 18)⟩,(R (R u107 Z2240 107) u123 123),Z3610⟩,⟨⟨(R u107 Z523 107),(R (R Z5611 u32 32) u96 96),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u28 Z1350 28),Z7579,(R u28 Z1350 28),(R u28 Z1350 28)⟩,Z2560,Z3840⟩,⟨⟨Z683,Z6716,Z683,Z683⟩,(R u107 Z1808 107),(R u62 Z2780 62),Z4763⟩,⟨⟨(R u82 (R Z916 u66 66) 82),Z6888,(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,(R u7 Z1993 7),Z3318,(R Z5036 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5078,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z942,Z6894,Z942,Z942⟩,(R u71 Z2010 71),Z3351⟩,⟨⟨Z334,(R Z5307 u120 120),Z334,Z334⟩,⟨Z1129,Z7198,Z1129,Z1129⟩,(R u36 Z2257 36),Z3645⟩,⟨⟨(R u107 Z538 107),(R (R Z5626 u32 32) u96 96),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R Z1390 u92 92) u123 123),Z7601,(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,(R Z2586 u18 18),Z3873⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z6732,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,(R u36 Z1822 36),(R u62 Z2789 62),(R (R Z4771 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5138,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z976,Z6925,Z976,Z976⟩,(R u36 Z2047 36),Z3430⟩,⟨⟨(R u71 Z369 71),Z5376,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1169 71),Z7270,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2342 u110 110) u125 125),Z3708⟩,⟨⟨(R u28 Z566 28),Z5711,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1485,Z7701,Z1485,Z1485⟩,Z2646,(R Z4021 u112 112)⟩,⟨⟨(R u71 Z742 71),Z6764,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u36 Z1838 36),(R Z2877 u127 127),(R (R Z4834 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5195 u32 32) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u82 Z1008 82),Z6979,(R u82 Z1008 82),(R u82 Z1008 82)⟩,(R u121 (R u107 Z2121 107) 121),Z3503⟩,⟨⟨Z436,(R Z5466 u112 112),Z436,Z436⟩,⟨(R Z1229 u96 96),Z7340,(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R u63 Z2404 63),Z3763⟩,⟨⟨Z609,(R Z5768 u112 112),Z609,Z609⟩,⟨(R u63 Z1571 63),Z7781,(R u63 Z1571 63),(R u63 Z1571 63)⟩,Z2673,Z4407⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z6825,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,(R (R Z1922 u69 69) u97 97),(R u57 Z2940 57),(R Z4895 u120 120)⟩⟩,⟨⟨⟨(R u7 Z309 7),Z5264,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1062,Z7063,Z1062,Z1062⟩,(R u107 Z2217 107),Z3566⟩,⟨⟨(R Z487 u66 66),(R (R Z5569 u112 112) u120 120),(R Z487 u66 66),(R Z487 u66 66)⟩,⟨(R u121 Z1280 121),Z7454,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u57 Z2509 57),Z3824⟩,⟨⟨(R Z651 u69 69),Z5853,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u36 Z1724 36),Z7825,(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R Z2744 u61 61),Z4679⟩,⟨⟨(R u82 Z895 82),Z6864,(R u82 Z895 82),(R u82 Z895 82)⟩,(R Z1973 u118 118),(R u124 (R (R (R Z3121 u92 92) u122 122) u123 123) 124),(R (R (R Z4984 u32 32) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5092,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z948,Z6898,Z948,Z948⟩,(R u71 Z2018 71),Z3375⟩,⟨⟨(R u7 Z341 7),(R (R Z5342 u32 32) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1139 7),Z7223,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u124 (R u107 Z2278 107) 124),Z3653⟩,⟨⟨Z551,(R (R (R Z5632 u32 32) u96 96) u112 112),Z551,Z551⟩,⟨(R u28 Z1397 28),Z7607,(R u28 Z1397 28),(R u28 Z1397 28)⟩,(R (R Z2607 u118 118) u122 122),Z3877⟩,⟨⟨(R u7 Z713 7),Z6744,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u36 Z1826 36),Z2826,(R Z4796 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5150 u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z980,Z6929,Z980,Z980⟩,(R (R (R Z2077 u100 100) u112 112) u120 120),Z3449⟩,⟨⟨(R u1 Z389 1),(R Z5409 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1175 71),Z7283,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2347 u125 125),Z3715⟩,⟨⟨Z577,(R Z5725 u112 112),Z577,Z577⟩,⟨(R (R Z1497 u94 94) u125 125),Z7708,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2655,(R (R Z4070 u32 32) u96 96)⟩,⟨⟨(R u71 Z749 71),Z6786,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u36 Z1844 36),Z2888,(R Z4856 u120 120)⟩⟩,⟨⟨⟨Z268,(R Z5219 u120 120),Z268,Z268⟩,⟨(R Z1021 u92 92),Z7016,(R Z1021 u92 92),(R Z1021 u92 92)⟩,Z2141,Z3515⟩,⟨⟨Z456,(R Z5488 u112 112),Z456,Z456⟩,⟨(R (R Z1234 u96 96) u120 120),Z7350,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,(R u107 Z2438 107),Z3780⟩,⟨⟨Z626,Z5774,Z626,Z626⟩,⟨Z1591,Z7791,Z1591,Z1591⟩,(R u36 Z2682 36),(R (R Z4438 u32 32) u96 96)⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z6837,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,Z1928,(R (R u57 Z2948 57) u61 61),(R Z4914 u112 112)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z5274 u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1073 u69 69),Z7074,(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R u107 Z2224 107),Z3586⟩,⟨⟨(R Z492 u66 66),(R (R (R Z5601 u32 32) u96 96) u112 112),(R Z492 u66 66),(R Z492 u66 66)⟩,⟨(R Z1313 u18 18),Z7459,(R Z1313 u18 18),(R Z1313 u18 18)⟩,(R u121 Z2535 121),Z3828⟩,⟨⟨Z657,Z6313,Z657,Z657⟩,⟨(R (R (R Z1760 u66 66) u97 97) u100 100),Z7845,(R (R (R Z1760 u66 66) u97 97) u100 100),(R (R (R Z1760 u66 66) u97 97) u100 100)⟩,Z2764,(R (R Z4738 u32 32) u96 96)⟩,⟨⟨(R u82 Z903 82),Z6874,(R u82 Z903 82),(R u82 Z903 82)⟩,Z1977,(R u62 Z3193 62),(R (R (R Z4988 u32 32) u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5116 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z958,Z6911,Z958,Z958⟩,(R u71 Z2023 71),Z3386⟩,⟨⟨(R u71 Z361 71),(R (R Z5347 u32 32) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1146 7),Z7246,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2316 u61 61),Z3665⟩,⟨⟨Z555,(R (R Z5638 u32 32) u96 96),Z555,Z555⟩,⟨(R (R (R u28 Z1419 28) u32 32) u60 60),Z7625,(R (R (R u28 Z1419 28) u32 32) u60 60),(R (R (R u28 Z1419 28) u32 32) u60 60)⟩,Z2623,Z3881⟩,⟨⟨(R u7 Z720 7),Z6755,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u36 Z1830 36),Z2848,(R Z4806 u112 112)⟩⟩,⟨⟨⟨Z162,Z5167,Z162,Z162⟩,⟨(R u28 Z990 28),Z6939,(R u28 Z990 28),(R u28 Z990 28)⟩,(R (R (R Z2081 u100 100) u112 112) u120 120),Z3458⟩,⟨⟨(R u65 Z418 65),(R (R Z5435 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1198,Z7299,Z1198,Z1198⟩,(R u62 Z2358 62),Z3738⟩,⟨⟨Z587,(R (R Z5735 u112 112) u120 120),Z587,Z587⟩,⟨(R u62 Z1509 62),Z7729,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R Z2663 u123 123),(R Z4179 u120 120)⟩,⟨⟨(R Z779 u32 32),Z6791,(R Z779 u32 32),(R Z779 u32 32)⟩,Z1894,Z2897,Z4863⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z5239 u32 32) u96 96),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1046,Z7029,Z1046,Z1046⟩,Z2161,Z3525⟩,⟨⟨Z470,Z5499,Z470,Z470⟩,⟨(R u121 Z1265 121),Z7396,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2459,Z3786⟩,⟨⟨Z632,(R Z5783 u120 120),Z632,Z632⟩,⟨(R (R Z1603 u96 96) u127 127),Z7799,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,(R u124 Z2701 124),(R (R Z4446 u32 32) u96 96)⟩,⟨⟨(R u65 Z849 65),Z6852,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1945,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R Z4939 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z5292 u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1078,Z7080,Z1078,Z1078⟩,(R (R u107 Z2236 107) u123 123),Z3595⟩,⟨⟨(R Z517 u43 43),(R (R (R Z5605 u32 32) u96 96) u120 120),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u28 Z1346 28),Z7481,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u121 Z2548 121),Z3833⟩,⟨⟨Z677,Z6697,Z677,Z677⟩,(R (R Z1764 u66 66) u100 100),(R (R Z2770 u118 118) u125 125),(R (R Z4755 u32 32) u96 96)⟩,⟨⟨(R u82 (R Z913 u66 66) 82),Z6884,(R u82 (R Z913 u66 66) 82),(R u82 (R Z913 u66 66) 82)⟩,(R u7 Z1987 7),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z5014 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5121 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z968,Z6920,Z968,Z968⟩,Z2038,Z3424⟩,⟨⟨(R u71 Z365 71),(R Z5366 u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1161 71),Z7265,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2332,Z3675⟩,⟨⟨(R u28 Z562 28),(R (R (R Z5644 u32 32) u96 96) u120 120),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R Z1470 u61 61),Z7657,(R Z1470 u61 61),(R Z1470 u61 61)⟩,Z2640,Z3885⟩,⟨⟨(R u71 Z733 71),Z6760,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u36 Z1834 36),(R (R Z2873 u120 120) u127 127),(R (R Z4830 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z5178,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨(R u82 Z1000 82),Z6965,(R u82 Z1000 82),(R u82 Z1000 82)⟩,(R u57 Z2091 57),Z3473⟩,⟨⟨(R u65 Z427 65),(R (R Z5439 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1206 u32 32),Z7328,(R Z1206 u32 32),(R Z1206 u32 32)⟩,(R u62 Z2365 62),Z3756⟩,⟨⟨(R Z596 u92 92),(R Z5761 u112 112),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u62 Z1520 62),Z7774,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2667,(R (R Z4263 u32 32) u96 96)⟩,⟨⟨(R Z805 u96 96),Z6811,(R Z805 u96 96),(R Z805 u96 96)⟩,Z1900,(R Z2904 u64 64),(R Z4885 u112 112)⟩⟩,⟨⟨⟨(R u7 Z302 7),(R (R Z5243 u32 32) u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1054,Z7049,Z1054,Z1054⟩,Z2177,Z3545⟩,⟨⟨Z478,(R (R Z5515 u32 32) u96 96),Z478,Z478⟩,⟨(R u121 Z1274 121),Z7439,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2475 u64 64),Z3803⟩,⟨⟨(R Z646 u69 69),(R (R Z5840 u112 112) u120 120),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u1 Z1666 1),Z7812,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2735,(R (R (R Z4457 u32 32) u96 96) u120 120)⟩,⟨⟨(R u65 Z856 65),Z6858,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1951,(R u63 (R u57 Z3029 57) 63),(R (R Z4966 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5299,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1102 u18 18),Z7172,(R Z1102 u18 18),(R Z1102 u18 18)⟩,(R (R u107 Z2241 107) u123 123),Z3611⟩,⟨⟨Z525,(R (R Z5612 u32 32) u96 96),Z525,Z525⟩,⟨Z1358,Z7584,Z1358,Z1358⟩,Z2581,Z3854⟩,⟨⟨(R Z699 u94 94),Z6723,(R Z699 u94 94),(R Z699 u94 94)⟩,(R (R Z1814 u97 97) u100 100),(R u62 Z2781 62),Z4764⟩,⟨⟨Z917,Z6889,Z917,Z917⟩,(R u7 Z1995 7),Z3322,(R (R Z5039 u112 112) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5080,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z943,Z6895,Z943,Z943⟩,(R u71 Z2012 71),Z3353⟩,⟨⟨(R u7 Z335 7),(R (R Z5314 u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1132 7),Z7199,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u36 Z2260 36),Z3647⟩,⟨⟨Z540,(R (R Z5627 u32 32) u96 96),Z540,Z540⟩,⟨(R (R Z1391 u92 92) u123 123),Z7603,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,(R u82 Z2590 82),Z3874⟩,⟨⟨Z705,Z6733,Z705,Z705⟩,(R u36 Z1823 36),(R u62 Z2790 62),Z4774⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5141 u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z977,Z6926,Z977,Z977⟩,(R u36 Z2048 36),Z3443⟩,⟨⟨(R u71 Z370 71),Z5378,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1171 71),Z7273,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R Z2344 u110 110) u125 125),Z3710⟩,⟨⟨Z573,Z5712,Z573,Z573⟩,⟨Z1487,Z7702,Z1487,Z1487⟩,Z2649,(R Z4022 u112 112)⟩,⟨⟨(R u71 Z745 71),Z6775,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u36 Z1839 36),Z2882,(R (R (R Z4835 u32 32) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5197,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u82 Z1009 82),Z6981,(R u82 Z1009 82),(R u82 Z1009 82)⟩,(R u121 (R u107 Z2125 107) 121),Z3505⟩,⟨⟨Z440,Z5467,Z440,Z440⟩,⟨(R (R Z1230 u96 96) u120 120),Z7341,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,(R u63 Z2409 63),Z3775⟩,⟨⟨Z615,(R Z5769 u112 112),Z615,Z615⟩,⟨(R u63 Z1572 63),Z7787,(R u63 Z1572 63),(R u63 Z1572 63)⟩,(R u36 Z2676 36),(R (R Z4427 u32 32) u96 96)⟩,⟨⟨(R (R Z810 u96 96) u112 112),Z6831,(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,(R (R Z1923 u69 69) u97 97),(R u57 Z2945 57),(R Z4898 u120 120)⟩⟩,⟨⟨⟨(R u7 Z310 7),(R Z5265 u120 120),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1067,Z7064,Z1067,Z1067⟩,(R u107 Z2219 107),Z3570⟩,⟨⟨(R Z488 u66 66),(R Z5574 u120 120),(R Z488 u66 66),(R Z488 u66 66)⟩,⟨Z1282,Z7456,Z1282,Z1282⟩,(R u57 Z2512 57),Z3825⟩,⟨⟨Z652,(R Z5854 u120 120),Z652,Z652⟩,⟨(R u36 Z1726 36),Z7828,(R u36 Z1726 36),(R u36 Z1726 36)⟩,Z2757,(R Z4711 u120 120)⟩,⟨⟨(R u82 Z897 82),Z6865,(R u82 Z897 82),(R u82 Z897 82)⟩,(R (R Z1974 u110 110) u118 118),(R u62 Z3189 62),(R (R Z4985 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5095 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z950,Z6899,Z950,Z950⟩,(R u71 Z2019 71),Z3382⟩,⟨⟨(R u7 Z342 7),(R (R Z5344 u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1141 7),Z7225,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u124 Z2284 124),Z3654⟩,⟨⟨(R u28 Z552 28),(R (R (R Z5633 u32 32) u96 96) u112 112),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 Z1402 28),Z7608,(R u28 Z1402 28),(R u28 Z1402 28)⟩,Z2613,Z3878⟩,⟨⟨(R u7 Z714 7),Z6749,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u36 Z1827 36),(R u63 Z2827 63),(R (R Z4800 u32 32) u96 96)⟩⟩,⟨⟨⟨Z141,Z5151,Z141,Z141⟩,⟨(R u28 Z987 28),Z6931,(R u28 Z987 28),(R u28 Z987 28)⟩,(R (R Z2078 u100 100) u112 112),Z3451⟩,⟨⟨(R u1 Z392 1),(R (R Z5418 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1182,Z7285,Z1182,Z1182⟩,(R u62 Z2351 62),Z3733⟩,⟨⟨Z579,(R Z5732 u112 112),Z579,Z579⟩,⟨(R (R Z1498 u94 94) u125 125),Z7714,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2658,(R (R Z4071 u32 32) u96 96)⟩,⟨⟨(R u71 Z751 71),Z6788,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1871,Z2890,Z4860⟩⟩,⟨⟨⟨Z287,(R (R Z5222 u32 32) u96 96),Z287,Z287⟩,⟨Z1023,Z7022,Z1023,Z1023⟩,Z2145,Z3519⟩,⟨⟨Z459,(R Z5490 u112 112),Z459,Z459⟩,⟨(R u57 Z1239 57),Z7365,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u107 Z2440 107),Z3782⟩,⟨⟨Z628,(R Z5776 u120 120),Z628,Z628⟩,⟨(R Z1600 u96 96),Z7792,(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R u36 Z2685 36),(R (R Z4439 u32 32) u96 96)⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z6848,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,Z1931,(R u121 Z2961 121),Z4921⟩⟩,⟨⟨⟨(R u71 Z319 71),Z5286,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1074 u69 69),Z7075,(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R u107 Z2226 107),Z3589⟩,⟨⟨Z493,(R (R Z5602 u32 32) u96 96),Z493,Z493⟩,⟨(R u82 Z1322 82),Z7466,(R u82 Z1322 82),(R u82 Z1322 82)⟩,(R u121 Z2538 121),Z3829⟩,⟨⟨Z663,Z6329,Z663,Z663⟩,⟨(R (R (R Z1761 u66 66) u97 97) u100 100),Z7850,(R (R (R Z1761 u66 66) u97 97) u100 100),(R (R (R Z1761 u66 66) u97 97) u100 100)⟩,(R (R Z2766 u118 118) u125 125),Z4745⟩,⟨⟨(R u82 Z905 82),Z6876,(R u82 Z905 82),(R u82 Z905 82)⟩,(R u7 Z1981 7),(R (R u62 (R Z3194 u61 61) 62) u64 64),Z5002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5117 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z964,Z6912,Z964,Z964⟩,Z2030,Z3388⟩,⟨⟨(R u71 Z362 71),(R (R Z5348 u32 32) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1148 7),Z7261,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R Z2318 u61 61),Z3670⟩,⟨⟨(R u28 Z556 28),(R (R Z5639 u32 32) u96 96),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1447,Z7628,Z1447,Z1447⟩,Z2632,Z3882⟩,⟨⟨(R u7 Z722 7),Z6756,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u36 Z1831 36),Z2863,(R (R Z4813 u32 32) u96 96)⟩⟩,⟨⟨⟨Z184,Z5168,Z184,Z184⟩,⟨(R Z993 u18 18),Z6940,(R Z993 u18 18),(R Z993 u18 18)⟩,(R (R (R Z2082 u100 100) u112 112) u120 120),Z3469⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5436 u32 32) u96 96) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1201,Z7300,Z1201,Z1201⟩,(R u62 Z2360 62),Z3739⟩,⟨⟨Z590,Z5738,Z590,Z590⟩,⟨(R u62 Z1510 62),Z7769,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R Z2664 u123 123),(R (R Z4202 u32 32) u96 96)⟩,⟨⟨(R Z783 u32 32),Z6807,(R Z783 u32 32),(R Z783 u32 32)⟩,Z1895,(R Z2899 u64 64),(R Z4865 u120 120)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R (R Z5240 u32 32) u96 96) u112 112),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1049,Z7038,Z1049,Z1049⟩,Z2162,Z3531⟩,⟨⟨Z472,(R Z5503 u120 120),Z472,Z472⟩,⟨(R u121 Z1268 121),Z7419,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2461,Z3787⟩,⟨⟨Z635,(R Z5825 u120 120),Z635,Z635⟩,⟨(R (R Z1604 u96 96) u127 127),Z7801,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,(R u124 Z2707 124),(R (R Z4447 u32 32) u96 96)⟩,⟨⟨(R u65 Z851 65),Z6854,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1948,(R u62 (R u57 Z2970 57) 62),Z4946⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z5294 u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1098 u18 18),Z7081,(R Z1098 u18 18),(R Z1098 u18 18)⟩,(R (R u107 Z2238 107) u123 123),Z3596⟩,⟨⟨(R Z518 u43 43),(R (R Z5609 u32 32) u96 96),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u28 Z1347 28),Z7482,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u121 Z2551 121),Z3835⟩,⟨⟨Z679,Z6713,Z679,Z679⟩,Z1765,(R u62 Z2774 62),(R Z4761 u112 112)⟩,⟨⟨(R u82 (R Z914 u66 66) 82),Z6885,(R u82 (R Z914 u66 66) 82),(R u82 (R Z914 u66 66) 82)⟩,(R u7 Z1990 7),(R (R u63 (R Z3234 u61 61) 63) u64 64),Z5015⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5122 u32 32) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z969,Z6921,Z969,Z969⟩,(R u36 Z2041 36),Z3425⟩,⟨⟨(R u71 Z366 71),(R Z5370 u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1163 71),Z7266,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2334,Z3677⟩,⟨⟨(R u28 Z563 28),(R (R (R Z5647 u32 32) u96 96) u120 120),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R Z1472 u61 61),Z7684,(R Z1472 u61 61),(R Z1472 u61 61)⟩,Z2642,Z3886⟩,⟨⟨(R u71 Z736 71),Z6761,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u36 Z1835 36),(R Z2874 u120 120),(R (R (R Z4831 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z5183,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,⟨Z1002,Z6967,Z1002,Z1002⟩,(R u121 (R u107 Z2112 107) 121),Z3498⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5440 u32 32) u96 96) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1207 u32 32),Z7332,(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R u62 Z2367 62),Z3758⟩,⟨⟨(R Z597 u92 92),Z5762,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1553,Z7777,Z1553,Z1553⟩,(R u36 Z2669 36),(R (R Z4319 u32 32) u96 96)⟩,⟨⟨(R Z806 u112 112),Z6813,(R Z806 u112 112),(R Z806 u112 112)⟩,Z1905,(R u57 Z2935 57),(R (R Z4886 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R (R Z5244 u32 32) u96 96) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1056,Z7059,Z1056,Z1056⟩,(R (R Z2183 u110 110) u122 122),Z3546⟩,⟨⟨Z479,(R (R Z5516 u32 32) u96 96),Z479,Z479⟩,⟨(R u121 Z1276 121),Z7440,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2477 u64 64),Z3805⟩,⟨⟨(R Z647 u69 69),(R Z5843 u112 112),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u1 Z1672 1),Z7813,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2740 u61 61),(R (R (R Z4459 u32 32) u96 96) u120 120)⟩,⟨⟨(R u82 Z891 82),Z6859,(R u82 Z891 82),(R u82 Z891 82)⟩,Z1954,(R u63 (R u57 Z3031 57) 63),(R (R Z4980 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z5300 u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u82 Z1103 82),Z7193,(R u82 Z1103 82),(R u82 Z1103 82)⟩,Z2242,Z3613⟩,⟨⟨(R u107 Z526 107),(R (R Z5613 u32 32) u96 96),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1378,Z7585,Z1378,Z1378⟩,(R Z2582 u18 18),Z3861⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z6725,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,(R u36 Z1819 36),(R u62 Z2783 62),(R Z4765 u120 120)⟩,⟨⟨Z926,Z6890,Z926,Z926⟩,(R u7 Z1996 7),Z3326,(R (R Z5060 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24655 ok24655)
