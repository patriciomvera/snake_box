import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s42381 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506485) (lf 57349) (lf 57349)) (node (lf 12819095707) (lf 83569594925080) (lf 12819095707) (lf 12819095707)) (node (lf 141300197744801) (lf 9150566957436944203852) (lf 141300197744801) (lf 141300197744801)) (node (lf 53332287299617) (lf 8191048000041778364428) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 110511187435657) (lf 3514795) (lf 110511187435657) (lf 110511187435657)) (node (lf 10847144907794660253702) (lf 136347495333928) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 15638012103) (lf 134702523547656) (lf 15638012103) (lf 15638012103)) (node (lf 15638249672) (lf 7674611227969055965204) (lf 15638249672) (lf 15638249672))) (node (node (lf 5436088337) (lf 3489988619) (lf 5436088337) (lf 5436088337)) (node (lf 1433647) (lf 116559775957036) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 134702523875376) (lf 16040845519) (lf 16040845519)) (node (lf 8523817079) (lf 828755800662294560) (lf 8523817079) (lf 8523817079))) (node (node (lf 101715094462613) (lf 102261292744715) (lf 101715094462613) (lf 101715094462613)) (node (lf 104465551376534) (lf 8265060181606887161914) (lf 104465551376534) (lf 104465551376534)) (node (lf 12691900407449987383320) (lf 6125057697579801018376) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3178765) (lf 1044936279760633894) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1204357) (lf 3440961) (lf 1204357) (lf 1204357)) (node (lf 15100813471) (lf 8264979098121896673304) (lf 15100813471) (lf 15100813471)) (node (lf 1663171) (lf 9371927890719907987540) (lf 1663171) (lf 1663171)) (node (lf 1859683) (lf 6494019602851450667020) (lf 1859683) (lf 1859683))) (node (node (lf 9887652990688889487364) (lf 3359091) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 10920940892388331929636) (lf 112156897542184) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 13893214411) (lf 134699570364428) (lf 13893214411) (lf 13893214411)) (node (lf 129757540335786) (lf 720658409657204758) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1812127763) (lf 1105960) (lf 1812127763) (lf 1812127763)) (node (lf 12819226795) (lf 9372062976718496792620) (lf 12819226795) (lf 12819226795)) (node (lf 1008921229322191048) (lf 1103492972668338246) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1007725) (lf 7674593222366639472676) (lf 1007725) (lf 1007725))) (node (node (lf 10404368998033136959498) (lf 954875280248963148) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 855787295844221098) (lf 126456320278586) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1810525) (lf 747672310840082440) (lf 1810525) (lf 1810525)) (node (lf 3211543) (lf 936849889374634032) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1409359877) (lf 3457357) (lf 1409359877) (lf 1409359877)) (node (lf 2886000675) (lf 8265096191712208519192) (lf 2886000675) (lf 2886000675)) (node (lf 954875284611940484) (lf 9150593986731289870426) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 61029808136231) (lf 999900281742016524) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647185) (lf 3473789) (lf 647185) (lf 647185)) (node (lf 12550791339) (lf 1117015860944044072) (lf 12550791339) (lf 12550791339)) (node (lf 121510062301387) (lf 1103473178908606496) (lf 121510062301387) (lf 121510062301387)) (node (lf 17114718439) (lf 1044936278686892054) (lf 17114718439) (lf 17114718439))) (node (node (lf 14295408787) (lf 94567060504620) (lf 14295408787) (lf 14295408787)) (node (lf 864788446912544912) (lf 981896874993221684) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698569875) (lf 6272523563778688778248) (lf 14698569875) (lf 14698569875)) (node (lf 14093884496544902529118) (lf 8560081973902582349860) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14832328853) (lf 14630871130) (lf 14832328853) (lf 14832328853)) (node (lf 11732696719620923932718) (lf 136352327729216) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 1810637) (lf 8560145008904202862600) (lf 1810637) (lf 1810637)) (node (lf 3277089) (lf 1071965575314260038) (lf 3277089) (lf 3277089)))) (node (node (node (lf 188423) (lf 3342681) (lf 188423) (lf 188423)) (node (lf 55528357437477) (lf 139648178307096) (lf 55528357437477) (lf 55528357437477)) (node (lf 15503843527) (lf 15435874404) (lf 15503843527) (lf 15503843527)) (node (lf 1071984270166769830) (lf 675621313871790100) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 1302663) (lf 900803497686532120) (lf 1302663) (lf 1302663)) (node (lf 103915728511147) (lf 1144008871808237612) (lf 103915728511147) (lf 103915728511147)) (node (lf 7449747535) (lf 1103496268921569316) (lf 7449747535) (lf 7449747535)) (node (lf 811059) (lf 936849887898239002) (lf 811059) (lf 811059))) (node (node (lf 1302679) (lf 123154362794036) (lf 1302679) (lf 1302679)) (node (lf 11363716796102272647188) (lf 1035951066443415604) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14899888326) (lf 6493929528659879837704) (lf 14899888326) (lf 14899888326)) (node (lf 1157564758855778496) (lf 1044925280483475492) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1302559) (lf 139647305891940) (lf 1302559) (lf 1302559)) (node (lf 140200551866527) (lf 1035937872303915080) (lf 140200551866527) (lf 140200551866527)) (node (lf 140202833862863) (lf 7674512144379207122956) (lf 140202833862863) (lf 140202833862863)) (lf 3309867)))) (node (node (node (node (lf 548869) (lf 3440955) (lf 548869) (lf 548869)) (node (lf 14966841503) (lf 7084324427007554584600) (lf 14966841503) (lf 14966841503)) (node (lf 141300197695665) (lf 9150593979034708475980) (lf 141300197695665) (lf 141300197695665)) (node (lf 12986944727638820388896) (lf 6125039685380314759180) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 900803497552822404) (lf 3424613) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 15503581351) (lf 981886979388424232) (lf 15503581351) (lf 15503581351)) (node (lf 128106595147913) (lf 134699301928968) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040960227) (lf 936849887495585812) (lf 16040960227) (lf 16040960227))) (node (node (lf 11879456909) (lf 105557411561483) (lf 11879456909) (lf 11879456909)) (node (lf 7449485359) (lf 1008900881242652716) (lf 7449485359) (lf 7449485359)) (node (lf 53331750395977) (lf 1103496269726875696) (lf 53331750395977) (lf 53331750395977)) (node (lf 13872496543863466164312) (lf 909828290536620064) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 88520954912905) (lf 1116994971498381370) (lf 88520954912905) (lf 88520954912905)) (node (lf 136902151184537) (lf 9371864826031473524794) (lf 136902151184537) (lf 136902151184537)) (node (lf 104576584825608357357961242) (lf 7305649318299359805448) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293453) (lf 936839987864404006) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204359) (lf 3162439) (lf 1204359) (lf 1204359)) (node (lf 12953329817) (lf 864774698050256920) (lf 12953329817) (lf 12953329817)) (node (lf 14161600707) (lf 9371954912317672259668) (lf 14161600707) (lf 14161600707)) (node (lf 15504007331) (lf 7453250294686092181516) (lf 15504007331) (lf 15504007331))) (node (node (lf 9731940485) (lf 3408249) (lf 9731940485) (lf 9731940485)) (node (lf 1400875) (lf 981901273039798312) (lf 1400875) (lf 1400875)) (node (lf 14698537163) (lf 134702523645972) (lf 14698537163) (lf 14698537163)) (node (lf 7315693613) (lf 6493992586751244533782) (lf 7315693613) (lf 7315693613))) (node (node (lf 14161191059) (lf 94561490010123) (lf 14161191059) (lf 14161191059)) (node (lf 16040583343) (lf 102261292744756) (lf 16040583343) (lf 16040583343)) (node (lf 1008921229322158224) (lf 1103512763877933126) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2105581) (lf 6494019616045590200356) (lf 2105581) (lf 2105581))) (node (node (lf 14698143899) (lf 13690830859) (lf 14698143899) (lf 14698143899)) (node (lf 855786745484361882) (lf 8265060184905422045248) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510321749) (lf 828759097586614280) (lf 6510321749) (lf 6510321749)) (node (lf 3326231) (lf 7674701315354766327856) (lf 3326231) (lf 3326231)))) (node (node (node (lf 9463472261) (lf 3260753) (lf 9463472261) (lf 9463472261)) (node (lf 15235063971) (lf 9371900836136794882072) (lf 15235063971) (lf 15235063971)) (node (lf 116561924391044) (lf 136354072559706) (lf 116561924391044) (lf 116561924391044)) (node (lf 128108608643271) (lf 8560145011103226118156) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 385055) (lf 3383707) (lf 385055) (lf 385055)) (node (lf 26941055131685) (lf 139646433263656) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758980237) (lf 1103492970118201376) (lf 13758980237) (lf 13758980237)) (node (lf 17114718383) (lf 6272631660065350516762) (lf 17114718383) (lf 17114718383))) (node (node (lf 14295408773) (lf 1116987274648551468) (lf 14295408773) (lf 14295408773)) (node (lf 105564995960976) (lf 1144026463994478644) (lf 105564995960976) (lf 105564995960976)) (node (lf 12544308438262711230546) (lf 5534689829625983565832) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 141304358887647) (lf 1044936279626416164) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 12684894357) (lf 123152013983755) (lf 12684894357) (lf 12684894357)) (node (lf 106115691405487) (lf 112163608428616) (lf 106115691405487) (lf 106115691405487)) (node (lf 69825498701855) (lf 8560289124092278980616) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211559) (lf 999913478834339920) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1237127) (lf 3473755) (lf 1237127) (lf 1237127)) (node (lf 55528894341157) (lf 864785690750451752) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729796874311) (lf 17046683748) (lf 57729796874311) (lf 57729796874311)) (node (lf 57731273498697) (lf 6125057704176870785044) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1695903) (lf 1008889885857349643) (lf 1695903) (lf 1695903)) (node (lf 103915728511141) (lf 7822284272944942678060) (lf 103915728511141) (lf 103915728511141)) (node (lf 6375989319) (lf 1103512761596231716) (lf 6375989319) (lf 6375989319)) (node (lf 2007251) (lf 7674755346455666966554) (lf 2007251) (lf 2007251))) (node (node (lf 48929945346069) (lf 425995) (lf 48929945346069) (lf 48929945346069)) (node (lf 12416606359) (lf 819252) (lf 12416606359) (lf 12416606359)) (node (lf 122059885166742) (lf 6051225685288554807304) (lf 122059885166742) (lf 122059885166742)) (node (lf 3260675) (lf 828759099599880230) (lf 3260675) (lf 3260675))) (node (node (lf 6375612447) (lf 16644104312) (lf 6375612447) (lf 6375612447)) (node (lf 1581121) (lf 9150620998433449492552) (lf 1581121) (lf 1581121)) (node (lf 14967070879) (lf 8781316788803793485836) (lf 14967070879) (lf 14967070879)) (lf 3440941)))) (node (node (node (node (lf 286731) (lf 3211583) (lf 286731) (lf 286731)) (node (lf 35736342700049) (lf 94568200896536) (lf 35736342700049) (lf 35736342700049)) (node (lf 9445602264933595545776) (lf 126457528238156) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 141302345490593) (lf 720652912099065868) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 221195) (lf 3457383) (lf 221195) (lf 221195)) (node (lf 57727112241189) (lf 12885426216) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035209) (lf 1103463281961631756) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906463915) (lf 8191291198819703324692) (lf 15906463915) (lf 15906463915))) (node (node (lf 14026940553) (lf 116557292929064) (lf 14026940553) (lf 14026940553)) (node (lf 4228243495) (lf 1035922479141126188) (lf 4228243495) (lf 4228243495)) (node (lf 12396644407632502259728) (lf 1103512762401538096) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 141303956185273) (lf 855771896036704288) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 720660063086346376) (lf 105559827677195) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11585104751532957909034) (lf 9150539925943575281722) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 122610245066955) (lf 8191093033839028895752) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244303) (lf 7674638261661448142890) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335435) (lf 3293511) (lf 1335435) (lf 1335435)) (node (lf 15101075617) (lf 8265042148516679974936) (lf 15101075617) (lf 15101075617)) (node (lf 13758963907) (lf 1144030862041186388) (lf 13758963907) (lf 13758963907)) (node (lf 107598678076773038304280612) (lf 8560054939110678544396) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 11610988677) (lf 3506553) (lf 11610988677) (lf 11610988677)) (node (lf 10994520700901422022666) (lf 1117009263874179112) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 59928820162635) (lf 1103469879702585366) (lf 59928820162635) (lf 59928820162635)) (node (lf 15906480301) (lf 828753600967917590) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161240211) (lf 900814492802809900) (lf 14161240211) (lf 14161240211)) (node (lf 35737416622121) (lf 1116998268757737524) (lf 35737416622121) (lf 35737416622121)) (node (lf 1745107) (lf 1103512764146368586) (lf 1745107) (lf 1745107)) (node (lf 2007261) (lf 8560054952304818077732) (lf 2007261) (lf 2007261))) (node (node (lf 120409073901723) (lf 14228185172) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953559213) (lf 9150539929242110165056) (lf 12953559213) (lf 12953559213)) (node (lf 14832853205) (lf 792708307113869320) (lf 14832853205) (lf 14832853205)) (node (lf 3195163) (lf 8560226095687728234544) (lf 3195163) (lf 3195163)))) (node (node (node (lf 10000375941) (lf 3391829) (lf 10000375941) (lf 10000375941)) (node (lf 12013887651) (lf 123155503644696) (lf 12013887651) (lf 12013887651)) (node (lf 12027736542807803314182) (lf 15033204832) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 128108608413863) (lf 8781559983183671934988) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1187979) (lf 3539327) (lf 1187979) (lf 1187979)) (node (lf 59926403964965) (lf 1144050653250650152) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306155323533) (lf 1103475378200330276) (lf 130306155323533) (lf 130306155323533)) (node (lf 1007735) (lf 7453232287984164061210) (lf 1007735) (lf 1007735))) (node (node (lf 10256524826167014998022) (lf 102263641554996) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1532083) (lf 1035944469373550644) (lf 1532083) (lf 1532083)) (node (lf 12544308438262711230484) (lf 6493920521460625080328) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 140754602934462) (lf 7674737337554715590692) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 12684796045) (lf 15033524320) (lf 12684796045) (lf 12684796045)) (node (lf 12953575583) (lf 116561655005256) (lf 12953575583) (lf 12953575583)) (node (lf 12913288357382577569822) (lf 6051198665889813790732) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3326247) (lf 127555697705048) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40134926016521) (lf 3211615) (lf 40134926016521) (lf 40134926016521)) (node (lf 11074289796) (lf 94564711235624) (lf 11074289796) (lf 11074289796)) (node (lf 57729259986953) (lf 134705744666728) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731273269289) (lf 738671708655091732) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1140957193) (lf 10201653272) (lf 1140957193) (lf 1140957193)) (node (lf 103915460010125) (lf 9150449846254446313516) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448519) (lf 1103486373450989606) (lf 14027448519) (lf 14027448519)) (node (lf 1728691) (lf 6493992592248802672672) (lf 1728691) (lf 1728691))) (node (node (lf 18143619751945) (lf 139647037456436) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819259559) (lf 16643981364) (lf 12819259559) (lf 12819259559)) (node (lf 66526426865737) (lf 7453178234893030866952) (lf 66526426865737) (lf 66526426865737)) (node (lf 3514795) (lf 792724799788285990) (lf 3514795) (lf 3514795))) (node (node (lf 4228112407) (lf 17046683659) (lf 4228112407) (lf 4228112407)) (node (lf 175926222913568) (lf 8043735291414593568844) (lf 175926222913568) (lf 175926222913568)) (node (lf 17114587295) (lf 6493929530858903093260) (lf 17114587295) (lf 17114587295)) (lf 3211569)))) (node (node (node (node (lf 548899) (lf 3326271) (lf 548899) (lf 548899)) (node (lf 10625756967207516225552) (lf 10200973336) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 9445602263833815416992) (lf 8265123246295321624660) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1013431976714698912) (lf 8560027917512914272268) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1269899) (lf 3285391) (lf 1269899) (lf 1269899)) (node (lf 26940786647049) (lf 13422362664) (lf 26940786647049) (lf 26940786647049)) (node (lf 12175202411205714526218) (lf 134702523580428) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15235375275) (lf 6272586621870053474326) (lf 15235375275) (lf 15235375275))) (node (node (lf 7674638256168252833928) (lf 6711214091) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879702695) (lf 126455380754476) (lf 11879702695) (lf 11879702695)) (node (lf 123709085556937) (lf 134705745166440) (lf 123709085556937) (lf 123709085556937)) (node (lf 1153058410180968632) (lf 6494001601647080685604) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 828750302635262088) (lf 1008916274136809479) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 105015911276715) (lf 123157785346106) (lf 105015911276715) (lf 105015911276715)) (node (lf 999920078253867210) (lf 828753600028393480) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3178773) (lf 936849888971980842) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597603) (lf 3162443) (lf 1597603) (lf 1597603)) (node (lf 8265006124671624741008) (lf 9371846792941266337816) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 13758963845) (lf 139652204838996) (lf 13758963845) (lf 13758963845)) (node (lf 1892455) (lf 8560081960708442816524) (lf 1892455) (lf 1892455))) (node (node (lf 7527046280383705464964) (lf 3375485) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 102815948431523) (lf 14630469672) (lf 102815948431523) (lf 102815948431523)) (node (lf 12249124504285802504266) (lf 134702523662358) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1648378493358686254) (lf 7674638250666331865110) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 10182836929063844724740) (lf 954857684640038923) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11215841098488869093392) (lf 1035937872303685684) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1794259) (lf 1103512766159634536) (lf 1794259) (lf 1794259)) (node (lf 1810621) (lf 7453277329477995986980) (lf 1810621) (lf 1810621))) (node (node (lf 12684894363) (lf 1144030862645379156) (lf 12684894363) (lf 12684894363)) (node (lf 69823350956091) (lf 9150593972437638709312) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101305037) (lf 936849886690279432) (lf 15101305037) (lf 15101305037)) (node (lf 3326235) (lf 104465953390654) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1220741) (lf 3539285) (lf 1220741) (lf 1220741)) (node (lf 29139809902627) (lf 1116976278525476888) (lf 29139809902627) (lf 29139809902627)) (node (lf 13893181639) (lf 9371981940512506298464) (lf 13893181639) (lf 13893181639)) (node (lf 131407143297191) (lf 5903633724897170210836) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695889) (lf 774702701744422923) (lf 1695889) (lf 1695889)) (node (lf 11068532859376786292772) (lf 1008900880973856812) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1695823) (lf 1103486373316771876) (lf 1695823) (lf 1695823)) (node (lf 1007715) (lf 7674611231267590848538) (lf 1007715) (lf 1007715))) (node (node (lf 10671562903) (lf 112155286732811) (lf 10671562903) (lf 10671562903)) (node (lf 12550824083) (lf 1008926169741606964) (lf 12550824083) (lf 12550824083)) (node (lf 14967005383) (lf 5903633718300100444168) (lf 14967005383) (lf 14967005383)) (node (lf 17249067201) (lf 936838888352776228) (lf 17249067201) (lf 17249067201))) (node (node (lf 990895282853200020) (lf 136348502524004) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 12819325103) (lf 1008916274405441608) (lf 12819325103) (lf 12819325103)) (node (lf 123710025195679) (lf 828743704692031500) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162411) (lf 1044957166320730200) (lf 3162411) (lf 3162411)))) (node (node (node (lf 79791760605864921497911300) (lf 3342687) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56628003282983) (lf 105557411659816) (lf 56628003282983) (lf 56628003282983)) (node (lf 57730333745161) (lf 1103469878763061256) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500509225) (lf 747678907909849108) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 2214731785) (lf 1143997877564981272) (lf 2214731785) (lf 2214731785)) (node (lf 8707655931444491223180) (lf 7822338316140471222316) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966972619) (lf 1103509463195516966) (lf 14966972619) (lf 14966972619)) (node (lf 958549) (lf 828753601639006240) (lf 958549) (lf 958549))) (node (node (lf 10330573015638421454868) (lf 918836583665713163) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 104465954128038) (lf 9150449853951027707962) (lf 104465954128038) (lf 104465954128038)) (node (lf 53332287234073) (lf 6493974564656153624584) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227913) (lf 909828290939273254) (lf 3227913) (lf 3227913))) (node (node (lf 10805829783) (lf 900803493189976088) (lf 10805829783) (lf 10805829783)) (node (lf 106115691389089) (lf 9371900864724097204300) (lf 106115691389089) (lf 106115691389089)) (node (lf 53332690018385) (lf 828747003226963980) (lf 53332690018385) (lf 53332690018385)) (lf 3375413))))) (node (node (node (node (node (lf 90117) (lf 3522869) (lf 90117) (lf 90117)) (node (lf 14966579355) (lf 10200875032) (lf 14966579355) (lf 14966579355)) (node (lf 106115557171377) (lf 9371927886321861476428) (lf 106115557171377) (lf 106115557171377)) (node (lf 12986944728738600517712) (lf 8559982881516640485388) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 684626317392527492) (lf 3539297) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10847144907794593103878) (lf 139646432870440) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13490512009) (lf 1103486371437723656) (lf 13490512009) (lf 13490512009)) (node (lf 136355080093896) (lf 7674638249566820237332) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 5436219409) (lf 9328558120) (lf 5436219409) (lf 5436219409)) (node (lf 3288719403) (lf 9150539918246993887276) (lf 3288719403) (lf 3288719403)) (node (lf 8781650092566125297862) (lf 1103486374122078256) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121147495) (lf 828759099197227040) (lf 8121147495) (lf 8121147495))) (node (node (lf 88520954929289) (lf 102263910334522) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953526425) (lf 918836585276473402) (lf 12953526425) (lf 12953526425)) (node (lf 1794139) (lf 6272631650169745866760) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 1071957877524906022) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335429) (lf 3506497) (lf 1335429) (lf 1335429)) (node (lf 123705863954585) (lf 837753100285984792) (lf 123705863954585) (lf 123705863954585)) (node (lf 1728707) (lf 1008922871475208276) (lf 1728707) (lf 1728707)) (node (lf 6913040483) (lf 828755799320117260) (lf 6913040483) (lf 6913040483))) (node (node (lf 9887797105876965343236) (lf 3391859) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 10920940888539839889416) (lf 1035940071326973992) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 13758980291) (lf 1103509461450686476) (lf 13758980291) (lf 13758980291)) (node (lf 130857051963562) (lf 8560009908611962896406) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 10134659219) (lf 327691) (lf 10134659219) (lf 10134659219)) (node (lf 16040452267) (lf 918836583665713204) (lf 16040452267) (lf 16040452267)) (node (lf 8265082710607389065360) (lf 134703462678598) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 893021) (lf 747687704002871332) (lf 893021) (lf 893021))) (node (node (lf 85232590957989897410068490) (lf 954875276826345483) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 855787295844221082) (lf 136351925076026) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6510321755) (lf 8191102041038283653128) (lf 6510321755) (lf 6510321755)) (node (lf 3227927) (lf 101166881636400) (lf 3227927) (lf 3227927)))) (node (node (node (lf 2483101701) (lf 3178833) (lf 2483101701) (lf 2483101701)) (node (lf 11208532131) (lf 954846690597830680) (lf 11208532131) (lf 11208532131)) (node (lf 112163609395332) (lf 9371954915616207143002) (lf 112163609395332) (lf 112163609395332)) (node (lf 108203214782563847118798918) (lf 1071957875780075532) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 253963) (lf 3506557) (lf 253963) (lf 253963)) (node (lf 12550758563) (lf 126450683117608) (lf 12550758563) (lf 12550758563)) (node (lf 130306155323595) (lf 1103478676466827296) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040911055) (lf 1044917583902081046) (lf 16040911055) (lf 16040911055))) (node (node (lf 10268876933) (lf 94567328940076) (lf 10268876933) (lf 10268876933)) (node (lf 105564995961004) (lf 112156897542196) (lf 105564995961004) (lf 105564995961004)) (node (lf 1744981) (lf 6493884492663606050824) (lf 1744981) (lf 1744981)) (node (lf 14093884496544902529086) (lf 891813892295540772) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12684845197) (lf 1117012563415990362) (lf 12684845197) (lf 12684845197)) (node (lf 11732696719620923834398) (lf 139650862661696) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1826911) (lf 936823495189987336) (lf 1826911) (lf 1826911)) (node (lf 3293473) (lf 936859785516154954) (lf 3293473) (lf 3293473)))) (node (node (node (lf 319495) (lf 3359067) (lf 319495) (lf 319495)) (node (lf 29139809902597) (lf 9372062965723380514840) (lf 29139809902597) (lf 29139809902597)) (node (lf 8486430125394151096454) (lf 1117019159478976612) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1071983720075411622) (lf 7453178241490100633620) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1433735) (lf 954846692946640920) (lf 1433735) (lf 1433735)) (node (lf 97318390292621) (lf 7527109346167288709164) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214727) (lf 134701180977188) (lf 5302214727) (lf 5302214727)) (node (lf 679987) (lf 101165405241370) (lf 679987) (lf 679987))) (node (node (lf 1253401) (lf 6711312395) (lf 1253401) (lf 1253401)) (node (lf 1387172460461588500) (lf 15033172020) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14899888278) (lf 828744803935240200) (lf 14899888278) (lf 14899888278)) (node (lf 3187075) (lf 1071946878650351652) (lf 3187075) (lf 3187075))) (node (node (lf 2214846491) (lf 15436144742) (lf 2214846491) (lf 2214846491)) (node (lf 17114325167) (lf 13422592072) (lf 17114325167) (lf 17114325167)) (node (lf 140202833862815) (lf 666609716570521612) (lf 140202833862815) (lf 140202833862815)) (lf 3326251)))) (node (node (node (node (lf 155655) (lf 3506491) (lf 155655) (lf 155655)) (node (lf 8191210140627843104918) (lf 7379472332187444281368) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197695649) (lf 9371954907919625748556) (lf 141300197695649) (lf 141300197695649)) (node (lf 123710025212113) (lf 6272613637970259607564) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 900803498022609030) (lf 3457381) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1035923583015338118) (lf 1008908577555300392) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638077641) (lf 74775045799944) (lf 15638077641) (lf 15638077641)) (node (lf 16040960171) (lf 8560145015501272629268) (lf 16040960171) (lf 16040960171))) (node (node (lf 14026940557) (lf 109960223064104) (lf 14026940557) (lf 14026940557)) (node (lf 3154468903) (lf 8486511174787770613804) (lf 3154468903) (lf 3154468903)) (node (lf 101553310987325458780586000) (lf 134701986283568) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1693419988264583272) (lf 936849888300892192) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 101715631349909) (lf 1144016568389681163) (lf 101715631349909) (lf 101715631349909)) (node (lf 136352328261784) (lf 8265096210403906191418) (lf 136352328261784) (lf 136352328261784)) (node (lf 104576584825608357357895706) (lf 7453223270889304653832) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326221) (lf 8560226090190170095654) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335431) (lf 3211591) (lf 1335431) (lf 1335431)) (node (lf 15100813465) (lf 105563317338136) (lf 15100813465) (lf 15100813465)) (node (lf 15235342531) (lf 1035944469373681748) (lf 15235342531) (lf 15235342531)) (node (lf 1859779) (lf 7674611223571009454092) (lf 1859779) (lf 1859779))) (node (node (lf 11611021453) (lf 3424633) (lf 11611021453) (lf 11611021453)) (node (lf 90067113590792198824411146) (lf 1008922871206674472) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698504387) (lf 1103490770289606676) (lf 14698504387) (lf 14698504387)) (node (lf 7315497005) (lf 7674584207470803320854) (lf 7315497005) (lf 7315497005))) (node (node (lf 10403111059) (lf 837764092583575563) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 12482723892) (lf 1450033) (lf 1450033)) (node (lf 1008921229187940496) (lf 1103496271471706186) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2105565) (lf 828755800930730020) (lf 2105565) (lf 2105565))) (node (node (lf 12550627475) (lf 981901276059746388) (lf 12550627475) (lf 12550627475)) (node (lf 12953559227) (lf 112163071557696) (lf 12953559227) (lf 12953559227)) (node (lf 6510321741) (lf 7305703361494888349704) (lf 6510321741) (lf 6510321741)) (node (lf 3408153) (lf 8560145030894435418160) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10000343173) (lf 3293521) (lf 10000343173) (lf 10000343173)) (node (lf 11476983971) (lf 981868288362102808) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 139652607492186) (lf 1630279) (lf 1630279)) (node (lf 128108608643239) (lf 7453376395475658784780) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 647199) (lf 3408255) (lf 647199) (lf 647199)) (node (lf 26941055131661) (lf 15435874344) (lf 26941055131661) (lf 26941055131661)) (node (lf 14832771277) (lf 134700912541728) (lf 14832771277) (lf 14832771277)) (node (lf 140203773452495) (lf 7453223280784909303834) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 954846693886673028) (lf 1116987274916986924) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105564995944592) (lf 981901273039798324) (lf 105564995944592) (lf 105564995944592)) (node (lf 102762974726248130400632852) (lf 5903624711100845686792) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140203773386943) (lf 7674701308757696561188) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14832378005) (lf 123154631262304) (lf 14832378005) (lf 14832378005)) (node (lf 106115691405471) (lf 9150503904843137646664) (lf 106115691405471) (lf 106115691405471)) (node (lf 12913153249393756454942) (lf 5534689831825006821388) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227943) (lf 1044949475108126800) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1368199) (lf 3490139) (lf 1368199) (lf 1368199)) (node (lf 94569074278532) (lf 918828887084204072) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535120453641) (lf 136354877866086) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731273498665) (lf 6272631656766815633428) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1695919) (lf 83571944226840) (lf 1695919) (lf 1695919)) (node (lf 97318390243469) (lf 8265006130714777223212) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731143) (lf 1103478676869480486) (lf 7449731143) (lf 7449731143)) (node (lf 2007219) (lf 909811793030365210) (lf 2007219) (lf 2007219))) (node (node (lf 18143619768329) (lf 1138740) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819308711) (lf 136347495727156) (lf 12819308711) (lf 12819308711)) (node (lf 53332287332425) (lf 6125012661583527231496) (lf 53332287332425) (lf 53332287332425)) (node (lf 3318163) (lf 7305703377987562766374) (lf 3318163) (lf 3318163))) (node (node (lf 2080595991) (lf 16643981323) (lf 2080595991) (lf 2080595991)) (node (lf 35738356162593) (lf 136352864600136) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202699612367) (lf 6051207673089068548108) (lf 140202699612367) (lf 140202699612367)) (lf 3457325)))) (node (node (node (node (lf 548875) (lf 3244351) (lf 548875) (lf 548875)) (node (lf 53330676293657) (lf 9150359763266782461976) (lf 53330676293657) (lf 53330676293657)) (node (lf 9445602264933595545760) (lf 136353133035596) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 123709890896033) (lf 6125057699778824273932) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 352267) (lf 3162479) (lf 352267) (lf 352267)) (node (lf 26940786663433) (lf 1116998268757737512) (lf 26940786663433) (lf 26940786663433)) (node (lf 1044949476249747592) (lf 1103472078054785036) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040878283) (lf 8560226080294565445652) (lf 16040878283) (lf 16040878283))) (node (node (lf 11879587985) (lf 116553870016523) (lf 11879587985) (lf 11879587985)) (node (lf 7449468967) (lf 11543543852) (lf 7449468967) (lf 7449468967)) (node (lf 114912858317001) (lf 134703463465030) (lf 114912858317001) (lf 114912858317001)) (node (lf 140754200461544) (lf 8560145022098342395936) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 828750302635278484) (lf 105562445217856) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11585104751532957909018) (lf 9371900854828492554298) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122610245066907) (lf 8560027915313891016712) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260687) (lf 792726998811541546) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597579) (lf 3342663) (lf 1597579) (lf 1597579)) (node (lf 123705863905425) (lf 900803495069286424) (lf 123705863905425) (lf 123705863905425)) (node (lf 14295834819) (lf 126458065109076) (lf 14295834819) (lf 14295834819)) (node (lf 13134604255219359170596) (lf 8781415867995595816972) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 13758472325) (lf 3539321) (lf 13758472325) (lf 13758472325)) (node (lf 10994520702000933650442) (lf 1144030862041055272) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 44535388921869) (lf 1103472078725873686) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 7453232285785140805654) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 918828887084204043) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416605737) (lf 918844280247222324) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698586323) (lf 1103509466014089296) (lf 14698586323) (lf 14698586323)) (node (lf 2007229) (lf 828759099465662500) (lf 2007229) (lf 2007229))) (node (node (lf 8043618172539877081226) (lf 14227767307) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1581245) (lf 119859653066816) (lf 1581245) (lf 1581245)) (node (lf 14832853197) (lf 8560081958509419560968) (lf 14832853197) (lf 14832853197)) (node (lf 3244315) (lf 1044931877553242160) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11074117765) (lf 3424597) (lf 11074117765) (lf 11074117765)) (node (lf 15235113123) (lf 9150593950447406153752) (lf 15235113123) (lf 15235113123)) (node (lf 12027736546106405347334) (lf 1117015860944076896) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 131407143526599) (lf 999876089399148556) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1187975) (lf 9060024331) (lf 1187975) (lf 1187975)) (node (lf 26941055082509) (lf 864785690750517292) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832738445) (lf 1103478676735262756) (lf 14832738445) (lf 14832738445)) (node (lf 974947) (lf 6494019610548032061466) (lf 974947) (lf 974947))) (node (node (lf 1252013892092182534) (lf 102258474123275) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1466531) (lf 14227767348) (lf 1466531) (lf 1466531)) (node (lf 14295916693) (lf 7674512142180183867400) (lf 14295916693) (lf 14295916693)) (node (lf 140203706269886) (lf 8560181053094384680996) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 14832279693) (lf 1106020) (lf 14832279693) (lf 14832279693)) (node (lf 17114341567) (lf 9150539933640156676168) (lf 17114341567) (lf 17114341567)) (node (lf 15101321435) (lf 6124985642184786214924) (lf 15101321435) (lf 15101321435)) (node (lf 3408169) (lf 130854232637528) (lf 3408169) (lf 3408169)))) (node (node (node (lf 40134926082057) (lf 3244383) (lf 40134926082057) (lf 40134926082057)) (node (lf 94569074278532) (lf 11543085096) (lf 94569074278532) (lf 94569074278532)) (node (lf 57730333810761) (lf 1103458883646619656) (lf 57730333810761) (lf 57730333810761)) (node (lf 66527500738633) (lf 6494001592850987663380) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 2214731789) (lf 10200743947) (lf 2214731789) (lf 2214731789)) (node (lf 130303739076749) (lf 7822320301741961707564) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966989007) (lf 1103490771497566246) (lf 14966989007) (lf 14966989007)) (node (lf 134155586912434) (lf 738678305724858400) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 48930482233365) (lf 139646432870411) (lf 48930482233365) (lf 48930482233365)) (node (lf 12819259543) (lf 17046683700) (lf 12819259543) (lf 12819259543)) (node (lf 48933972287513) (lf 6051252706886319079432) (lf 48933972287513) (lf 48933972287513)) (node (lf 3383707) (lf 8560081975002093977638) (lf 3383707) (lf 3383707))) (node (node (lf 6375596055) (lf 774702701744554008) (lf 6375596055) (lf 6375596055)) (node (lf 106115691421873) (lf 8265096220299510841420) (lf 106115691421873) (lf 106115691421873)) (node (lf 9371954918371161129118) (lf 7453160222693544607756) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3244337)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 87046201075363972919787536) (lf 1116976278525083672) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1597507) (lf 981901273710936148) (lf 1597507) (lf 1597507)) (node (lf 1153045214564941984) (lf 828753600296828940) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 1400971) (lf 3309935) (lf 1400971) (lf 1400971)) (node (lf 57727649128485) (lf 1117002666804314152) (lf 57727649128485) (lf 57727649128485)) (node (lf 12175256455500821782538) (lf 1103490769752735756) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 130857723248842) (lf 7453178242589612261398) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1204243) (lf 9328951336) (lf 1204243) (lf 1204243)) (node (lf 12819243183) (lf 9371981911925203976236) (lf 12819243183) (lf 12819243183)) (node (lf 114912724066449) (lf 1103490773108179006) (lf 114912724066449) (lf 114912724066449)) (node (lf 1040507) (lf 828753601907441700) (lf 1040507) (lf 1040507))) (node (node (lf 1269787) (lf 109960491728968) (lf 1269787) (lf 1269787)) (node (lf 105015911276699) (lf 9150593969139103825978) (lf 105015911276699) (lf 105015911276699)) (node (lf 999920078253867162) (lf 7305658325498614562824) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195157) (lf 999900283755282474) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7158066364012550996100) (lf 3195211) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1335331) (lf 8265060162915189489688) (lf 1335331) (lf 1335331)) (node (lf 14295834757) (lf 9372062998708729348180) (lf 14295834757) (lf 14295834757)) (node (lf 61029942616135) (lf 855785093665898508) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 139275) (lf 3391869) (lf 139275) (lf 139275)) (node (lf 11611234467) (lf 123152013983784) (lf 11611234467) (lf 11611234467)) (node (lf 12249124504285601153036) (lf 1103509462121775126) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1648386740299874350) (lf 792716003695263766) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 10182981044251920580612) (lf 981879282806915083) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11215908654132681310224) (lf 13422362676) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1728707) (lf 5460866824533992112136) (lf 1728707) (lf 1728707)) (node (lf 1153055660864929980) (lf 7674638258362913259556) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 14832378011) (lf 1144030862041055243) (lf 14832378011) (lf 14832378011)) (node (lf 69823350956063) (lf 9371954901322555981888) (lf 69823350956063) (lf 69823350956063)) (node (lf 1843421) (lf 101164197281800) (lf 1843421) (lf 1843421)) (node (lf 3178785) (lf 1044939579503476798) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1351813) (lf 3178841) (lf 1351813) (lf 1351813)) (node (lf 55528894275619) (lf 1143997876692353048) (lf 55528894275619) (lf 55528894275619)) (node (lf 127007486189767) (lf 136354475212896) (lf 127007486189767) (lf 127007486189767)) (node (lf 1071984270166999238) (lf 6051207677487115059220) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 1302667) (lf 83571943833624) (lf 1302667) (lf 1302667)) (node (lf 11068532857727317475340) (lf 94564711301164) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5436465227) (lf 1103490771363348516) (lf 5436465227) (lf 5436465227)) (node (lf 1007699) (lf 7453277323980437848090) (lf 1007699) (lf 1007699))) (node (node (lf 10671562903) (lf 116557292929076) (lf 10671562903) (lf 10671562903)) (node (lf 29140480991253) (lf 14630469684) (lf 29140480991253) (lf 29140480991253)) (node (lf 14967005335) (lf 6051207670890045292552) (lf 14967005335) (lf 14967005335)) (node (lf 17249018081) (lf 8560226089090658467876) (lf 17249018081) (lf 17249018081))) (node (node (lf 990895282853200012) (lf 136348770959460) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 12819325087) (lf 123158724870216) (lf 12819325087) (lf 12819325087)) (node (lf 15101321423) (lf 7010429357724455305228) (lf 15101321423) (lf 15101321423)) (node (lf 3195179) (lf 1071984262045827160) (lf 3195179) (lf 3195179)))) (node (node (node (lf 79791760605869319544422404) (lf 3408225) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 10846892702916925472774) (lf 116553870114856) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 12101532535098593321030) (lf 1103472077786349576) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 136904835915977) (lf 8560036929110215540756) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3288473609) (lf 94560953106443) (lf 3288473609) (lf 3288473609)) (node (lf 8707709976289488486540) (lf 112161729380396) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040714443) (lf 1103478677137915946) (lf 16040714443) (lf 16040714443)) (node (lf 958517) (lf 7674593220167616217120) (lf 958517) (lf 958517))) (node (node (lf 10330573015638421438472) (lf 954865384644313146) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 104465954128022) (lf 109963645616186) (lf 104465954128022) (lf 104465954128022)) (node (lf 66526963769369) (lf 828750301493461000) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260681) (lf 936849888703545382) (lf 3260681) (lf 3260681))) (node (node (lf 12819112095) (lf 918817891967893528) (lf 12819112095) (lf 12819112095)) (node (lf 141300197744825) (lf 8265123241897275113548) (lf 141300197744825) (lf 141300197744825)) (node (lf 53332690018337) (lf 7010456379322219577356) (lf 53332690018337) (lf 53332690018337)) (lf 3391797))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 155653) (lf 155653)) (node (lf 12819095703) (lf 1116976278524985368) (lf 12819095703) (lf 12819095703)) (node (lf 106115557105825) (lf 1008918473428697164) (lf 106115557105825) (lf 106115557105825)) (node (lf 12986944728738600517664) (lf 8781343810401557757964) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 7379382255801213173892) (lf 3375461) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11745419427) (lf 918836583665713192) (lf 11745419427) (lf 11745419427)) (node (lf 128107132035271) (lf 1103490769484300296) (lf 128107132035271) (lf 128107132035271)) (node (lf 136355080093896) (lf 792714904183635988) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 9731940489) (lf 102263909990440) (lf 9731940489) (lf 9731940489)) (node (lf 3288719399) (lf 9371900847131911159852) (lf 3288719399) (lf 3288719399)) (node (lf 1712209) (lf 1103490772168654896) (lf 1712209) (lf 1712209)) (node (lf 8523800679) (lf 8560081971703559094304) (lf 8523800679) (lf 8523800679))) (node (node (lf 101715631349911) (lf 12482723851) (lf 101715631349911) (lf 101715631349911)) (node (lf 16711688377) (lf 8486421110491804434490) (lf 16711688377) (lf 16711688377)) (node (lf 52232909840411) (lf 6493992579054663139336) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244301) (lf 8560145025396877279270) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597573) (lf 3522881) (lf 1597573) (lf 1597573)) (node (lf 123708011454623) (lf 102264782405656) (lf 123708011454623) (lf 123708011454623)) (node (lf 1859779) (lf 123159530176596) (lf 1859779) (lf 1859779)) (node (lf 1892579) (lf 7010528436916257636364) (lf 1892579) (lf 1892579))) (node (node (lf 81000834017446539126980612) (lf 3252619) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10920940892388331929608) (lf 13690830888) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 14698520779) (lf 1103472078591655956) (lf 14698520779) (lf 14698520779)) (node (lf 1941613) (lf 6125057705276382412822) (lf 1941613) (lf 1941613))) (node (node (lf 10403094675) (lf 1138728) (lf 10403094675) (lf 10403094675)) (node (lf 12819226791) (lf 954865381221548084) (lf 12819226791) (lf 12819226791)) (node (lf 941365585509941392) (lf 1103503967784779846) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1711434936395595868) (lf 8191102056431446442020) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10671579283) (lf 981896874993221643) (lf 10671579283) (lf 10671579283)) (node (lf 855787295844155546) (lf 9372062984415078187066) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6241869909) (lf 8560036922513145774088) (lf 6241869909) (lf 6241869909)) (node (lf 3277079) (lf 1044936280431722544) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409392645) (lf 3211601) (lf 1409392645) (lf 1409392645)) (node (lf 11476967587) (lf 116558433779736) (lf 11476967587) (lf 11476967587)) (node (lf 116561655906436) (lf 14630551642) (lf 116561655906436) (lf 116561655906436)) (node (lf 108203214755541699262988326) (lf 7453340366678639755276) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 385035) (lf 3539325) (lf 385035) (lf 385035)) (node (lf 6862972516324592599178) (lf 819240) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912724082829) (lf 134702523744288) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911023) (lf 6272613645666841002010) (lf 16040911023) (lf 16040911023))) (node (node (lf 14295441557) (lf 11543085067) (lf 14295441557) (lf 14295441557)) (node (lf 97318457409680) (lf 13690830900) (lf 97318457409680) (lf 97318457409680)) (node (lf 48933972369429) (lf 7453115184498247565320) (lf 48933972369429) (lf 48933972369429)) (node (lf 14093884496544902398014) (lf 936849888569327652) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14832328845) (lf 1144034160575987723) (lf 14832328845) (lf 14832328845)) (node (lf 11732696719070832476190) (lf 7822338331533634011208) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 69825498701915) (lf 8560226073697495678984) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326241) (lf 111063023157322) (lf 3326241) (lf 3326241)))) (node (node (node (lf 581639) (lf 3391835) (lf 581639) (lf 581639)) (node (lf 55528894308389) (lf 94561490010152) (lf 55528894308389) (lf 55528894308389)) (node (lf 1646665) (lf 1144040757645852772) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 7674566191972782178324) (lf 1908841) (lf 1908841))) (node (node (lf 1695879) (lf 981868290979348504) (lf 1695879) (lf 1695879)) (node (lf 130304007577771) (lf 7822257251347178405932) (lf 130304007577771) (lf 130304007577771)) (node (lf 6375989323) (lf 1103503965503078436) (lf 6375989323) (lf 6375989323)) (node (lf 111830139851395718072385586) (lf 7453340374375221149722) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 18143619768341) (lf 9328951348) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819308723) (lf 1117015860944044084) (lf 12819308723) (lf 12819308723)) (node (lf 14094483606) (lf 675614716802023432) (lf 14094483606) (lf 14094483606)) (node (lf 3195139) (lf 8560289139485441769508) (lf 3195139) (lf 3195139))) (node (node (lf 2214846487) (lf 15435874315) (lf 2214846487) (lf 2214846487)) (node (lf 17114325151) (lf 1117002666804543560) (lf 17114325151) (lf 17114325151)) (node (lf 14967070927) (lf 8191020978444014092300) (lf 14967070927) (lf 14967070927)) (lf 3375405)))) (node (node (node (node (lf 548871) (lf 3522875) (lf 548871) (lf 548871)) (node (lf 1318945) (lf 7822194189957278826520) (lf 1318945) (lf 1318945)) (node (lf 141300197630113) (lf 13691027532) (lf 141300197630113) (lf 141300197630113)) (node (lf 141302345490641) (lf 6493974566855176880140) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1138699) (lf 3506533) (lf 1138699) (lf 1138699)) (node (lf 26940786663461) (lf 12482723880) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027399305) (lf 1103503963624030216) (lf 14027399305) (lf 14027399305)) (node (lf 15906660555) (lf 7674737328758622568468) (lf 15906660555) (lf 15906660555))) (node (node (lf 10805715081) (lf 109960491499560) (lf 10805715081) (lf 10805715081)) (node (lf 4228243499) (lf 123156845821996) (lf 4228243499) (lf 4228243499)) (node (lf 12396576851988690042896) (lf 96765278355504) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1693419988264583256) (lf 101165807894560) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 101715094446217) (lf 900825483422728199) (lf 101715094446217) (lf 101715094446217)) (node (lf 1531963) (lf 954865382295502906) (lf 1531963) (lf 1531963)) (node (lf 104576584816600607743361050) (lf 7674584199774221926408) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162383) (lf 1044926379995103270) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597575) (lf 3227975) (lf 1597575) (lf 1597575)) (node (lf 12953329809) (lf 7527172385566955733016) (lf 12953329809) (lf 12953329809)) (node (lf 14161633475) (lf 14227898452) (lf 14161633475) (lf 14161633475)) (node (lf 1859747) (lf 765688908372852748) (lf 1859747) (lf 1859747))) (node (node (lf 13758505101) (lf 3449251) (lf 13758505101) (lf 13758505101)) (node (lf 10994466657705893576714) (lf 116554944118824) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8043708269824413548682) (lf 134700107235348) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941709) (lf 738672808166719510) (lf 1941709) (lf 1941709))) (node (node (lf 14161207443) (lf 864785690750451723) (lf 14161207443) (lf 14161207443)) (node (lf 26941189365801) (lf 105559827677236) (lf 26941189365801) (lf 26941189365801)) (node (lf 1728595) (lf 134703731114058) (lf 1728595) (lf 1728595)) (node (lf 2105533) (lf 7010528450110397169700) (lf 2105533) (lf 2105533))) (node (node (lf 14698111123) (lf 981901273039798283) (lf 14698111123) (lf 14698111123)) (node (lf 12685107373) (lf 954868680830386240) (lf 12685107373) (lf 12685107373)) (node (lf 6241820749) (lf 7453277314084833198088) (lf 6241820749) (lf 6241820749)) (node (lf 3490073) (lf 7674755358550294872112) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11074084997) (lf 3342673) (lf 11074084997) (lf 11074084997)) (node (lf 12013854883) (lf 119856968712216) (lf 12013854883) (lf 12013854883)) (node (lf 12027628456416746422278) (lf 9372063002007264231514) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 131407277777095) (lf 909804096448970764) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 647215) (lf 3441023) (lf 647215) (lf 647215)) (node (lf 59926672416811) (lf 16643981352) (lf 59926672416811) (lf 59926672416811)) (node (lf 15906513101) (lf 1103509462792863776) (lf 15906513101) (lf 15906513101)) (node (lf 140203773452463) (lf 6272640667264605274138) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1237015) (lf 1144008872412823596) (lf 1237015) (lf 1237015)) (node (lf 1466419) (lf 1008922871206674484) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486623764) (lf 6051198663690790535176) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 140754603065566) (lf 855774095059959844) (lf 140754603065566) (lf 140754603065566))) (node (node (lf 12684894349) (lf 15033491552) (lf 12684894349) (lf 12684894349)) (node (lf 140200686117051) (lf 8265096218100487585864) (lf 140200686117051) (lf 140200686117051)) (node (lf 105785658228184424664121374) (lf 5682263784414951669772) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260711) (lf 1071971072872398928) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1630343) (lf 3539291) (lf 1630343) (lf 1630343)) (node (lf 11544076450) (lf 954857684640038952) (lf 11544076450) (lf 11544076450)) (node (lf 57730333745223) (lf 139653412798566) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500755017) (lf 6493992585651732906004) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7600842271574581133446) (lf 83569594793995) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 130304007577765) (lf 864785693166534700) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449862223) (lf 101166210785318) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 8191264180520473935898) (lf 1859795) (lf 1859795))) (node (node (lf 48930482233367) (lf 136348502523956) (lf 48930482233367) (lf 48930482233367)) (node (lf 12819308695) (lf 139646433263668) (lf 12819308695) (lf 12819308695)) (node (lf 66526963769429) (lf 6272586614173472079880) (lf 66526963769429) (lf 66526963769429)) (node (lf 3350935) (lf 7453277330577507614758) (lf 3350935) (lf 3350935))) (node (node (lf 4228112411) (lf 16644137080) (lf 4228112411) (lf 4228112411)) (node (lf 175926223028272) (lf 139651399532616) (lf 175926223028272) (lf 175926223028272)) (node (lf 140202699612319) (lf 6124994649384040972300) (lf 140202699612319) (lf 140202699612319)) (lf 3522861)))) (node (node (node (node (lf 286739) (lf 3277119) (lf 286739) (lf 286739)) (node (lf 10625612834976808763408) (lf 9371720692151699734552) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 9445602264933595480224) (lf 139651667968076) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 141302345375905) (lf 6272631652368769122316) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 614411) (lf 3244399) (lf 614411) (lf 614411)) (node (lf 57727649128487) (lf 1008916274136809512) (lf 57727649128487) (lf 57727649128487)) (node (lf 1663051) (lf 765688910721662988) (lf 1663051) (lf 1663051)) (node (lf 16040878251) (lf 8781587009179482718228) (lf 16040878251) (lf 16040878251))) (node (node (lf 14027071633) (lf 123154362794024) (lf 14027071633) (lf 14027071633)) (node (lf 7449600047) (lf 1116987273641754668) (lf 7449600047) (lf 7449600047)) (node (lf 123709085573325) (lf 134704134553680) (lf 123709085573325) (lf 123709085573325)) (node (lf 140754200461496) (lf 1044923081460219936) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 828746454143238280) (lf 12886007872) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11585104751532957843482) (lf 119859250413626) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 122610245001371) (lf 8781388844198808289288) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293455) (lf 8560081977201117233194) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335443) (lf 3408201) (lf 1335443) (lf 1335443)) (node (lf 123708011454617) (lf 109961363914776) (lf 123708011454617) (lf 123708011454617)) (node (lf 14295867587) (lf 9371981933915436531796) (lf 14295867587) (lf 14295867587)) (node (lf 13134604257418382426148) (lf 7453277316283856453644) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 112711552835717) (lf 3187075) (lf 112711552835717) (lf 112711552835717)) (node (lf 102816082665643) (lf 1008926169741606952) (lf 102816082665643) (lf 102816082665643)) (node (lf 51132727140365) (lf 1103473178237517846) (lf 51132727140365) (lf 51132727140365)) (node (lf 69826438291535) (lf 747680007421476886) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1220629) (lf 954857684640038919) (lf 1220629) (lf 1220629)) (node (lf 35737416572945) (lf 954873077803057204) (lf 35737416572945) (lf 35737416572945)) (node (lf 14295916739) (lf 134705744511064) (lf 14295916739) (lf 14295916739)) (node (lf 1941725) (lf 7010555471708161441828) (lf 1941725) (lf 1941725))) (node (node (lf 10805797013) (lf 1117009264881107028) (lf 10805797013) (lf 10805797013)) (node (lf 1548461) (lf 1008911876358930496) (lf 1548461) (lf 1548461)) (node (lf 1810651) (lf 8781442887394336833544) (lf 1810651) (lf 1810651)) (node (lf 3277083) (lf 909831590682116158) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1155205) (lf 3473749) (lf 1155205) (lf 1155205)) (node (lf 8338730055520019054755) (lf 9371954879332323426328) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736546106338197510) (lf 1144037459110953056) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407143526567) (lf 1044912086343942156) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1302673) (lf 83571943735320) (lf 1302673) (lf 1302673)) (node (lf 59926672416781) (lf 918828887084269612) (lf 59926672416781) (lf 59926672416781)) (node (lf 15906480269) (lf 792723702625468452) (lf 15906480269) (lf 15906480269)) (node (lf 974931) (lf 828755800259641370) (lf 974931) (lf 974931))) (node (node (lf 1252017190694215686) (lf 105557411659787) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 1466515) (lf 1117009263874179124) (lf 1466515) (lf 1466515)) (node (lf 14832803989) (lf 666607517547266056) (lf 14832803989) (lf 14832803989)) (node (lf 17249067257) (lf 8781541981979301953572) (lf 17249067257) (lf 17249067257))) (node (node (lf 846764701211852940) (lf 819211) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 140200686117039) (lf 9371900862525073948744) (lf 140200686117039) (lf 140200686117039)) (node (lf 123710025195727) (lf 6272559594774731063308) (lf 123710025195727) (lf 123710025195727)) (node (lf 3424553) (lf 1044957171689521246) (lf 3424553) (lf 3424553)))) (node (node (node (lf 79790579942186610048679940) (lf 3277151) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11544076420) (lf 1116987273641295912) (lf 11544076420) (lf 11544076420)) (node (lf 48933703852041) (lf 1103463281693196296) (lf 48933703852041) (lf 48933703852041)) (node (lf 66527500738601) (lf 828753600833699860) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 3288473613) (lf 1116976279532273688) (lf 3288473613) (lf 3288473613)) (node (lf 6936768500368374268044) (lf 109962706092076) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040730831) (lf 134701315194918) (lf 16040730831) (lf 16040730831)) (node (lf 991349) (lf 8560027928508030550048) (lf 991349) (lf 991349))) (node (node (lf 48929945329673) (lf 864793387331960843) (lf 48929945329673) (lf 48929945329673)) (node (lf 12013854871) (lf 1144050653250650164) (lf 12013854871) (lf 12013854871)) (node (lf 66526426865689) (lf 6125039683181291503624) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178761) (lf 855785095410728998) (lf 3178761) (lf 3178761))) (node (node (lf 6375858207) (lf 83566373699608) (lf 6375858207) (lf 6375858207)) (node (lf 106115691421857) (lf 954875277900152908) (lf 106115691421857) (lf 106115691421857)) (node (lf 1843297) (lf 6125012663782550487052) (lf 1843297) (lf 1843297)) (lf 3260721)))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 1106053) (lf 1106053)) (node (lf 10805829785) (lf 7527109335172172431384) (lf 10805829785) (lf 10805829785)) (node (lf 5033746499) (lf 119860995244116) (lf 5033746499) (lf 5033746499)) (node (lf 1153045214564843680) (lf 7453232280287582666764) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 1663115) (lf 3342703) (lf 1663115) (lf 1663115)) (node (lf 57727112224777) (lf 954875276826345512) (lf 57727112224777) (lf 57727112224777)) (node (lf 12175256455500754599946) (lf 1103492968776024076) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 130857723248810) (lf 6051252714582900473878) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1543675923) (lf 126453166161960) (lf 1543675923) (lf 1543675923)) (node (lf 16040468655) (lf 136350985551916) (lf 16040468655) (lf 16040468655)) (node (lf 123709085556881) (lf 134702925807678) (lf 123709085556881) (lf 123709085556881)) (node (lf 1007707) (lf 7010510435711887654948) (lf 1007707) (lf 1007707))) (node (node (lf 50031738740763) (lf 13422911560) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911211163) (lf 12483067962) (lf 105015911211163) (lf 105015911211163)) (node (lf 999920078253801626) (lf 7453232278088559411208) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326229) (lf 891813893100847152) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1089541) (lf 3244363) (lf 1089541) (lf 1089541)) (node (lf 2617548835) (lf 112160387203096) (lf 2617548835) (lf 2617548835)) (node (lf 14295867525) (lf 1008926170010091610) (lf 14295867525) (lf 14295867525)) (node (lf 61029942616103) (lf 909828289194442764) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 253969) (lf 3416479) (lf 253969) (lf 253969)) (node (lf 12550774955) (lf 1035951066443415592) (lf 12550774955) (lf 12550774955)) (node (lf 12249124504285802504204) (lf 1103509462390210586) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 13503584176538181550126) (lf 936849887629803542) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10268876947) (lf 1008900880973791243) (lf 10268876947) (lf 10268876947)) (node (lf 106114751783085) (lf 1117002666804314164) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728659) (lf 6051162634893771505672) (lf 1728659) (lf 1728659)) (node (lf 2089087) (lf 792723700276658212) (lf 2089087) (lf 2089087))) (node (node (lf 10403094669) (lf 119853479051275) (lf 10403094669) (lf 10403094669)) (node (lf 69823216705567) (lf 12885721152) (lf 69823216705567) (lf 69823216705567)) (node (lf 14832804045) (lf 1044936277747367944) (lf 14832804045) (lf 14832804045)) (node (lf 3211553) (lf 936857586492899398) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1105927) (lf 3227993) (lf 1105927) (lf 1105927)) (node (lf 29140078370853) (lf 126454038577176) (lf 29140078370853) (lf 29140078370853)) (node (lf 15503794375) (lf 139653010145376) (lf 15503794375) (lf 15503794375)) (node (lf 1071984270166999206) (lf 6124994653782087483412) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1433739) (lf 837753102634795032) (lf 1433739) (lf 1433739)) (node (lf 11068532859376786243596) (lf 11543150636) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5436465223) (lf 1103492970386636836) (lf 5436465223) (lf 5436465223)) (node (lf 1007667) (lf 7674638252865355120666) (lf 1007667) (lf 1007667))) (node (node (lf 1253527) (lf 116553870114827) (lf 1253527) (lf 1253527)) (node (lf 1387172460461703204) (lf 1117012562409111604) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14161600663) (lf 6124994647185017716744) (lf 14161600663) (lf 14161600663)) (node (lf 17249018049) (lf 8781587017975575740452) (lf 17249018049) (lf 17249018049))) (node (node (lf 990895282450497676) (lf 139647037456484) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 17114325179) (lf 9150593976835685220424) (lf 17114325179) (lf 17114325179)) (node (lf 17114603743) (lf 7305577262904345001996) (lf 17114603743) (lf 17114603743)) (lf 3244331))) (node (node (node (lf 79791760605869320014209030) (lf 3440993) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 88859811084653856798556166) (lf 123151745187880) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12101532535098593320968) (lf 1103473177297993736) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 136355080093896) (lf 6494019607249497178132) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 5435957257) (lf 94567328481320) (lf 5435957257) (lf 5435957257)) (node (lf 8707709974640019669132) (lf 9371864818334892130348) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966972615) (lf 1103490771766001706) (lf 14966972615) (lf 14966972615)) (node (lf 2040053) (lf 747685504979615776) (lf 2040053) (lf 2040053))) (node (node (lf 88520954929301) (lf 954865381221548043) (lf 88520954929301) (lf 88520954929301)) (node (lf 101167016493206) (lf 9150485882748046737466) (lf 101167016493206) (lf 101167016493206)) (node (lf 66526426767385) (lf 720650713075810312) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293449) (lf 101166210547750) (lf 3293449) (lf 3293449))) (node (node (lf 14966595743) (lf 954846689523728408) (lf 14966595743) (lf 14966595743)) (node (lf 106115691323553) (lf 981896875664425036) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332689952801) (lf 7305604284502109274124) (lf 53332689952801) (lf 53332689952801)) (lf 3424565))))) (node (node (node (node (node (lf 286725) (lf 3391803) (lf 286725) (lf 286725)) (node (lf 14966579351) (lf 774702702281457688) (lf 14966579351) (lf 14966579351)) (node (lf 106115288670369) (lf 123158993305676) (lf 106115288670369) (lf 106115288670369)) (node (lf 12986944728738332016672) (lf 6051252709085342334988) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 900799099506311300) (lf 3391845) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 15503515811) (lf 954865381221548072) (lf 15503515811) (lf 15503515811)) (node (lf 114912455614601) (lf 1103492968507588616) (lf 114912455614601) (lf 114912455614601)) (node (lf 16644907208) (lf 8560081965106489327636) (lf 16644907208) (lf 16644907208))) (node (node (lf 10805715085) (lf 105562176487464) (lf 10805715085) (lf 10805715085)) (node (lf 4228259887) (lf 119858310889516) (lf 4228259887) (lf 4228259887)) (node (lf 53331750412365) (lf 1103492971191943216) (lf 53331750412365) (lf 53331750412365)) (node (lf 2039929) (lf 855785095008075808) (lf 2039929) (lf 2039929))) (node (node (lf 101715094462601) (lf 1116994971229945914) (lf 101715094462601) (lf 101715094462601)) (node (lf 16711622809) (lf 112162668904506) (lf 16711622809) (lf 16711622809)) (node (lf 104576584825608357357961290) (lf 828752500516749320) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3260685) (lf 7674755353052736733222) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1138823) (lf 3547567) (lf 1138823) (lf 1138823)) (node (lf 10805780625) (lf 7527136356769936703512) (lf 10805780625) (lf 10805780625)) (node (lf 13624729795) (lf 9150593983432754987092) (lf 13624729795) (lf 13624729795)) (node (lf 15504007363) (lf 7305676342096147333132) (lf 15504007363) (lf 15504007363))) (node (node (lf 9887797121270329483274) (lf 3375481) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 10920940892388331913224) (lf 1144026463994478632) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 13893198019) (lf 1103478675661520916) (lf 13893198019) (lf 13893198019)) (node (lf 7315693645) (lf 6272631657866327261206) (lf 7315693645) (lf 7315693645))) (node (node (lf 12013707411) (lf 139646432772107) (lf 12013707411) (lf 12013707411)) (node (lf 16040452263) (lf 1008908577555300404) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229322190992) (lf 1103509465343000646) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2105589) (lf 8560036937906308562980) (lf 2105589) (lf 2105589))) (node (node (lf 12550660251) (lf 13690830855) (lf 12550660251) (lf 12550660251)) (node (lf 846779546229620890) (lf 109964048269376) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6241869901) (lf 6494019600652427411464) (lf 6241869901) (lf 6241869901)) (node (lf 3293463) (lf 1071957878195994672) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2483134469) (lf 3244369) (lf 2483134469) (lf 2483134469)) (node (lf 12013838499) (lf 9150539907251877609496) (lf 12013838499) (lf 12013838499)) (node (lf 116561924341892) (lf 126458467762266) (lf 116561924341892) (lf 116561924341892)) (node (lf 131407277777123) (lf 855760900920426508) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 647179) (lf 3359103) (lf 647179) (lf 647179)) (node (lf 1417261) (lf 136347495727144) (lf 1417261) (lf 1417261)) (node (lf 15906480331) (lf 1103490771094913056) (lf 15906480331) (lf 15906480331)) (node (lf 17114718415) (lf 7453205266386399789082) (lf 17114718415) (lf 17114718415))) (node (node (lf 117108257235077) (lf 11543863340) (lf 117108257235077) (lf 117108257235077)) (node (lf 864788446912544912) (lf 1117004865827602484) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 51133264076821) (lf 8559919828922833928200) (lf 51133264076821) (lf 51133264076821)) (node (lf 14093884496544365527102) (lf 101166076330020) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10805747853) (lf 123152013983751) (lf 10805747853) (lf 10805747853)) (node (lf 12953575611) (lf 8265060189303468556360) (lf 12953575611) (lf 12953575611)) (node (lf 69825498701903) (lf 1044909887320686600) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162407) (lf 114361558040656) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122439) (lf 3440987) (lf 1122439) (lf 1122439)) (node (lf 55528088969221) (lf 837764092583575592) (lf 55528088969221) (lf 55528088969221)) (node (lf 48933703852103) (lf 16643981412) (lf 48933703852103) (lf 48933703852103)) (node (lf 66527500755045) (lf 720657310145576980) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1433759) (lf 1008889888475185176) (lf 1433759) (lf 1433759)) (node (lf 95119232770189) (lf 102266124582956) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731147) (lf 1103509463061299236) (lf 7449731147) (lf 7449731147)) (node (lf 2007267) (lf 7674701303260138422298) (lf 2007267) (lf 2007267))) (node (node (lf 13745439023113) (lf 1105972) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416606375) (lf 1144037459110920244) (lf 12416606375) (lf 12416606375)) (node (lf 14899789974) (lf 8559964864919107715080) (lf 14899789974) (lf 14899789974)) (node (lf 3252619) (lf 828755801064947750) (lf 3252619) (lf 3252619))) (node (node (lf 4228128799) (lf 15436177510) (lf 4228128799) (lf 4228128799)) (node (lf 9371810785588751483038) (lf 126457259802696) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 17114587355) (lf 8559955859918876213260) (lf 17114587355) (lf 17114587355)) (lf 3391789)))) (node (node (node (node (lf 155659) (lf 3162431) (lf 155659) (lf 155659)) (node (lf 35736342749209) (lf 774702705502683160) (lf 35736342749209) (lf 35736342749209)) (node (lf 7121298999747529801888) (lf 1144026463994675276) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 123710025113761) (lf 7453205258689818394636) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 106507) (lf 3539301) (lf 106507) (lf 106507)) (node (lf 22542605918217) (lf 105559827677224) (lf 22542605918217) (lf 22542605918217)) (node (lf 15638012041) (lf 1103509461182251016) (lf 15638012041) (lf 15638012041)) (node (lf 15906660523) (lf 936830092259754004) (lf 15906660523) (lf 15906660523))) (node (node (lf 11879456905) (lf 112155286634507) (lf 11879456905) (lf 11879456905)) (node (lf 7449468971) (lf 9371954890327439704108) (lf 7449468971) (lf 7449468971)) (node (lf 12396644407632502292496) (lf 1103509463866605616) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1693419988130267224) (lf 1044936279357980704) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 101715631349897) (lf 1008911876090232839) (lf 101715631349897) (lf 101715631349897)) (node (lf 34638576050203) (lf 116560715481146) (lf 34638576050203) (lf 34638576050203)) (node (lf 121510733373595) (lf 738665111585325064) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211535) (lf 8560289140584953397286) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1204363) (lf 3260743) (lf 1204363) (lf 1204363)) (node (lf 15100813457) (lf 7822320290746845429784) (lf 15100813457) (lf 15100813457)) (node (lf 15235375299) (lf 1117009263874310228) (lf 15235375299) (lf 15235375299)) (node (lf 13134604257418583777378) (lf 8191120057635816423436) (lf 13134604257418583777378) (lf 13134604257418583777378))) (node (node (lf 112711552868493) (lf 3473785) (lf 112711552868493) (lf 112711552868493)) (node (lf 10994520702001000833034) (lf 14227767336) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1679437) (lf 1103509461987557396) (lf 1679437) (lf 1679437)) (node (lf 1941677) (lf 6494001593950499291158) (lf 1941677) (lf 1941677))) (node (node (lf 12013756563) (lf 900814488306286603) (lf 12013756563) (lf 12013756563)) (node (lf 35737416622125) (lf 12885426228) (lf 35737416622125) (lf 35737416622125)) (node (lf 6107603027) (lf 1103509465611436106) (lf 6107603027) (lf 6107603027)) (node (lf 2007277) (lf 765702102512386084) (lf 2007277) (lf 2007277))) (node (node (lf 14698373275) (lf 116554944118795) (lf 14698373275) (lf 14698373275)) (node (lf 1548475) (lf 116561118134336) (lf 1548475) (lf 1548475)) (node (lf 15101305051) (lf 7674638242969750470664) (lf 15101305051) (lf 15101305051)) (node (lf 3162395) (lf 936845485422542896) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1122437) (lf 3375445) (lf 1122437) (lf 1122437)) (node (lf 15235080355) (lf 1008889886126374936) (lf 15235080355) (lf 15235080355)) (node (lf 98531217785703672605851654) (lf 1035951066443448416) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777063) (lf 8191264172823892541452) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 81605370723245044590002182) (lf 3506559) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 17046683688) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027432077) (lf 1103473179177041956) (lf 14027432077) (lf 14027432077)) (node (lf 1144045712428351662) (lf 828753601236353050) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10256524826167014998022) (lf 1144008871808172043) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3959857203) (lf 116554944118836) (lf 3959857203) (lf 3959857203)) (node (lf 12544308438262509879316) (lf 6124985639985762959368) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140754603065534) (lf 8560145024297365651492) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 14832377997) (lf 15033171979) (lf 14832377997) (lf 14832377997)) (node (lf 12953575599) (lf 954873078876897352) (lf 12953575599) (lf 12953575599)) (node (lf 12913288357932668928030) (lf 5903624713299868942348) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3309863) (lf 122058139484248) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122313) (lf 3162463) (lf 1122313) (lf 1122313)) (node (lf 94569074278532) (lf 1008900880973791272) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933166964745) (lf 139654620758136) (lf 48933166964745) (lf 48933166964745)) (node (lf 66527500754985) (lf 7674584206371291693076) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1187857) (lf 83572212662296) (lf 1187857) (lf 1187857)) (node (lf 130304007577741) (lf 105564659515436) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448523) (lf 134702523793446) (lf 14027448523) (lf 14027448523)) (node (lf 1859763) (lf 6125057710773940551712) (lf 1859763) (lf 1859763))) (node (node (lf 48929945346057) (lf 136348770959412) (lf 48929945346057) (lf 48929945346057)) (node (lf 12416508055) (lf 15435874356) (lf 12416508055) (lf 12416508055)) (node (lf 53332287332377) (lf 6493947543058389352456) (lf 53332287332377) (lf 53332287332377)) (node (lf 3449251) (lf 7674638259462424887334) (lf 3449251) (lf 3449251))) (node (node (lf 6375596059) (lf 17046757502) (lf 6375596059) (lf 6375596059)) (node (lf 175926223028256) (lf 9372062992111659581512) (lf 175926223028256) (lf 175926223028256)) (node (lf 17114587343) (lf 6272568601973985820684) (lf 17114587343) (lf 17114587343)) (lf 3178801)))) (node (node (node (node (lf 548883) (lf 3309887) (lf 548883) (lf 548883)) (node (lf 10625756950164884619280) (lf 83569595023384) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 9445602264933327044768) (lf 9372062994310682837068) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1153045214564942032) (lf 738667310608580620) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1155211) (lf 3260783) (lf 1155211) (lf 1155211)) (node (lf 57727112241161) (lf 109957874253864) (lf 57727112241161) (lf 57727112241161)) (node (lf 99739700883462732043010058) (lf 1103478675124649996) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040681643) (lf 1044916484390453268) (lf 16040681643) (lf 16040681643))) (node (node (lf 14027202705) (lf 123151745089547) (lf 14027202705) (lf 14027202705)) (node (lf 11879702699) (lf 1144008871808630828) (lf 11879702699) (lf 11879702699)) (node (lf 123709085573321) (lf 16443179096) (lf 123709085573321) (lf 123709085573321)) (node (lf 136905574121656) (lf 8560289137286418513952) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 828750302635278472) (lf 12885426187) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11585104749883086422042) (lf 1008908577824047162) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 120410684874907) (lf 6494001586253917896712) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326223) (lf 909828291207708714) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597587) (lf 3457353) (lf 1597587) (lf 1597587)) (node (lf 123708011454609) (lf 9150485864056349065240) (lf 123708011454609) (lf 123708011454609)) (node (lf 14295867593) (lf 136353669906516) (lf 14295867593) (lf 14295867593)) (node (lf 13134604257418583777316) (lf 792710506137124876) (lf 13134604257418583777316) (lf 13134604257418583777316))) (node (node (lf 13758734477) (lf 3219847) (lf 13758734477) (lf 13758734477)) (node (lf 11745468587) (lf 119853479051304) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162573) (lf 1103478675795738646) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826438291503) (lf 6494019608349008805910) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 46732801155093) (lf 954857688062918700) (lf 46732801155093) (lf 46732801155093)) (node (lf 91880723694654925561987088) (lf 1008916274136809524) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14295916691) (lf 1103509466953613406) (lf 14295916691) (lf 14295916691)) (node (lf 1941693) (lf 7305703376888051138596) (lf 1941693) (lf 1941693))) (node (node (lf 10805797005) (lf 1144030862041055239) (lf 10805797005) (lf 10805797005)) (node (lf 1564735) (lf 123158187999296) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 891813890416492552) (lf 15101305045) (lf 15101305045)) (node (lf 3293467) (lf 936853188446388286) (lf 3293467) (lf 3293467)))) (node (node (node (lf 11074183301) (lf 3490133) (lf 11074183301) (lf 11074183301)) (node (lf 1351717) (lf 10201366552) (lf 1351717) (lf 1351717)) (node (lf 13490512067) (lf 126458870415456) (lf 13490512067) (lf 13490512067)) (node (lf 127008828350631) (lf 1071933684510818316) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433745) (lf 83565568262155) (lf 1433745) (lf 1433745)) (node (lf 59926403915789) (lf 954857684640104492) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898132620) (lf 134702523777060) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974899) (lf 7453250302382673575962) (lf 974899) (lf 974899))) (node (node (lf 1252017190627065862) (lf 109960491499572) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12550824099) (lf 1144030862041055284) (lf 12550824099) (lf 12550824099)) (node (lf 1098999269653364884) (lf 8559955857719852957704) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17249067233) (lf 7674755351953225105444) (lf 17249067233) (lf 17249067233))) (node (node (lf 990879889287708812) (lf 1138788) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 140200686117023) (lf 119860189937736) (lf 140200686117023) (lf 140200686117023)) (node (lf 140202833862875) (lf 6493920523659648335884) (lf 140202833862875) (lf 140202833862875)) (node (lf 3457321) (lf 1044939574134636606) (lf 3457321) (lf 3457321)))) (node (node (node (lf 79791760533807327459983364) (lf 3318163) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1368103) (lf 1144008871808172072) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 1103464381204840456) (lf 57729796874249) (lf 57729796874249)) (node (lf 57731139051561) (lf 7674593213570546450452) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 5435957261) (lf 1143997877296545816) (lf 5435957261) (lf 5435957261)) (node (lf 8707709976289488486564) (lf 9150485875051465343020) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893198023) (lf 91267720216614) (lf 13893198023) (lf 13893198023)) (node (lf 958565) (lf 6494001599448057430048) (lf 958565) (lf 958565))) (node (node (lf 48930482233353) (lf 900822184887795723) (lf 48930482233353) (lf 48930482233353)) (node (lf 12819161239) (lf 105565599039546) (lf 12819161239) (lf 12819161239)) (node (lf 66526963769417) (lf 6272613635771236352008) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211529) (lf 891813892429758502) (lf 3211529) (lf 3211529))) (node (node (lf 10805829787) (lf 837753097467265048) (lf 10805829787) (lf 10805829787)) (node (lf 106115691389105) (lf 116561923440716) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332690051105) (lf 6272586616372495335436) (lf 53332690051105) (lf 53332690051105)) (lf 3309873)))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 1138821) (lf 1138821)) (node (lf 12953329823) (lf 7822257240352062128152) (lf 12953329823) (lf 12953329823)) (node (lf 1630403) (lf 9150566961834990714964) (lf 1630403) (lf 1630403)) (node (lf 1153045214430625952) (lf 8560036924712169029644) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 1155085) (lf 3482023) (lf 1155085) (lf 1155085)) (node (lf 57727649128457) (lf 1008918473160097832) (lf 57727649128457) (lf 57727649128457)) (node (lf 120410416455883) (lf 909804098797781004) (lf 120410416455883) (lf 120410416455883)) (node (lf 130857723052202) (lf 828750302432985110) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1812111379) (lf 327687) (lf 1812111379) (lf 1812111379)) (node (lf 11745452199) (lf 139649520484396) (lf 11745452199) (lf 11745452199)) (node (lf 123709085524113) (lf 1103509464806129726) (lf 123709085524113) (lf 123709085524113)) (node (lf 1007675) (lf 7305658340891777351716) (lf 1007675) (lf 1007675))) (node (node (lf 10404224882845061103626) (lf 1117002668079775816) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 102816351084699) (lf 1144016568390025274) (lf 102816351084699) (lf 102816351084699)) (node (lf 990912328639266970) (lf 7674593206973476683784) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162391) (lf 909828291610361904) (lf 3162391) (lf 3162391)))) (node (node (node (lf 872488965) (lf 3391821) (lf 872488965) (lf 872488965)) (node (lf 2885984291) (lf 9371864807339775852568) (lf 2885984291) (lf 2885984291)) (node (lf 116561924391106) (lf 123159932829786) (lf 116561924391106) (lf 116561924391106)) (node (lf 57731273252903) (lf 936849886958714892) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 385041) (lf 3441021) (lf 385041) (lf 385041)) (node (lf 11745452195) (lf 15033172008) (lf 11745452195) (lf 11745452195)) (node (lf 14027432139) (lf 1103472079396962336) (lf 14027432139) (lf 14027432139)) (node (lf 13503584176538181550126) (lf 101165136805910) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 117108257235091) (lf 1008900883859898412) (lf 117108257235091) (lf 117108257235091)) (node (lf 106114751766673) (lf 954875276826345524) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569923) (lf 6124949611188743929864) (lf 14698569923) (lf 14698569923)) (node (lf 69826438225983) (lf 8191147092427720228900) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12684845205) (lf 14630469643) (lf 12684845205) (lf 12684845205)) (node (lf 11732417495893935505438) (lf 126456722931776) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1810645) (lf 1071957875511640072) (lf 1810645) (lf 1810645)) (node (lf 3244321) (lf 108863999901766) (lf 3244321) (lf 3244321)))) (node (node (node (lf 73735) (lf 3277145) (lf 73735) (lf 73735)) (node (lf 24741763391493) (lf 136349643374616) (lf 24741763391493) (lf 24741763391493)) (node (lf 15503777987) (lf 9372063005305799114848) (lf 15503777987) (lf 15503777987)) (node (lf 1044962122311188646) (lf 6493929535256949604372) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1695883) (lf 864774695634010119) (lf 1695883) (lf 1695883)) (node (lf 97318390292645) (lf 1116987273641361452) (lf 97318390292645) (lf 97318390292645)) (node (lf 6376005711) (lf 909817292937314340) (lf 6376005711) (lf 6376005711)) (node (lf 811091) (lf 909828290133966874) (lf 811091) (lf 811091))) (node (node (lf 1237139) (lf 119852807651339) (lf 1237139) (lf 1237139)) (node (lf 1387172460461703188) (lf 123152013983796) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14966907031) (lf 6272568599774962565128) (lf 14966907031) (lf 14966907031)) (node (lf 17248821441) (lf 999889283538681892) (lf 17248821441) (lf 17248821441))) (node (node (lf 990895282853150860) (lf 139646433263627) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 140200551866543) (lf 9371954905720602493000) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101321375) (lf 7453151215494289850380) (lf 15101321375) (lf 15101321375)) (lf 3260715))) (node (node (node (lf 110511187370117) (lf 3490145) (lf 110511187370117) (lf 110511187370117)) (node (lf 10847144904496058220550) (lf 426024) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14027399367) (lf 1103478674856214536) (lf 14027399367) (lf 14027399367)) (node (lf 16644907238) (lf 828755799856988180) (lf 16644907238) (lf 16644907238))) (node (node (lf 3288604689) (lf 9060122664) (lf 3288604689) (lf 3288604689)) (node (lf 8707709976289488437388) (lf 954857685714108460) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040714439) (lf 1103509463463952426) (lf 16040714439) (lf 16040714439)) (node (lf 2007253) (lf 8560036935707285307424) (lf 2007253) (lf 2007253))) (node (node (lf 84122774184073) (lf 981886979388424203) (lf 84122774184073) (lf 84122774184073)) (node (lf 104465954029718) (lf 7822338323837052616762) (lf 104465954029718) (lf 104465954029718)) (node (lf 12691792317210304249880) (lf 8560009900915381501960) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3326217) (lf 999900283486847014) (lf 3326217) (lf 3326217))) (node (node (lf 10671579287) (lf 1008889885857480728) (lf 10671579287) (lf 10671579287)) (node (lf 141300197744817) (lf 119860458373196) (lf 141300197744817) (lf 141300197744817)) (node (lf 53332555800609) (lf 7453178237092054122508) (lf 53332555800609) (lf 53332555800609)) (lf 3473717))))))
set_option maxRecDepth 524288 in
private def p42381 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x459e1038380914722f445186e4a2cb0edc1c0516380be0a3c0218074a2c30e3c1df515fa1f61fca8aec16b01f20a4c18287cea2b70fac19d51598bfa1442855c1e101aa039c39f83c307d20d223e7c05f21b221dc3e7827b002a001c85550d980be1df43d390d8a2af017c0b58154a2ab1cfc1e1481591322052859c0cf2166086a8a9c0d501ce0d223f0c8770fc1454612282fa9067206c419514f87ee0d223e3c7c7019d4536029914b85ce4526122826a8f1f1e3c0675015819e144480a878ca28f04241a05145a1fa08528a1c3f7070145061b58414a27f062c1c5513d80be03c40508077227743ec3c251398242053a155c38f055544de100913586360f9a899c093055544c688a912f85421f5c45751158dea4452896c12503bd44ae19983f0a0e341c43ea512987720fb2403c8bd100d449e3d187bea24b044c1a4478b909a206c3c547898fc221dc3c4512386320d22890c8ab10411dae3b5884ca23f014c0ee511d8be613f42b2511b8e16446639288a9117a22ea3ebc89f0fad1c3637a852f0aea169438651178a56181288ac7010e15219645e8864915722b4455507f8f2a033a428c8bd10a1413e37d834f06bd1f663ec904f066d201683f8804a2270d3c1ae51118cce3fd2463c8c9118e422a887c10d0306020a886c4f501d9442e28085f2a1e71bec1a790f2a213018c3c987cd019e1ad414150b9855a1f6e06790b90fb5441e45a87d8a20b04140415103848219041415101914a1f2a87fc12115b543f63df90fb914a1de287cc06102a143de0b5821495b7018456d50f58206033a879c35d20da0e4a878c8c9100943be37d835d21121c2a3f8c7db0fe20ce2823c04b208d1e0e45b8782a12b427419c4745a12a1d123b9c773118e41ca3b3c0cf0f221d9c3e58280a1bf024c031824121be0ab4876c7c921d722dc3ed50e980c6437a3e3c78d116a1e023cfc049009607723b6c8330ed7033c3b687968ec71f1c3e787630ed61dd4418879ea1cf1e4406750e5819e1e343c887630ece1dd4416879f8f3e01e2871c8a5105943863e788771061437e120827ca1bb190486dc41d08a9436603a8005029d435e0269028a1ab028419b87830fe322dc3f850d3813a434627780eca19f433c06747a3914a1e8a867c7a3114a1e4256dc0cf0f221d9c3d181568fef1dac3fb479f8012113a133c8b50f3d098e1328adc84bf097c133826315b542c603090b0a19b058c04150cb80ea426e067909b0ee91ed644c87b4a19320a43dd50c7830e1592852c063214a033a853d0a70f8d43160f5814ea1870c941be50c1916a1f1a85fc067010542f610081da8f6322dc3d84829916a20a285dc0cf0f221d9c416844ca17322dc3c750b78ec642d63dd8216a14b42943ca50b3a1361eea858c121215f033c856c7910ece1e8c0a847a58f4a22643e650ab829e01d4854c79f214f22d43ba479b916e1e6a852c27b21471dac3e750a18092020a13ac7cf019e1dac3ca426d84da008c13a41b3813206ca84fc24104f506ce09581b2a13b033c3f7909b916a1e32044c06701114266012803904d54036027900ca12f1d0c84ac8c70ee622e645c8724a12702640d95091889615927f1c7011fc541b683688048e2b1bfc38a508f849a093c379505d8766170482e47718dfa19ec389470d8a96215c3868771116142360ae837ca1171c048395061a0c22012844c8a90ff722f43fd476f91561dbc41083eca10f0cac1f650858dfa1d741c28714a10721fc3b8882307dd420681a803aa0ff1dcc40e507d80a609ba83dc21307dd41e6301907790a222f443d50758dfe14c42df81450aad41ce38d87448ffb1ff41f790718ede2082837c8c720db23243fc506b86be40de39290370ff941a637a870c90a722b44295067825e1bca3d6c7710f59419602b826ea0c721ac440880a909f213c431c8c910c5418646488a6a0bf22b43fe505d845a02b40ed4fff8dce3ffa82dc3b30e75416619082c4a0af180c295c8ab115a21f2290c52101b214aa82ac247048a0e9a829c067021e020a808c4272021414619c87c7209f22d43f7504d875a0e9a407c8b5101d412e3ac904987621cea823c067021a062404250458012001400084dd08ce11340a89043905e410644c87a4a07f118c32486f2a07b037c072803aa0771bdc31b90398e4a222481bc8ad117d40d612382490de540ce28080eca06316e426b502f8dda158a38cc75d0e3140b626d850ea0570434033818f010521be45a886ea053019c2488086a04f1bf438c50258dfa1c52811c60f204313cc294501f80ce043c043501d80ce123c043501b82260d1a80cc113202f101c1a45015916a210a809c31d0d9d404604e84f70959183630a86130e75182e306860b0e75401e04e8421200d403e278806d08fe107c231500d80ce04442468086a01707f430784f30be540260338111091a0212803c4bf09de12b2802c72507da22ec45e881ea0071ac437490018b820ed439d4fff87663ff62e0873a9ff7161c7fcc72510c6232445c4ff784960b127fac6f50e1618c47f9c8a9110f22f44434ff185b21c943f5889f11813fbe37486b10b721cea7f6c6f103fe08041bd4feb8b4616227f4c129026207627f3c5170a3e03b27f2c6f50e021c6c32f86630cca1acc7f1c70b0e863f864538fdf9192231a7eec5350a6e00ea384c6f50e11) (q (ReplayFast.packedGroup 6 0x17ec10b9127a24e43e285ac8812169485619486cea427428c13d5211831a42fa907c8770d754836015826aa41705d47265209a2da01f2903c38d033d481681a8272a40743ec03c520189fe47fe20f8462a3fb1dd4860827aa3f7013485f51f989a202e28fbc6af05ed47d619482f989fe03b217ac2f90e6e0bd28f9c41f090211128f8c6ad0e7547be81c8634a3db00d413951eb82521bca8f4c10b099e02e28f3c41f0889479635782fa8fb3024c164823f0fb1478e3d190f88fe30c0c11f87f105594786392882507dd477e21291dd88461bca8dac05305e6135405c51b383de22028d2c075215243128d0c755204946063ab85dd0e9945ee03a916d8eea45ae13390f8831304340c4915d809642fa86ac0f5008e0b4c86a515b822a148a8acc7cd2082055a89ed101233d44260b590c4a2071e8c0ab50ffa1c2113a3ecc3030fb1435604790d48f8f023c3e3427580c609d23b3c0630ecd1d1638d8744a1eb0c4c884503f80da40fa879c09522d9437e27191a48ec701943b147cb80c61f2a155c0930555436e26f9158a1430c1c8ad4feb812a46822e8c4ed0ba13f8e18890fe9193019488148c589ca436a461c08f2279230638d8fe2829f07940a748bd80da46d245dc10f214122de03691b282a307940a848b583ca4572456c4dd22f522960479180913f0c2c86f489d8e3e43ca03cc05f00f101d602f807480f7017c03d407780be01da03ec05f00f9162e38e858a8b0f1c742c346338dee18ca31ac6f70c69067e048819e84f7018c13d40a5811e0292158c09305610ab604982ac834302440d041a38122068a228c06508a1113e032844e8143023c0504499812a1262226c06508991156032845488a70194229427f80c609fa141c063050509f6031827c8503018c140415780c2055a0a9c06102a505560308154892f025424b449b812a126a051c08f0145029e04780a686c31bec1b0435f8df60d7a1b1c6fb06c5153637c854c8aa31be42a8454f8df2153a2a5c6f90a950d7637d835c8567024c159449d812a1272385c6f50e151d0638d874087231c7c1c8458d8e3a16322c4c71d0b11226e38e8fea872f1c7c1cb43958e3e0e521c9c71f07251c3e37a870e8a931be42a447438e361d0a3a3c71b0e8d0abe04982ae8c6f1bdc31b462f8dee18ba318c6f70c61226603490f48fab22b43ea4889915a2222449c8bd117520fe45e883e8fcf22f43f3485d914a2172440c8b522d520e645a8892904f22d441c4825904e2092406c8271019200e41388028fdb209c3f6487f910221fa435c88110d5215e44088569123227c4484841913e210241bc89f106d222e44f888a8dcb2324372481b9036227243cc81b10f1218640d8860909b206c426487790ee226a43ac89910e9217e44c885e8f8322643e04765916e1d92392c8c50e4922fe4618724917722ec39248a191821c923b4c8bf0e491b9645086e480371da400d47658eca006a8a2c0f900be45128edc38f03da0c341df519f80c6467a862c12100c243128ecc105009242fa889c6fb2225443e033910ea0b3026c82c47198dfa1c62811c115204512b604e84ac8173025c05c428b80d60a2a162c09b05893fde04d8ff68e271bf438945578dfe155a231c06d08c5021603380848117019c045408780ce021a38bc6fd0e2d407e026901ea1af044486b51d78eae1cea8eac32922191f663ec82aca39f01a4024910ea28b451403a47eb8c5600ea3bcc779114a1fcc19d41d7913e1faa0eac1d70e72075219bc30701fe0fac19b5105809201a488250cd8092041403390cca27307b40319138a35717cc8b0c5390b3d427e86c881790ee205a20bc31100c607b48b08417213d1f2e18881ed071e427c1e284178f962294409440f882e1cb42075053809a414a87ac04b23551ebe45a87aea16f023c07a82d3008e02823c6c0ff012a43d430090b70f19053e08e8165029d020e035810f01060c648e751d385fa47460848348a39f0e0c1a451cd806e111a8e5c099040646c28e4c2651fe9471e0fc80eca38b00e422351c3848609c28e0c15d0ac91e4e22e8564819f033c3c9889910ea172a3edc7db056540260279008a37f019c0268086a37b13f433151bb8f26033a882c187220943d626d90f4a373013481551b783f2158a8dac489010d46ce08b84f101d946c608b91af89e603b23e3c7c7014946b627f8560a35705fc04151a9863a0d22856c05f019e017c856482d87d608523c8c0cf0f2222944169176a34f20a43ba51a580be02543b69178a34712bc29251a1883a12728cfc30b213d46760bb8216a337045c8cb5199905620ee45b883aa32f026c18b80eca32b017c067878d116a1dd403c800704e9464e076809703b54646067878d0f2222d44528775105a01dc004844ca31f045c30f518d821246228c5c8430a214626035831901d9461e87e821aa1ff07b404890fea30b03648c1c0eb068943760678791114a20b486e5181807e02928bfc5f50b9d1e56067879510ee226c35e517d81b20d228b6c0fb09c645b28bcc4db00be10748bc517b80be45e6235844ea2eb45d4067517780be11ac22951758f2243ec03c47978f2e033a2e8c73f0ba1054602f816b02a145ce06a80e7068940562fe9014a2e343ec423516f8e7e0f128b6c29f08e2439602f90e4a2d71e340675169858e0ce213ac27504f9) (ReplayFast.packedGroup 6 0x41a29f5c09701364f0417a53e98c624f9e44587fea7bf0ecc04b809927bd4f96492867513ad4f8e81b9112a7c322a43fd91129207240c12e82691235240e481826112c94f7e2dd823103b54f762b793db8a5e152a9e9c09d013216c49e953d98a964f5e1af93d590062162940c097005e007c04c928103a94f4e299859ea7a300fc03a53cf8eb21d429e6c34905e9191e32386f2a7970ec49e4c097003e026c018827105f94f1e450888b0c5d4f1617d93c381ba03441a452b189c64ac29e0c01f006209c29dfc71f11254ef62ee861aa77714a426b53b9869e41aa9dbc5c50b114ed604e809922c14ece01f8077227622929d8c22908254ebe04b80990b7608ac0ed53ad81ba03441a252e5a5ca1da29d5d3110a914ea618f824b05154e9e18c939aa74b015405c53a38df61fec44982d706c54e8612882530de54e7e432887b0c094e76049830320fd4e6e121828aa7330ed498a539789c6107422a919909394e5608b8526a4ef107c93b53938226101c1a053918c82114a9c7c09509ca22029c6c29f1f014e2e18881f521cd4e260b78154a70f17e42e7538582120b8c05c53838e0a1d0a9c0c11326ff07ec076537d82264dee0fe80eca6f30c5c1a2537789e214929bac31705be4dce12282c4a6e319cc5f3536f8cda199c5f148c7918e229a9b6c45700754d860349360a6d7016c91e5369a6a603b404c83a6a6cf1074271846f25474a8c22653659bc605bc6e553638d461ab4256536180da159a9afc115020e37829aec4dd08d64ab69568452a6b700fc25980a2a6af0b2c9ab535980ae052a9abc0a10f1244ca006c4e7061e03dc25980a30f02441c41384990936003400c92bb033a0aca9aad13b01414d4e04d832101d94d46356869ca69f401c6ef534d823a04846e644d189a2149a9a5c12f21254d2640f83eea15f0184857534780b609c29a2c05b00754d0e3ab874ca683189c379533f867e0ec435880af05f54cf6181823f05920ab299dc4eb0c76113a99cc0eb01b20a2c0118086a63313dc98c50cf83ca433c0aa5337873a416299ac3b705520e82999c3e707364942998c2ef0697042405c43438696035c1a1532fa0be2082996c3c706a20e82995c5c1016e077a994cb71264f29fc33a8b68a64b1064926861ea647188c31853218c0a21fc467531f8eba1cea98ec7010e194c6e085852687131d741c49024a633109c231531786c211263708634887f10fc0128448a62b042c05c531380aa13242108440a623215c45f530f8b8a4c362d18604a61716c42998556a6132144443862f0dbe1522983c5ad09754c161dc8394a60716cc05b9301835e077297fc75f0c2d4bf62db92fb8a62155a97cc4a525312026404905f209d4bde0ae837aa5eb0af482652f38462104a978c3b707454bbe2d984a50b314bae2da92eaa5db05742b152eb835e166a974c5c50b154b9e0488095257e14bc43392e590a6152a971c70120d14b8619083e690fb21ec43e88511156152c36a9068a5bf0d7c36b9068a5bb15b42a452db835e4b6629c859aa5af0eb439d52bf8b4a4afa96ad12107dd4b4e117822101d94b460a28556a59f0edc1f752cd857a1a72965c7250da241a2964c8b9069e43c41cb52c7a2321c22962c2bd074121a64208868a5870d3c1cb52c1a23241a295fc52f0b194af6031883121c6428c873801104f94aee04a84e71101464e04b810701d941762e0905d0766464a95cc5b30b3d4ade02b8270a56b1e0c41552b3853e4ac620e8471255f113c956d1a700f14aae0fe8115235d231603088c52086055a954c30707d60efa953c6250d354a962dd81dea547469c03b4e4b9ca2190472552a18bca14e42cc461d81b2189490a46198c3a1cac30c523f814248fc10b529f821e4076027901ca53b0fac0f39144a53707c487c52998a7216bc2e985988fe30b243f8529783f20ff411c48bb80ce22ea94ac11706894a4e02180788fd718b43f552918ca61bca947c5bf0e754a362ee8616a5170da4214c42b08521bca944c83308991f6e049830d071e1f6a943d0a704f944e689c87a504f54a160e79285080b1034202873aa50b07343068349069603ac05b8526a50713c42315281829616fc0ed51f985de47e293fc31b02260ff41a0527d8a5e161a93dc23d23fa458a919d23304fd49e608b8348a4ef1204231527589be2202939c069040a03b2938c31d0e9d100e201873aa4df1d5c2ee8750a4db44ec051526b8efe213428852698d5a1a82933c10f2423012c908525187ce0ebc92850a58616090404990a4a4cb1e8c0aa5263830e414a930c31d0681497e18e8344a38f01a48e3525d87fa496e18d9124a4b30c3c87352578eb21d3a92ac5bd0e75494e1c781ed033d49461a883a6a49f0fdc18d834887970f2c076524d863608248d8524b841240ca924c6cf248f189435052458c02142a921c6af05f94756102806923a9490631c8462a47f1e0c3de523da3be111291dc5ad0e4948e613e8019089d48b6280922ca46f0dcc3795235860a18f435c5033865240ca919d0e108a548c6312865ea45f1e94140522d8e964852915c34f072140a60889028a45300e41385227a182467a912c601042d006e87c90410035488e278852285e30bcc178873aa44300e4221521d91021e5c3ba88332439487e23a807ca43b01e490dc0090899486644e8138a42f))) (q (ReplayFast.packedGroup 6 0x188c333870b1152221c45187210c5d51663209458a9cb17040ef54e38b4a14bc2a44fe18b4a14bca6f47418e823f8483454e1826a4bf2a6dc1e529b5449e0f29126a9bf21442a454dda97a181aa6dc0ff215d53663788380a9af047487c54d583e643e2906c2e9241907360e6873aa9a716cc26b4f37851e3cda906c01d2419534607980a2a99f16fc97d54cd80da01ac32f54cb85a60292a64c8af0e1d1536428854ca98f2544201c40908051dae3b5850ea98b08f413d54c390060d8aa60d2fd0a5152fe3788568a97b170c9b054bb8e1642241af54b981f60a4c1828881215e1dd40028074a96f11ac7e354b588ea3ef2a59c24104e952c6354826906c652be9f38636a1d30c2c874527b851e49eaa56c783014552ae4639114a95305b40f2821aa94f00a400e86ff029552960d7835107454f6e2d293daa7db4fb482754a3851e3d12a50c6d706bd527e41790e32082439ca4ec00f21f1526e37685649b6736cc6d2549986221f3aa4bc7fb06c539860b58e60a9231c043a0548d894a1a6aa44c465005a0074a4384448edb1db422a548388ca1a1aa40c3b9211551fe1d783e6892f107424b50b183d642c2a3dc8a928f31fec1ae540384ca444a9f9d3f30e1d4cce13486a90c6d4ad62d48604a55f006400392ae9dfb0ebca3c49d38d52500a473c7751052113246dd2b50145181e842860691ab04dc2a8460791b6274c30388d511e203840698239003a00ac75a828f04e2524246ac0e101a608e40348029003a2354a3d8ea102ce239a4e9c8db0c0e038c07080d300d6019c00e802b1b42421411c8d7d069236c41388d8f051a51ec46a4961826e3552473d48d1ccd236e9b083872901181e49090850c0e0384069806b003a00ac4b0823911b6274c132827128fe3bbc77e860111cd258607180e100d601a41c3902506fe0df43aa83e707324cca46dc8db12c215bca43895aa8ff099406980e3069201a4033947f1b0a3aa4799816f070e23c2a3fc0e101a601a403382931b0e356c1c382391ae605b44784f6b80da01ac0338d9b1e3f3c7c14c8f6a8c0f520c1c38606a2cb01b40348564a2bf01ac0338d9f1e420a647b74911851a0a3c6d84907a7ce0d7247fd15f0671181e30388f091070394070806d00d251fa303d48901c2034c11c80e300ce007401582711dfa2444a4886071b8635f4a3d828d24f236c2303c06b00d20a3c48a890711fe51ec3038ea110f6220c0b387fb104a0d7c1f7834d22c9524603480671d5a363c0b58ef29223038406982391dfa0074015827101c601a4033802912225244a43814b0692524ca4acd4d02d2356aa49c29302ea39b2488d4871221524607180d300d2019c014801d051e0a34a43814b0692523e6b081691aa13bf600e80291d6a5234a454eb580d601a40338da11d6a05ac77e548da90e052aa45c06b00d2019ca458d5d02ea3972a45c06b00ce05bc0b48d4e9d4b01ac03480671b0205bc7525489870a520aa43c06d00d252162988564922324542b78910a9074d84a40c0e501c201b403490250eaa51fe2f9947d8a7215926b1cdbb02da358a8acd159050551ee48a8213120d23461f6882511a136ce1468db2a6570ed499554798b6a06bc0ec495181c6034c1a4494184ba09944a048dd92f6254409b88dca8ef16d439d5475a7aa413aa39c06b00d20f741a88380a8e33c8414b8d8ca8df0a4c1478f32a8db0a3c6e2546b85263e72a34c01d005609c2a33c06b00d20f4c1bf54658ef620bc235844d001201da954c1e72551518e8548154a8c31d8c13e545f86a20eb41d1545d8b6a077aa2dc23d28b30c4c13e52038a16480c4235457809204140425455a07a118aa29c4ff08c5514631286a2a89f19449cd544d8d86189432d544b863e0b941a254498992511e21084aca88b047c0d053578b26424a3dbc5e72125067e1c782cb0f6e067c002801526ad1ede3db87b50fc21e1c155800701413ff61d78ffca2df07d418a916ea6af0c0c9ab544380c207cc83f54418a7610bc379543f81a603442108059007550f62ca9010a8770c2c141543980b2124c221543783e2055aa1ac105010d1f8e15687e32867206c35c54318d261bcaa16c3dd24dd279e30b93611fcd278e9379181065217743ab8703285e279c4f186c7285950be3609180a85b16ec969861aa857045430d5429876a076c95293ff824a424a9dad1810b5e4ed494c84fb24de460419485dd0eae4ef49b092d2a52317748c0926f0eae4ffc30b83730a621bfc2b09291201d4cb61d5932ca84f01ac145803101d9509645488870c5d508e1d5873aa84314c437950498ebe412298bc04b01112166340871290ab21542a686df0dc618d49f3835e90ab215442c888b10064c5aa0fc6e106c1507636a86d727b1506e1e993cea83307ec9a954178e021c22a0ac7370e6a504e0ed81d900a202e2a08c8a1108212f2a07c5a30b8a161aa06c3b50d6202dc17d51cd80424732a05c6a904c20ccc16e5247813a026c92353e38df64f8aa04c75d0e25501e22e865ea80b1da482f835ca50f4a1c03c540384c218daa00c09d013216d42ce53ff8a6217742b153fd8a32187a9f8c09d012e00cc00f86ad27e14fee42b8548a7f3025c017801f0132052c0ee53f78b82135a9fac6b30e854fce45487fb209d449e893821aa7e3135c28c8444a7df0d7c9f6c8031166) (q (ReplayFast.packedGroup 6 0x169c5fc56098dfa0d4437956078df6224a3b7c76f0e1558161a883a8ac070cacae9560191165482affc6a911254fee9fd888c94d309a41328a68abfb10b42b055fb8b4a16b45fe4b418b4a16b45a055f990ee20c22a5c1370a9557de40195ecabeb15ac2a44c038b4a16b460155f391122082af8c05b088957be29793aaabdb1b5c1ae4b598b4a16a45ac55eb8b4a16b42d48bfa988716942d48c42abd304dcaa355e78dce196aa02c6fb2809579612e8aacabc74f5c2a855c3ab862232af0c26514ed577e2d688a0abbb083496751118c461c0c88855db8ada2d82aecc3b7210d575e412912aabab14e42b053ab8df24eaaae9c20d07e1574622e8560ab7f1c0cadf552b8b6a0ebca9554c3a9861c92ae7c6e90e75573627d80ecab970eac1a883c70745505e446888f1006215ca0b8360ab9315b4aa355c789de185aaa3d41d2a8d571629c8568a82f1b8c2a74ff3a9ce3fcca0b55c390ae1542ae0c265264556fe333870aab7b200440188570e4a1b6c2a755bb8d4e5092adcc3dd0ea14c469888550ab6f013c24955b583ee07ec1d255b386a256c61ed83a0958740e4318466d8cf219b456155af8ce62ceaad6c6d520e556ae1d8931eab531bd437b8b6aab4f06d430d55a58eaa1d42ad1c3212b4308041f3559f8222021aacec8072587066c961559b806e00940a552dd8ada4b74387451b8a3603b2accc6fd0eb61ceaacbc53b00751c3609b870cab2b05742b35593826a4caaac8c38b19ad563e371835cab1b0874076558b826a066c0ee52dd9152214496e55898eb21d32836d06d24554ee638f86fb277141861dc911520c248aaaacc85711194226827908922292336aac88ccab0f14f401d55858ada15c45ed55838dda1582837d06f0e85551e83488a90ff62144aa355818dc6152aabfc1150a5151eea3d870ea79f0f349e755538e36554aabec8a90e1d528644987691152417ca50870aaaf74c442a7557987b60deaabbd05f06c555d6297940eaae714f43795571825615a2ab7c15f0a7a04caab6c5c5295555ae99783f0a39319d48e45569804a09c2ab3c1f70829542622e9508aacb15b42a85563867e0bfa98fc6fd263d558607382388a5714ac387555fa58641b488948c7918e41a2aaec0e30075556e28c8616aab322ac88a55578dea1be45aa555583ee03b2aa9c89311524452867c061219d55461dc889caa9f15ac2b68be4aa9b0c5c1a4554b91521c22aa4c55127aa0d8aaa3c54b2a8b1b8c1af52c98e3e4b22aa1c71b0e024b02aa0d1190e1d54fe2b5856d1679480e07e9202a85316eca14419f860e067a959c4e3256548fe079923ea42f07a490b47db83da1f6aa81c0fd2a0550963339424a8cb03f4a32553d8a724bb2a9dc10306754e2e031938aa33b03e48ce538789be4e1a9aec0fd26b923160f988c4a2730c4489c50df81fa437a819c097206553ce35794f2a52f044c94b54cb808e532a9eec5a527b9508637f942089a3042c268539189d64e429b8c66726e154e608b9376a7030c6c9c053bd8eae4ef2a9bc04501414ba62d192e8a6070ebc98142ab861a0aaa86dc10121b5428607f90a0aa6b139c24e4feb89c63faa2e8c1f50ba1232618788c8918700fc46148c18dea2302a97c5b52a5d549e2d89526a9fb016ca7e54f7840653daa96c04529a1548e18e9018a7e316e49f852db8b6a4b6a973c5a525cd47e608591f8829f01840a748bd821e22f2452c0f1114953be32089e4a86b1d64a91535784064d5a83ec64b29dd3fde3aa87129d931d6c8124cdf809250d264fc7550e9d325618f8ff68fcb168c2d589a48b1725a437d86a5012a023c04986af128a275413482db0fda32542c58c9f0e49162e64a89d512d2023c04a86a501261abc4a2826905b61f948788f39130a218c0488cdf1dae54b42e1858b035e26fa66fcc9513aa25a404780950d4a024c357894504d20b6c3f290f11e7226143f686fb058641f466f8724992b27544b4808f0d4a024c357894504d20b6c3f686fb0d223b2464a87249d931a444ea8969011e025435280930d5e251413482db0fca43c479c898510c61cdc048952d0b86162c4df85951d92415483e552d811e1a94049894505b61f948788f39130a1fb437d952d137e1c7439255338c825182a98c6df0b1954be0d7859caa5b1cdc39a952b835e166c37883a69e73024404992c29b5b140419180ec9b1736b46c582931e7136b6146828f1b5954a613482daaa4f06bca7d552586a20de2a91c3d30e9d548633582610d524c8aa8fc66b04c21aa4a8ec2a32646221c3e9551b806a00841385191a322000c00992a2aa330ebc1d0551788524a0aa8ac0130899544e957827ea6c74d8c34e551182d65262a87c6f106f954361648336a8c34abca30550b8a0208243a585f2a8770904a1d55098a72179c2b055078eae1d42a82c117022618629b7c10f06912f865f2936f17c13cde01f8f36a6af04c49ab503380ce0414819550388ea180428855018f4a0552a7fc23d062209eaa7ec2df229153ee299859aa9f31bcc8ef94538c5200ea9aac64d28a53cde078935500e9165e098859721253c7e78f82931e6d53de27c85950be553d6356862b09461a6aa79c2bd05ed53c611483b30eb2104aa77c6e70dda53b68478319051553ae871844ca9d3013c2478084a9cf1a9c31754258e06188ca12870a9147) (ReplayFast.packedGroup 6 0xfbab9eca53265e444ab9dc38f13ed5ce60d4859aae6f5c343795735808201dab99c11d03ca42baa37c25d2abd36a66d48d8728de3c6a621c25d222530866108c42ae6308242b3572f81ae03541f3572d86d21592b86c3532e1947a602a91e8ae4f41d41c54fdb8a725c2a6d4d7271b513f667ed8fd70e7e3f62b86c355007552e62798522921752244854bcd864e0a2a517d4b9145e15ec5e654b98aea15b451847418e021d027e2c06329712f4e10985ab17a53c1eb86965097bb3edc3008f0697a714243044a3797ba28dc5e98c269dc73f1c7e28f7d1f723efc6dd8fd31dc60c4c32081ed21bd5cae0d6859eae5305740c8572785320a346cc5725835208740ec57239b7a3e941498f80ae1314f4b84553f8b7e3f7401d81410aad2fbe2e183ca97bf2fbc5ef953ea2cf542c8b385f2ae4302dc9fb571f82ba0dfab8ec5612e371bc41bc52c98df64b225f7cbef187615ac62f4bdf8ae215b45ef571984561862b8bc3b9072136a67b4946f1b5146460329190ae2b01640a557138b7656628f5c12723d55c4606c80e904715c3e1aa8378ab1b089cac648cd919a3da414b8da8ae1b07f40ec4e559b8e230c72a570b8b6a1662836d113077241b2b44d3e122295a0eb4485a92d055c261aa86f29dbb0e3c76e5707a5a603b40559428ae0b15042cd570382c215a2466c295053e36621e5c8cd29210f261e483caac1f1abc2dd9048ac170ed4055833f05f5300e601960a95e709a4b074a0d892a40c2505ca0d0ae215d45054a0d95e615f450644c389861ceab80c52f0b4a1fb2a57d4af06b95bfe3338b6eadfb1a1c7e8563584d258d2b7dc1af0b3d3cde1698f36adf3059c93d56f78456187ab7ac66918d55bce339867515315bc660e85a717ed5bbe33a8a90a51b1d5c94656ed8ba64b6ab75cb1d04d22dc2b74c75f04625a5e2dd861eab731774adc558f9006563a3f6d69711710b763f682dcadcf1d6c3b856e58eb64ff2b71c3af07c2069c1d1564f87be593c1d0451d8a3a145407656e18b7e155ab6fc56d185958c6b188630a8a7189ca2956dd8a5e422e45488a710ca3f7c8458588adb715b45a948c78e02231ab6cc5a915511126444905f08920d72b6bc4950b0d5b560d795caada71f9c40f56d18a764d02af7c56d0b5257bab67c6ef0cb55b3624c88270f01532644594c8ad9715ec5224abd8cce19d455e53d5a7aa153ab64c8d101d9310e6218c28ad8f02cca7255e184d25782b62c6650e255b0e2d48b52984316a42d18c20ad83066c0ec56bf8b864c869909072a3db015c8f655e1abc22b82b5ec26906660b62b5dc6652d1d56062b781370ed241ac4299580ad7316a409b94c28fd309a43f482daad6f0e1c81256b58e0a1d12999c26926660b6c3f6c7ed111d5ace0a180b303b95a2e2d4968aa7bb16a42d18c1a909f213c9ee49f584c227d2b58c10d03bd5abe83d96ada65e0d7ab55c023006a052a28dc4590acd144e289851a85f301b417c53e99fee0d7433293e8ad5306bcb2f56a7821a022ab52d4e32ab218da88ed11d0ac55a8e0ec81db2d4301440a5569f826e55225e9c57917a55a7608a823901d2149ab4dc81f2255550e37a9542abaf084caeb8724ad33125495f569790c61622b4ac86710a6538ab49d66f2d2301540ee53d7826e4f5c9ee568f870e1c5ab46c36b0741589e0fd9626ad17168c60e5689984a16b460356879126232c3a356858a721bcab41c5ab17ed5a0609b93dcacff1174249567d8aea57a2b3dc38325ed59e622e865aacef170c3a856758b86159ab39c5fb07e157ae10983f097e357ac5f85057a0ae41a2b38c52f113559be0ec81dd020e02e2b36c15d070130661e3952497e7156c3794bf197e616ac2d18bf097e72fcc2d38c18a5971b549d54bc5978a16ac5e652c1a596200c1ae86dd0dae4b029dbc52f276d59ae2f392da97bb2f7451b56698ada15c42ba8a30accf538c5ad4bdd8ade15cc5ee553f985215dc5ea4c41985215ec5244b358b5216946204a5386660fb2523ca47167a2d942b58b54948f291ca9f85771669291e59b8571169928de5298a370ad6291a9ddc097013a034406f93ba804f0264013965caacb16a4ab2566586b20e8260fc5a3183d598e37a8892acc313e427d9638acbf0ebcb2883a303f60762aa0c6f52a8159761d183a501360d62b2dc09901360e92b2cc0d101b608e4940435986ae0d6401d56578132025c0ee56559de60fac79e56538472076a835c6fb20d559460ec81dd020e08e2965c8b32595593e191874eac9b0e84b25c6950de5592621b8528aa8b55142c448d1845a10523a1c8d10e85591e12e835caaef0c9c32f47e9aaee1fa2b22c35107ba0e8ab21c35107ba0e82af7c71d2bdd5906449963f903e0fc2b1ec269207558ee1698362ac731d543a656378a621582b1ad1152c673fd445486e128f158c636b8906ac5f21acb16c6a7117d58ae09a92faac534f9c9914bfd8b56168c5fe5627810e065ab12c26904ca29ba600cc010b4e168c6044c01988216ac6005623a0be507ab10c6290de5587e134826514e9586e376961aac3b1bd496046038a12180a602cc050b4e30f2b0dc2870cc54b1e37a92c6ac331bbc1d05117a22e41a2b0bc35128415856210961380b2110ab08c25d1575583e9f48362a5e30d441ec83a0a117422c0cd92f0ac1b0ccc802560b9842)))) (q (q (ReplayFast.packedGroup 6 0x3d542708f509ebb13742758f5cb0cb17f410c586380be03ec18191bab0c30fac18390d4b0bf090c95b56358e021aa4b1a585d8a624702a48c5c52921616e39a873905f55e260249788b0b3014c98a58578a624bb2c2ac05925f95e761c3979ca0a30b4c07a9050b0a7026c191979eb0a31ccc39881d8b09f0c44140553389d654cac26c4072351612e0788078b093079c0808796b08f1d641ea8750a85750ac30b5845a4621b3ac1fd841307e2b3253acac7150209a453a584384ba09845b55841b0822b143338acab08319bc33a8c60b07f319c3358c6ab07b19dc633494b93b6252c134896eb033010cc0c583b853e01f2c1cc04300ed1fd610c87c10fe9358e6b1817702d63afa75dd83902ee05ac75d5839b0763582be9d83902ee5f4ac1dc16d1b6160e66c7816d1ab560de149963ab06b423c14558338066110ac18c03f01413d4e6c9846f1ea560be81a92b6b05b04840d0582b8d8a0afc34e58298766076ac13d3a10589609627c8595288d608e27c9446b04307940b597bab03f11bc2388e96b03b092c327828ab0374e8482c5819853201d2c0bc41d09c6113ac0ac03f00ed604e06a80e90a490e4e1a68392b0232b748278ae6af0f465c9964e5f9cbe5e1c6a8553b812602446fb509d86124274a9d47d99bae37443ec8dd4b01f403430f580d876a1abcb89580b821a07e411c58098eb6187a912c1012449601e0879122b00b59440fc81d8b007012c0a54c63821a08e2615cc4f185615b46315801a57a113cbffc013003209d2bfec29d1a9d5fee18e917d202549162339244abf357e435c46458cce191295cc4a5257158ce2d785d70b35571e2ea95c70b3158c6b1986d32c6158ceb19870a91ff03ec47f8078a38b016c8e28272aff3136c28646278c4e117c32f57f789f212b2bfac6f10ac521c62e581a10f6221c2bf9c6ad263d5fc6312865cafdf12ac2cc57ed8a7a1592bf5c05b2e9d4c6e262931aafd31d6c38957e78bce3f6abf2c6ad1ff9434695584f10ac1073e0fb8099022a43420e6c1cf039945d602f917491fb026c04b82f511f95f8e3289276afc3010408f80f903425e1403b57df83e6535a8d7c11100ce08248d757dd81360c7c07657db89c6107422657d9823e078c0d057d7858a094c34d44018bf607a48ce43f588020fd439d57d583e6055a72fc17102d6397abe0c38328cd53eebe0881e8b6316c4a7d57d382d63ab2b3bc3b72ced5f4607d8078af9f189496657cd8b525722be5c311077d5f262d58892ad5316d4b5457c7835e5f161d783a2a1ff13ac11e90feaf87125434d57c1900e5efe1a78392af7b1acc3a057bb81f2085487e8076af7316fc82d5039a072539a88bc5a90ada445abdbc06d00d214e42f38568af6b36643208db6a58b0eb496257b3a59a0af4b0c52cd8d5e4b32bd8c3812f5f1bc42b257ad8cb22f32aadc5b92ab5519626e9464aa770c24a9d56e58b725b92b7dc5b52df54b462df92d0a067082481954f3875a53caa65c0f5299554e62429538aa6f03cca9b57a58eaa5e925a0c5af16815c162da9704ab531becad457ab8eb65ada8f1c16923c542ae18a90aaac7f0d5ca8c48a38dee228a942c10b2509527e030949ea9270a3ca4950e1a1c20a0287fc64121fe5162b1dc7cd0ef601d4003827ca54705aca32846b2082054400b8005254555ae04890b085ab0b54b1d53a3aad6413a16ac72105aa4e8cb1f563b91261da440f905f2c760fc2affc6f72bfd4c4637c9310af530cfc19e80ecaf4f169c3b452918b6e4a42bd2c74d06521d42bd1c04b01091b36366874eaf430164220579f822a443296ad2d50e15127e24f859887af0c749be43d587ae0f5407656adad5a5cfabcec15d0329558e0559562af37013c04457998d3a325433156538132025cb29579782be1594ba08562af2b057c1be5793ae1a55cabc8c15d25da5e3e378837aaf1b0d3c1dc87fcaf1702b426b4027875e026404d80db01ba49440135789820a02e20cfc0f5033d3d7e2da8f5eaabb0374aae578782e205946b057858f621ddabc1c3b304624a92bc0c52f0a9d5dfe2e1861a9ec708241f34f5fae16167c950820301d92f165e285a90b5a2f1a7a6cf4d1ebe3d8a85ed2e103f642f2b2cc5bf2cae0514b2c577d82520772bbdc0d72ac15de60fb9092aeef077c0ed812526b1597601d81ab2cb95dd61a8908caee7026484980e100755a560a2822b0c3607549ab8556aaeb5a54aba506f877241bc8894b4b8ba62d040dc861a9683174c96c4b3f96822d2c2d38b3eaee30d3cbaf573d84ba5cf2bb7c2c924555db6154922aaed707ecb978238aed3026404d83a6aecf0ee4b9e57658e5a077abb1c3b914a5594e06880db2ca55d3e04e974eaec317cca7b8f9384120e8a797ce171f2638dc1678f3c9c2f385c16482d31c59385e70b82cb1e5d5d7e1dc83929ebf1cfc7af575d950a16b4543575b86f259b41c55759ae1a5a12b82c1ad2e095d5e8d5859c868303ac1a05755862e0c7434e434181b20d02ba9c15d032d5d461009092ae9f108401d574d895a13e42b34e619aca399c7308d5490331aec40d88189d4343e40078880943f15b450f4d65ae9635940b88ea0ae9705940b38d7cae9310b425647fd8ffa0d72ba3cdbb1f460a4c7be55578df6555a9b0c88326c15d16192828aae8706dc0de8198ae8313f4231573f8772) (q (ReplayFast.packedGroup 6 0x39b2c60c6652fd227b2c5fc3ab2ed162f61e9926eb1771abc92350018d624002a28c09d01365142c5cd2490d3d5ab61a796aca8131994a0458b7852e0a7c14e8f18b16b438cbed58b386a25da2c58c3b52501360e04d809906a241326a1cd83316234f41648d42b1630b2c1678d84b15f438c227584990666122c56c09b013262ae1d583a49b0735046c182d31b4d61b6312986cb1530eb4171831b074e080407658998e4661a633a986887970ed41e5579fa75241f434e5611877253ecb9f52158e621c9c30f48eb991e23ac6994c2f89f648525afd13b1149245623598991a4d23ae2358d2686b7276c1ad8915026a1ba45af961111d6065468c84890ac923aeb088b5f185e04d437488eb157a159422c979eb11f221ca3cd4790dc218caa41c4590ac923aea41961116be1bf437488eb0ac9520e617835b031e520c5af8163122a323c65d8d0f0082047407d98a8ac2330bc1ad89152d92063c5a69611191d5e7e39887330226595cbcf5611808224541ad8c2f16be5844a41816319760474c478d3301fa62a603b98a78eea099c0a9588f8dd2158c2b284fd2afd5e7e375938123120e02a41cb5f2c2230bc1ad89150dd211942b2856309fa5b240c79483191e11d4abf8d32ae5304740a9427f847a0a3c13f56c98dfa58963438d18a9071bf4a415611985e08ac1ad4b5f82ba0d6a53eca7d16be098456c522980b648a42224b09ac4a584458455f98dc20d72931c6fd0cfd32c62428686985f0d6c09a972906b6058c48a8c2f196234640c3900d197634cc0a781e50f461efc91251b789061592658c48f169930be37f86e9198a33340c3804f23e615925a6c6fd0d0d28ce0268271048a09b4399872f19be407c17d48699052216a25ec6e90ac90d6e48a87310e661c9c37e835b02d205cc0ba84bd0aea15ec4348cc51962333463c838b06da1054931810f197e022c51984910c3d21a6514886894671bfc6118aab04ca2d32514c10d149523ae22e867e90d31bf41ad817519020e2c2038915097a15d42bd8173026a1bfc4758c2315562d3413295f8897b05d40b98169026a1bf437f8a29236e2ac45aa8c2f04ca28cc434822d097a101c52595f998f609b402d827100722966122940d088d292e02790be90d31cc4399886903bd28ce37e838b19723314c058c80945304d437e88eb071634646628c81045e53a2475c2312f0621a68ec8c78897b34646628c81045a53a21adc35b0dfa297a1adca190dfe0d6c52243cbaf525b221adc571146a15b45288a5913b65e7c5308a5913b62a5c1808915314e174c2e185710a8e151447581350e621ccc393835b07964ff430f81df30a2293451e8505013e066c35384bd10d216221e5c5c30dfa08c4307838b0796623c68a8d1314471374afc845291d7296448a81350e621bac39986ff11d6290c2a285470ae215b45198a4f2f3e296c88a88a910ca629c2e185d32956292c84585891446066c1dc81d9046228a2c53c7310e4e1ba42b0847f0c2d62968d397daa2334464adf58a38d5261ca54bca97157a08bc4f3579f8e6249bc8c0928d277a0ca455e979eb14308c430d589f857a4cb2c4ec5e9313705842b1435b8c461c0c38588a311520d6c443863293cf1cc439389e701d9626602d9576b12f08f4c4ac30504f9624e8d3807ab123132422348db81ee5f6c25988dab11f120468c588b82260bfaaa7c5df0c35314e617954f18a55bde2b896f697b32f64aa78bceadef15dc61155b7809e479aabbc6ff23cd46de37e856f026e2d9255ec6e903fa46da4f3c5db13cd2a5e4ed87310e4e186c30f85df1fcd2a562b6857514a1296609a87310e66595a4edc6e922c92456c4389db2aee15c42b6857514061cc43938a972dee04d439887332cae199448a8a951576296455e4a97826a1ba4adb856500d22a5c09a87310e66595c33286fd14b260fa54bd6f3152d56de39887330e4e56dc115861b03be157c0c8848719bd56de54a8abb08ba2af2abbc9db0dfa2b3252cc1350e621b9c39986e908ba15942b0865b0cbe056cadb49dbb10e1bf44ed867514b24ca409b8a5e94b319d433b957714b1622608481deaaef1bf4374983f17cb11748e04a598dfa2faa4edd8870dfa276c2b88c6693b7621c33281350e621b9c39986fd0dd255dc5b589d917ca276c09b8a59311615942b08207311a196c32f95b78a020c9cc4495b72b1a077aadbc10b020a124aabbd887026a1cc4399856d0aea55dcadb855f311628cc5ec822b03be337c0c855b7ab6e622e22e988cab6f1cc43938a3317b208ac30d557797c61ba42b08565040e199437395b7311613ccc449577311b1bf4c1f588b8a3e3142c44c069026a1cc4399965701d956de3988727092656dc887861f18a1621e37f9887185a1bf437f8675186d621e37f8aaeb10b08cc30f588388c2159a84ec1032139620622e8686b0ff1abcc3ec6250d3961ee1329688b0f3506c1eb9434b0ef1894360869cb0eb1254953528f8dfe0ed4947587384d258c2c38d3092a9561be37983710cc561b6360865aaaef55dc32d522180464882c35c05925f561a61329630b0cf1b04a1a5793af2600ea1ebc50107ad54be252952e9f2717c43a84f5d8a0213e49534f5584063e4a793c5392e912fee2e085bb0b6a2fea6d9cf271b66364a793cf2705260a3c7a04f279e4e0a647b94f519eba) (ReplayFast.packedGroup 6 0xfac14f909f0785661607386592735660e07c81e101aa039c23884e923220c1c1868dd71baa660616f8344841748d469d820b1bba13ac856420b841a05340cd820b192263b491a8d3b215a13842738de11bbe660421380e10316324402d900f2e9e5c3432b9572a15b048404881e1215948d607480d501c234ec05f830f062a0c246ea8ddb1bae506410282011b9e372c6e6816b246a66066e88043053a469291ac3db26e947d6036818b01da4d4c1808325063637546e98dd7048247d413e87d1103648d22e4c313052e136427e84f109ee1af46f28de11bbe11dc07e990b0b921442c49c63b08e2624c229597f81fa45d29b1c59126c565f60c5997932f764846ed5979860e0c546eb8de9022e13d48c4551388e20a5c31f9512a2ef18e48bb597789f23792041d933021e013c85f8083032565d608098e332e7639442687a8b2e34e9cca68dd0b2df044c8e35901a01a3782917d22f02a94e7623291fea3eb062c31f863d1bba47d46f448979bd213840818639060203ac22e88971b9601840f891591ba60c7c6ea9901273945660f880610022439c56d9101002a0a0a008c00f0022456244bc45f112d65b66f480eb01ae138427584ed1bc237746f2845f08ba18949b185d30a5165ae1f588810f760dbc8268dcab2d307940f3990286730c0c1648338b21f045c6f084dd09be643c6ee50a7a14e01e2cb3d0a922ad659664884dd09be3774c768de4a02b137c80a595b873a4d5c036820909fa4d4c0778c9132b6375c08793751a7637440b5996524f6374acb2d3a906e2658e32b86f2b2c3043c6eb848932ba379c14a995fb242374acaec10d1b9e02046f1816d1405656e1ce935704123244cad8ddf0b2a424c34c9066b2b7378c030816d0f196566417904102a93a8642388430f463a82cabc4890ca24ce42315955803e0274068818b1bbe379c04384911bc21224c5a8ddcb2a7019c08780ecb2a3079c1838880b29f024c18690e68503429c140519b860a0c2c6eb919b1ba965361478dd906de374a9a2d1df2689652e0358c91303201d46e8803d0486477c01d58b5b25e0404c5a884731ca378ac0ec30106060c141848dd51ba660746f45213851a08f418284fb1bbe64bc90997dab293375c14c810306124ea419c82c91ba9651e086935f1a7664bc14c80433269650e12582433266650c1d882fd0e6a077aca2c3f71bb1650e1258243300e0bd2ca0c2431ba264fc0118483010d64fe125825701b20434088810f1bae0bd4241824b1baa0b246f18de11b9e180401c8c9108c663b432886191bce0a6c5375213a42620c2c9ec491011564ee8929939880e3762c9bd9331a7564d607e8078b267013c8158dd8b263040c288592f88ce378ac96d9191ba6040c44a90e310ee13ac03299250c724ea49cd8dd5064a4e746ed992b83e264a66e5992786de3762c92c46b324713ac22947e3861e1f8ac90c36b1bb1647e20e8ddd323b120cc6454b3812652cac8dc295051a0a4c6f38dd11a76646486b8de0b23319042758103322a34ec6ec91b91bc6373cc728467322f63fc423591582060c4c149991388d654cac84c0ff03d2636aa19d9091baa50cc874590989fa08240339353021a373c0f29908b1b718f414a830531b6004413e9433a8661f42c6dc30500c6640483f52878c7a4a1cc6d59119b96643e2af8de4b21b0db46ec528780060044943590b812a136c8ca59098abe372ac83cdcb320b4d943e759039bb60ddc6e54a23861218ec2348a22b20321dc35c58ffa1c6114ac7ecd3b31f711bc6f158f9871a44ca44bc31509c2118c2af86391bca378c39f81f50d7a4e1c43a8896b1ef2024bdf47f5866e0fac0f387f4acd30bac8f44a4189024d5251bc3b50156077a517ca37145e59a42be857714813c062fe8f0095fb1aa43538afcb1eb14c42b158f38aea15ec6114bad976a15b45d658f1853e0a647b058ef975a0ee45c658ed8ab2423a74fcf0d1af605bc74f46458c46191287bcb21161e15b45824e5982de05d40bb8e58a09b03e487b4df1875a41326f5cdeb059e0b246f84deb9bd60b2c7544af195d22bac2b68af0b1d75c341bd57398b6a5ce2796c38f05653ca6c758f29060e3cb2c75c303061a3cd2c74c7a3029d639e44c98d5b1aa345ac72c4dd0c02119c2884025804a118ac71c1e502a9638602d8446a76703c49d94c998dfa0e2c64c55918dfa5642c48c0550dfe6242c6fc83b093162462109890b1bb4d64c6c58db86260a5c8ca58d98dfa0e2c65458d781fa11d4288917100ed63561ad8ca899570d6c655450d8f161432c69d3a9274e0bf2c68c6fd07163202c67d0af293e36f600b844c9b0f361c7a48f81051e36f26c3d8cf052e0a446c358cf9e360a746cc504da09a08041d0422384461862b91c2230c3523364669722b19b3bbc14b8d72b16f0a741488d74af4717cca0480ec9b6736ccc6798b7319a36ccc6798b71b092a3e08897a294f329e45348a8eb19f36cc14d829d0522365ac66c2951b01632e08798c9809e021ac63c10f0115426684c8444a7cb008c01c844483174f940c554f187a653c2c60c09701320752babc5bb23ad062e0c589eca813037c06d809d01325d5a0c5d8c1281219940c587132ca71cac396965283171c4c38b872b0e5a062cb2b58c5812e026c394872d05f9062e04b80990316076ac61c2cf0596))) (q (ReplayFast.packedGroup 6 0x3cb46f450f5a48607840aa80711ba60c440f080e901ce1e9c8208817214644e414782931ba2375c6ec929524f2406416f83e91b9e37541e180f901260904a1d873d21ea18e48098de8a27301c46e981e101ce5264a7f919f01f637443cacdd51bae0ea616f9294849b01c46e98297049a03e46e781f903ee07ec6e58dcd1bb6490c1d491390f4e410400390a30ef61e5431c984e849b09340388dd3052e07849298ddd0c7e11c4c00831114cf376ca868a67215201f2929d24324a554360fd82051b9e05ac6e55253a4a6377c04a824d1bc642b60388dd3052e42b46f2847900fa1dd487d82672716299c6ed525388fe494a9c9c6971ba94e2692180711ba6018c0f090cb012237340ff9906a4cb0a5c1899286a4a703a406a9108849b01c46e9829701d2035406090ad1bca13946ef824d08ca442625f8524849b43646f480c1049a1dd4921807ca15b01c46e981e1040e08240fe8dcb215a376a86cc0c1019a01c46e981e109da37941039906849b099c88380c100e2374c0f0824d1bb63cb46f2820703fa372c856d5111b9d3cb606080cd00e2374c0f084e51bbe641c0ff8dcd0d2e37541208f2ca15703fc07d9017b26e373a533c1e1040a080480b8dca8fb30c2419d479580ea01ec07e84711bc2403c6ee43a983f207dc6e590c51b9909360fd82050402373c86c8dca80e3649c3ca80711bba0ea43ec4071849a039cca0828b0106195c6eb8dd91bd20c24c998dcf00e20784648836b06ce376c37983eb21421fbc40783c30e7e15646f247d9b266373c1268de91b96020c6eb80ff0fb265ea4fbc65105151e566e5807103c2039c69d924313ee03e46f1938920821dec03e807508f211bc0218de71bba513c6e8424d9b9601c4073824d2a1a0ea469d816b1b9e37640fb81fd03f637349a68de51bb642acbea43a99b9664cc91a8dce849b0354011824d0f2a42fa126c24d1a76372c106816b1bc60644884424d8486092c6ea824d00e203546e781f703f637341d48ddb1bb20e3cc268dd51ba2375c17a82c914cd42ae3d087a921d620cc855823b0486092c6e88dd505560b1c16493931bad42ae14597ad0c72193c6ee8de709d211c422949f79b9e07ec6ed81fd1bca07dc6e6807113ee54346f490c509da0c543d390ad102e03ec85549f79b9e07ec6ed81f71b9a01c407480e701c2036c126824b1baa0ea41c7958d13ed405e9a690f88f2b058c6e599331b9e01c40f0819306d6376c3ca99412a1a37a404183151bae03fc1f5833b24ca1fca3cad9330326058c6e58dcf31c61e843d8856706d601c4101934d0f2a092c9d4950d0c4a405c32d4795840637346ed92531ba901c6c9487951a76490c038479581aa405c3ca523582da378a80bc0d520391e560a699331b9e379c0418dd70536374402691bf217e058c6f18483201a3774cba8de0841713ac6f4407183c2039c69d807127360a2c9d48dd1330e375414c994d1bd2024c1878dd71b96376480b836b24f248d46f08dcf32ca03f40fb934d215d01c61058de71a76017c0f086390c9e19446f48ddd09d601c46e5820503fe081c0fc8ddb1b9a37946e783150e7e024407c879480e3082c6f3864f1bd219446ee84eb00e234ea80bcd3b1bb20a646eb840707ee48d46e740719bba37a431c81e102aa1ea4419845308aa01c40098017215e0c54cbd420b9a760354073829f1bb2375c1b7836b1b96082c80b8dceaa1b039c145864f1bce5eb46ee863903c2378c236950d02b2372c0aa87a9208220cc3bd845108a6002426e807b1bc25cc68068d3aaa1b5eb4073828b0c9e379c6f180d522f654346f2820703fa372c6e78a4b04155436bd68ddd09d266140b08dcaa2f70814b9851099a7607841218dd10086661c8848ddb03f608141008dcf1b964d3407c917aa21334ec12199870496375412683b72212373c0fb8dcd07525cea884c24b1baa0c341db8d3b0486661c0498dd10086017c0f080f900ea432c3bd877d0f821fdca868dd7331644246f28de7040e082c6e5598b83c217ec4ff84e91bba086c32c83e924de5feacc3cdd1053a0a646f391091bad66160f080e705165eb431c864f1bba379c0aa846d33071ea44198452a69f378c9218d3b3266373c0b68dcb03fe0752921cde326ca05dc0fc8dcea15742ac6eb52358416379c69d80f91bb6039c64886551ba20a646eb91091bd20c543ec8ddd0ca20a2c9d48dd531da024c6f284ed219d442606a80e70c9e497c1a493a90762490a3ecc1e1062a13aca4f90cf0126004c6ea84550c724ea232ac243268d082e69d80f91bb6038406d8c91041637a43ec9235053a37446ec8243274e66141b386390caa37743798471330637941018dcd22121ea482088330ef64d1403b8541001222b42278de109c64d3a91acd3b01f2078491a8dd10086659c03a5235841637a469d80f91bb666146ee8471330601f46f287750406099c86cd1091b991f661058de91a7603e46ed81e101d2039c6eb830707d60a7c84f90d90e7a205c3fb92a9066e0e341638c950d9e375432c838f1bba1f646e6998304063792105cd3b01f2376c0f09235041637341018de50e7e661c84f8dd6b31360646e859879a7603e41058dcd040637946ed80e101b63244cc3829d1ba237641219983274e0d9c6ee86570de604c49a259879bb6379407c81e121b2205c855509f81f2) (q (ReplayFast.packedGroup 6 0x638e0af8dcb2faa046c01b8029005e01c464880ed116e654c07781131bc234ec6e7816b03ca43e485790410122000c3bd8dcd00ee04bc098846508ee40fc6f358b5a93a37a432c828ab0df13f427b8de50b0a377ac27c187217d499623c8de2a32b46549328639309b49dc6f3580180e20a5414b8dd732a634eabead7d532f60d546488315061a37a46ea86952ae5410e0ab90432fb523164628dcaafab374c1858dd5062637a464886952e11466e1898de900e213d48cd57adb21a4d92b9dc1f52e630db46ed5523909a64c28b8d171326154460f981f51b965436c868ddaaa0317e426f98d6a9ff093c12597e309ee1a8a40dc1e92029172631e8313052e09f43e8884d10361722a4fc67f307e379aa4ec4e109d6139c6f08ddd1bbe027445b509f863a03b41a4850128350f0e39e8dcf03ca03bc0688dd7064e01c4037816b023237641b58ddb32f20fac84f83c31bce204c32790fb273666228a2c16b03ca00148a2408383e243ec0308279329e37543ba8829029a003c00b888106220c1c6e98dd7010634ec9d486390cb222b46ee538983e205ac9a6996704f24d3e1028076a69b07c4030827900060024002804321f237443d487a3274e20cc31c88ad1bba19646f4925b89c20c5487341859bb607d40f38de51b9e044c6ed81f11b9607b46e6812b03ce373c0388185080e0da411c81b90742494e2e9909287530c5c1d4524385265f4291ac84721b548be28584af22ef458c80848bd89fe01c418e9953003e062c45e8de68f1b05b403181e9060a1e328b1c5830b9544e66e9823d1bba51643e8883309d61904229900d325e3782886c31d221943d614682951ba2435c6f350d986de4d927f5c0f902ee01da3c8c79103ea07a46ed8dcf328a496a3c8c46b04f213ac032830f012646ec440879720821dd44198feb0f2219046e993a71ba2010c03c99711b9636f4bea479181260c3c275806504f21e427f5c06504f21e5c41991768d7f0c641a282c70d6641f426e844b192213e43ed8ddf22f220ac41890eb107621dc86c90f51baa0c3c7f590df0d7e0abc1c683bd033a376c6e6935730dd43d618c82c709f2377c8bc882b21d643641728f5ca1b34ea41458dd5047642c618782ac8fb718e43ed8dd306320d2433f83851bb11f6e8588d3b0c72137413c806500e219046f48501063a404c916873d1bb643648cb80ed1baa026412087db1b99436618880691b9607c46ec952312a2373c1f4816b0786204c40a87a3293a46ea858c0713266373ccaa98b51bbe13e48c499531ba60c743208de8a15b4ea46e94fe3a93e1132533c41f09fa64cc6e797410abe378c6e58a671ba619643288de91bce062c80b990109c23f8a80bc07106020c2480b4fe383ca018413c860108e63a842884a678abe372c2ac974100ce32448068de114ce09e47f18de70c9219346f483132ad6373402780992e6d3f8e533900d1bc213f4c998dcf00e2062c0a88fe306020c1480bd9531bad3f8eba086390abe372c0f287951bb609e4a59956b1baa656c6e64a67a01a3784c998dcf0abe372c0f297410c7203342708de926aa379c0a8922e8f2b5404c27415185220a546e8901f1bad01c60a88d3b00e2119406a98c882a301c40a88de1040b11d46f140719bc605446f0807109be37941048ddb040e372c0fe8dcf04064d3413c860102da405c893407182a237840f087951b9e01c46ed8205040208246e5934d1bca48d487c87a902b7213486d407182a2378413c815b14ce1e546e780711ba6018c0f0831123761f047f18dcb040e37942fe9017269e086a80bc0d501ce0fa41f583491bad3f8e0388dd302a2378413c8f2d86224562533c1511bc209e40388dd3012203146e681ff0402372c8ac8dda8f2b05446f0827900e2374c0f0993303f207dc0fd8d3b1b9637349a68ddb01220c4492190ae84f303f4080901682b718e40ad8ddd04f234ec241815b1bba03a48ff42798f2a01c46e9831104f2299a3cac63902b637740388dd301d2378c92192771bce0a5c85680032711093634b8dde82b71e540a88de1049a372c0fc8dcf040e37942fe8de30c324d3c233815b14611e560a88de109ba09346e581ff1b9a02440f080711ba6018c0fc8dcf020208146ed8311237621d487390e3040e379407480e708ca378c9c3845327221cf431c86cf1bd109366f181511bc213740388dd3049a373cc9981f703f634ec6e68ddb01fa3f8a126c1511bc20404cb9816d31c50546b988f2d1bb607ec10282011b9e372c9a6824d20820542126c24d1bce3cb46ed82091bca543410081fb1b9e03e424590b11bba43646e6809100e2374c03181e10ef6458c6e887952375436627684e51bd2494c6ef479580e2374c073830b060a1e52858cf2d1bb608046e6809103f6373c07c82091bca08146e5934d2a1a01c46e981e101ce13a4a6a8fc5216241046eb830b0ef637548b183a91ba13cb61268de700e2374c0f080e7062243d46e581ff040e07e46e68de51b9e024407c92431e5a375c89c94ff0f764362a7fc0711ba6018c0f0938f1102377c27684e91bd237742429253884e4d5289cc3e924f13cb692190f51b9607e46e780f9040e37940388dd303c20a4c1f58f2d21b3086c2fd8de29e5b43d46e581f91b9e03e40ff8dcd0122081c6f280711ba60c4403181e10f7a1eec875888121b2) (ReplayFast.packedGroup 6 0x123c6ec81870111484ec998dcf0c02378a7f1c1e51fc544e6c998dcf09ba14046f2992f0bfa64c285dcddd1ba642ec6e892131bd2645489c8d3aa1770c14032827909b264646f484fb0a02377c6f28095083a64bc85d81e91b9e64cc69d97db106220cc851877f253558166f484fb1bbe14046f2992f083a0254032827909b2092c6ea8303271242eaa7fcdd721560a2c121824b1ba2375414d87f0a71307cc0fa9902a2db45146f284df04f24e9c6e8804322da13fc4fb8de708ee0a7403c877f109a14442fc8de293ef53fc4fb516db23601c4a13514580e213f48a283193236509a8a2cde308ea13f46488dd70abe63b46e59365329a1dd4133828b064a05540f88dda920b01c4c8d9188871f37641c78dd7061a024cc9480f906de4e246e58de1219e045c18c807109b252748c494551bd10e3e18682a9012665a407c806b00be001c195838f053e0a646ec8de71ba265ac12184d900b65d3cbf18ddf09c637721c7d92932d2375c85580073242376c1f5838f1bb20dbc1b38dcb329645148b6438f9bb6375404c8dcd2c0a0e3c482592982d664a2c8dc1131b9e045cc83cde1298337649c4c36f06d6372c9c48ddaa44f010c0778feb00f2373c14c81131bad483618290fb2202638a87ad0ab0a2142b66e581f1320d0f0e2758de3061242ac23783c31baa024c4fc8dd3323654ca4fccde308de0dac6ed836f1b964d940f898ce87870c2485583c32752646c6e9490b88de377427892768d0b010c18490ab2a6601e46e9877500d6441c0388309267a54cc6ea97dd1ba50f0e237953321590a063428de31bce18e448581111a7665c46eb84f51bb2489c1e18dd305260c146e790ab02ee661c140807c8d0b242c0888d3b32e2375c6f384f51bb2489c1e18dd30526373c87a8de302ee122c342838713f143d6cc38de28787035c32786cf06de0f0c6e5490b9bc6379c6ec99711bae43d48068d3b244e373c85584f502ee661c03e877b0f82122c85584f500e214a4486890b0bea03b41948ddb03ce483287ac4f500e248f46e9829321ea34ea913c4f500e264cc08a8d3b244e0a4c6e9923d864e193ca1352279bc6045485584f5330a48f46ea8775220e489c6e9832732e948f6c998d3b022a13d4648998700fa01e49b2803d06d2122ca60923cb30f11bc6ee864d24ed6616c998d3b022a13d4038809b0646614c8e3806d291237749b2807d234e5f6c126597580e201ac32797dd2736375499e8dd0b2e7107c52059719bce13d46488117063a122c29299671bb2045c93c84030d620d12cb3c5250b7214a2cb2c37724f245566ed83e922a965669b28dcb031642ac6eb82791bc201c40378795116e377423880c1017a6564886845300d618fc6e95955b272373a3cacd3b2156375c18e8319062e37a46e98dd50c7a0a5c87487d110661e546ee847127211e5669d90ab1bae0c646e98297063a37a431e83171baa43a43e68875102a0c6c6ed8795326f001c038855f1bca1cfc8b785d10f960e342c1981e8f2b372c9b290ab1bae0c646e9831b1bb60a5c18e8de90c7a02f43ca510d80e203bc13c8de1031642ac6eb910d1bd222dc0768ddd09de531c20e8ddeb16b1abc17f583790525f6ac0fd0931b99531e238933aa41b0fac10d51db822e4432893cdcf1a7605ac89391db1bae01b46ee84e31bbe0304066806b1ba6376407180d309b2324493d8dd1068a483417694c70c1613042935127a8aa01c4893831d236151560038031003e00cc04e818b1bbe379c2718ddd0c9a1214a2a51db80d660da893cdcf1a76375cc5a816b0182032c26c807101da22d46e999551bb60fac1e191db0bea449c10d8de30d9e00143df86590c9e43ec6ee981f1fd5476e6e783eb1a7662d406584d900e232442f999371b9a455c3d3881723b6375434a968532b70d9c6ec5937992264dacaacdcf1a7622d4caf5937a9ee377c2718ddd0cb263b414558b5864e60de45a8dd2afff1a6437957d58c82646c95ed2bd2ffe1152003c15f000e5fb2881d1791bbd1e962788de082a70e746ea402f82d6373a003c15f1b965f5408d800709b213f427b84f11bca377c6f081f3012a09e456d40078042440c0038de1005e567c69d402f805e375c85580372206118c31c815f2faa378c9b2815320821decc1b8dd30ca2379c23c983a805f001c6f080372206118c014802f00e21e9408b88b7221a465ccb64007806e440c231863902be372cbea8279326e37946f18a671a7665540a9936508ea375c3d39041316a428c3bd8dd300ee001c1414a67b266299c0b68dceb2ab378c0af97d502a61e9c8209365214611d43bd994d31c6374ac9bc279006e440c23186390a7a057c6e597d5023632440f984df15b602440088dcd1ba604bccb1510382be119488190410ef6120c69d99371ba662d46eb9365329b42acc1d9941afc6379ac5ac03500e21e9418c98b4b26f120c69d910320821dec3d390a308ca5f54c7199371bae03043d2593788ca5f5494d82970902379a94dd29b00f1638e14992432537001c13d510382be372c88181e51b9e64cc69d815382be372c08d936502a5440e0af8dcb0236055a3d2c15f1b960184bea811b006e638c18e831906360c5c6f48dd31bb637540f880932206439c13c8de10f4a12146f3863d2876428c24387a71a764d9494d47a588c618e4a1b87a52875))))) (q (q (q (ReplayFast.packedGroup 6 0x4469d8071093a374c4828319274e37443e5878d1bba22dc8b68de08f97004469d992732b11e360088d3b08e2010c26c92ac893b00bc6f4818b002234ec038831302a2465c0768dd50f2a0c6c8748ddb0f9a430440a88750eea1e346ee84eb09391e369ce80111a76172603e993726c90546189818b002234ec03880eb09b2054424e8ddd116e13f427b8de11bca377c23b990b0b9207bc0fa82411b9a376c6ea839d26ea08f46e8449d88e251820a8c0111a764384886402f831601c418e802f01d902260088d3b052e0a746e993a71ba100be038818b23b637840088d3b09f6377c27f8ddd22f220cc3bf8831214614046f284d908ee09e418e80891ba60544c9380771b96376480c802e82a3004469d8007192200140218dd104864d141ba88c481130044a898d3a804b0ff46e7401182a218e424e80110f1a375a008d901093a054431c80891bba00946f480111bce062c033807109ba11a43e5832701da13ec89c8ddf108e1074c57449d82a200446f3810f1bae04446f080891bba11a426e86392426645cc984151811237740088de7031605446e9849d01ae036408781113002375c6f092131fc512760448ddd0022379c0a88dd30c7e00946f4818b3266373c03380710f9612746eb47cb9ba602240128de90022379c0c5806700e20a543e580ed09ea42ec6f047cb8022379c14a80891bba18fc0128de93266373c19183291baa376c3e590e88f1b02246ee80251bd200446f3818b3266373c0338071093b476c18e98ed069237840768ddf07d209e426e84690a0210746f2844f03d217f441787c10436058c5254151804a37a40088de7031664cc6e7806700e20c9c9d48bcd273665a46ea80231ba2054407690bf010e058c23299433266373c0128de909ea37842808de50bfa09e426c8093011237740328511202a212418187c11bae086c1f4834082a3024c0448ddd00ca00446f380ef021e04446eb8de106060b2414d84dd212902260128de902a212740448dd10f1a374cc9f8bcc8f1b00446f380251bd222f46eb80891ba20a6c3c6884722020c14a624089893a00446f380251bd222f46eb81510222378406b90ab3266373c026939b1ba6018c18282950f1a212c3fb90a12052376c6e581e532c24c640448ddf02c6136c750478d893a00946f481510222378427f99331b9e107c231846532ba436cc88449d8022379c0128de9117a375c0c58067000e18e432c8dd3060a0a543c687f3220209f411d823d1ba2013424e478d804a37a445e8dd70022379c32c8dd3052a05440888de13266373c8148dcb1bc618043c64151804a37a427f80111bce062c033807102a203b23e5d1010fe642820a8d9331b9e00946f483291bb60c8c6ea88bd1bae00446f383271ba60a54850913d0fe500960088de70316019c00381510c7a18ec6e98ddd0f9600446f381510c76377431e8dd30c72009406b993f051500960088de702a218e431d8ddd0c7a374c2418087267200920a8c151320142766eb8dd1202f0c5ccc04a67868a0b1c85841519bc605446ee80111bce11a413c84eb3266373cc8b98e4882f65dc6ef415182a2036420b815109e23784c998dcf09fa37942fe861918ad105e22d98c882a300446f3818b00ce001c20b81511bae0a5414d8dd30f9737440268243093b107c01d4151882e00446f3818b202e64cc6e7806700e2043c8cb99532312375418d8dd3012609046ed806302a2079c2438de1050609e4880925a882f00446f3818b00e2105c6e9849d1bae043c8c4449d882e374cc998dcf3242376c0f383eb201a37842708de11246247c84e44178022379c0c590173266373c20b8de503d21f2c6ed8a671bae42ac24e90a094cf105c6f287cb1bb61cfcc998dcf03d213b40088de70316405c0338071021e465c6ea90e929661f3413c88751bc2121c8bf85288f9713b40088de7031664cc6e780713212375c18d9952882f00446f3818b202e64cc6e784170196079ca198dda882f00446f3818b202e105c6eb90ab093a40a46e598db09c237846f1848714cd127603180111bce062c03380070fe61fbc88092bb04fa516c6ef823b1ba2109c026803a882f00446f3818b202e019c038810f232e654c6ea831b1bb643a43e688150f9220ec087800700e2105c8bb87cb093a0f128bbc3e921d21f248758241077244cc1638342882f001c0388417077e12766e6838d2126160c2ca8ddf09ce647c24e5029b266373c850950c9fc70c1426e84690c7e64c442390e3220248e23c6c78d3266373c0f2830500c600446f390ab08e640546f2848314cd1e36c998dcf03ca0c1403190ab0022379c0638de308e605b47509930802300446f4878d1bba122420f93548f1b4a7c6eb981d2052378413c99331b9e4a6c6e58de3002713740f2816d08ce1e3400998ce80234a7c6eb981d2052378413c99331b9e4a6c6e581e500c213840088ddd1bc605b475098e48f1b05b42338fe280234a7c6eb981d3266373c94d8dcb03ca12246ec99031ba61e3404a8ddf263218e4008478d89124a6c6e5878d1bca299c6f1478da052378413c84e12536372c030929f1bae6074c998dcf03ca1e5c43c8dd93206374c2fe876b095e1e348bb8dde8f1b4a7c6eb90291bc24a6c6e599331b9e1e346f159039922655c1b38428a053013c81458ed89f60c74ca9529b809e) (q (ReplayFast.packedGroup 6 0x37a431d83092a2243ca017c06b004a0cac038802f1bce062c07694ff002234ec6f38477004a0a7c0448ddd08b62a62044c02514461b0c6f4402f804a004469d802f1bba137404486390c9e37a4184827504de0a646e8992d0d7109be85580111a76172401e8009008622b46e8883104861fdc8b4826e84eb004469d877510526492044c02f1bba009419580111a7601c49cd8dd100860a642e4877d0fee65241459605284d00be4fb865100e213fca134025802234ec6eb802f1bce00941728de10112374c18c865122d902261728de11bae0094036807108aa022427084db1bd2377c18e809d01d9022626582751baa0c2c04980111a760b946f082791bae022402f841721cd132e13a8dd91bae493c0c2445584ea3754120830b002234ec6ec82e51bc209e46eb802500be03ac26c84fd09fe37946f484552e7607cc6e54455812641fc3f08a6684eb004469d8275051e427213ac2e51bc209e46eb802500da02240388dd90996465c22a84d909fa13dc27f8dd11bca377c6f4823d012a516c18990a30f2209d2265cdd905ca378413c8dd7004a01b4044802f1bce004469d805f00e23754049830b21d244048518503099603b426c84fd20fe37943c8d73b2886372a265c09d09962472281cdd5012609e40088d3b00be0c7418d8de91bb6061492d44cb8c9219343514455a02e375a172cdd700e200bc6f3802509e211546e982e500da465c6ea8241050237a40448343058e50ec3e490eb2161115618c8651284d0b960178de7004a13c4242996708aa54e2012c02f1bce0b9401284cb09161494cb38455899a1152265c503005e379c01282e509961d8e6ef86bf89164422265cddd005e00941408de909d6022420e83a9089e20ac875834906860c5c1638dd5048242c21d4c01131f900961728ddd011201c46f083a91bbe1afc6ea809b232e46246e984cb00d2372c0088d3b004a437c1888762804b07940f880248d7f377404480111a7637841d48ddf22f220c485186bf2876374a35fc2a907520b940178de700e241f491e86a28a07448c6e943a99bba378426e80111a7611ac13c82e50112017c1d484cb1baa0d246ec831b1bb60614c7f994e899701c44a8919687530b94038809d2312374c6ee8089075237a49c984dd002234ec13c805f055237641fb8ddb030a653c20bd10128750ea626e80111a7609e402f83130a060a3c6e88dd9080e0fdc6e78ddb03ce405c6ea994f22022322172cddd01d60b941a4918309b2022401780111a760ea46e999391b9e03e435f8de1082e37a428084fb099637946ef90e3012a4e2c3b1d9451bb5105e0088d3b0626140c1478dd11bb20b7c1fb8dd5030a1e4486f84168d7f004469d99391b9e03e426c80eb01ca037c02f8071050246c4277919b1bd237946ef81e9012a4372281c0111a7609e4c8944cb802234ec14084fb220637821d4c02f1bce0ea46f0848b099616ec29043a981d6004469d993b071f53046e742e581d60ea41a280eb002234ec281834905ca0bb46ea8dd1051e374c6ec901907ee373c1c78dda8a0703ac1a484559922140a1d4c0891bba004469d8c910752378422a925f235213ec6ef917910661dfc2e480431ba20bb4281445589b237740088d3b01120ea46f0827908d61d8c95780eb192237a4a2c8dd308aa377c27c8de50f223754a2583490a07100c6ec445589b2377404480111a760ea46f0846b04f24abc3b18de928b2374c0178de7092a1afc28143a9805e022426c80eb01ca037c6f38071050246c42778de9068a37946ef82c724f211546e987951ba20ea444f8dd488ab107493c80111a7611544179041102a4e243d28dcb22ae65523d2d38932ca0ddc18a8dda8f2b1074163945b047a43fc3e4846521d61a1c85895ab05ca37522e4c46b326900960128dda85f311d42fc926b326902260178de705f246a46f480891ba619046ee863924ee03ac1a442f98112374c31c802f1bce0be492f83451bd203ac320849da4ee377217cc02f1bce127417c84811bb90be624e8465005e02246e9833d05f2378413c82c71bce004469d864109ba1f6c6f485c91baa1a5c16f8ddf1ba20a3c3c6c0430cc3629403c45c99bca09e40088d3b00be024c1858241328a376c0fa90b8893b00bc31c86811bcd09fe036827f01d90be631c8de700e20a046f486411bba13c445b848504ff00cc23140898c720c640448de124f24214a4f40898c7200bc6f393a91baa01c40448de90632509c17c8ddd002234ec3c887db1bc9022618c925f06920ec435798d2805f004469d818b005e18e4044827f1ba624149d387cb1ba2010c17c8ddd0c7611c46f4807909f61dd4c1b8dde85f30c640088d3b22da1e9213fc02f031601c431e863f1bd2377418e82f882a309fc02190a6805f3764017815101c6453a0a8c0111a7601ac6e9829700d265646ed8311215900be0c580111a76001c648802f052e0a746e98dd11bb2090c1b39344805f00bc6f4818b0cca004469d8071093a1e346e9866102a2465c0768dd50f2a0c6c8748ddb0f9a430440a88750eea172400892651a751e3624e802f1bd2062c3328071231213642308ddd2d9e1e346f084ef09e665f46ef8de5002234ec20e94c7105e205404a847106324e2487280f932b2373c1bb915522491e360c58007192209e43c68dd1117b090c9a2449d8316) (ReplayFast.packedGroup 6 0x6746f080891bba01b401280710502068c231935301da376c1918896834744040088d3b00be0094855826f005e374c18280891bba13dc6ef80950f1e1ec414984fd1bca4e3c3f7833b07d20acc6ea80710786376c19c873d25c20e341ce827b1b9a0054c3781a2867300940178dd3060a42ac0088d3b00be09bc0448ddd09ee377c04a879710f206746f084fd067237921e1c025005e374c18290ab002234ec02f826f0112377427b8ddf012a1e5c43c84fd1bca06746f084ff1bd21cfc19cd3871bc50ace1378025005e374c0088d3b052642ac8524281802234ec012802f1ba61194906419d84de02246ee806d004a00bc6e98305002234ec14990ab00e213c40ce8281031603b41918dd5056652cc31c900e856706740448ddd00da13c40388281031603b4194842a833b02246ee84f100da004469d8025005e374c149807108aa10ac9a98dd5033a44f441e419d878602246ee84f1033a18e4231841b0672377c13791a30931067619c8ddf01123774278807100da0f0c22a842b26a637540178dd3048209bc0128305002234ec149800721d21f24875883b05660e3429284af0936160c0ce981e88ab0ce46ef809508b600940178dd3060a42ac19c8ddf012a004469d826f1bd202246ee84f10526465422a8de70c72242c6f1445b84de00940178dd3060a004469d829321561d9a22ac3391bbe02546f480891bba13c41378025005e374c18280111a760a4c85580710c7a47d43b3842b9bb6105e0f881f532210f0e19c8ddf012a37a40448ddd09e209bc012802f1ba60c140088d3b052642ac0388465090a48348ca8de70fe6225431e91f50fb21af41dd8dda867337a413780891bba00940178dd3060a004469d829321560ce46ed83c3263211942428de7215a4a1c2af81f51bc90f0e0448ddd0c72117401780891bba00946f483391bb609bc6e98305002234ec14990ab22b2372c2af8de31bca07d41e18de708f24a1a1e1c3391bb602246ee826f004a42ac0178dd3060a45646e5855d084e13c4648903f077b0da46ec433981123774278826f002234ec012802f1ba60a4c03891f50d7e379a137c0891bba09bc6f083bd201d09be19c8de5004a00bc6e983052156004469d829304de42b46ed80891bba01b427084db1bd2377c04e924a877b01c40448ddd00da0ef46f484e71bbe434c26c8025005e374c18290ab002234ec149826f215a376c9a9996c877b0ce46f28025005e374c18290ab002234ec149826f215a376c0448ddd00da51549254339804a00bc6e983052156004469d829304de42b46ed80891bba01b403884df09da13946f08de91bbe0ca4869426f8112377403680111a7600940178dd30526001c0388c910aba157c6f18de509be13b42728de11bd2377c1409455084e434c23c83231baa467c8608775248600f4b8694f9201d022604480cb04dd02260178dd30112378413a8025060a004469d8293215663eca3042e589de1afa13ac64105c909be13780690672138c13a8dde867302246f08025005e374c18280111a760a4c85592bd2faa0b9631f82811bd109d60448de1002234ec03890d331f602246f08025005e374c18280111a760a4c85595331bd20a04191863f1baa43a43e890c110661dd42288009248509be012802f1ba60c14855826f1bd213acbea426f81123784012802f1ba60c140088d3b052642ac140863f08e243cc6ef86971baa43a4860877526ca01f2044c44b004a00bc6e98305002234ec14990ab00e2645485d846b09ba37a4a3086390112375404d832301da01a46e5827511a609ba13ac1f11bb607cc9168de484df017c90e4089805e374c12084dd002234ec2358025005e374c182829304f61f44860877524860024944402f802234ec01290ab005e0c041938de9063e37540448de104de3774270809313f23762137c02f01d65f8c1378025011237840088d3b1bce0a7c23b8a9884df00bc1938de9004a02246f0831f1baa024c1928ddb060242ac0088d3b08ca09e46e8827508ca138485580111a7609bc121803d04e109d613a8024811300bc01280111a760224172829f0916379a172c301064e37a418f8dd5064a376c23280eb2156004469d82e506721dd403e90d91bb10ce604990ab002234ec02f8071220e209c41c888132a21aec0fa81ed1b9e1cf41de8de51b9a183c2f982b329ee160c00c95351bbd0b961938de909d611fc6ee427980860a6403c877d0fee0ce2044c02f063e375401290ab002234ec0448de7053e09e43f88dd084f301ac00382432fd6090c017831f064e0374035800700b600ec21286a2811332440448ddd0ca24a0c215995b23b909d60088d3b053219546e84089802234ec044802f064e37a401283c31bb109bec959174811300bc193831f01d6192c3b184950d4500be03580252156004469d805f00e200bc6f090d31bbe02541378ddd0112138c20e829f05320a046e88dd91bd24e6c1b5836f061218e46ed8dcb03e21db2137c02f1bc201ac03884f101da00cc0c58de70ca212149414089805e37840358025002234ec03880891bca13cc076818b050237a413784650d0a3744a28939a84df004469d98fb121902260088d3b31f6138c04a802f1bc201ac01290ab002234ec04482811bd20c249c490e522ea18e4021939b1ba1022601280111a7601c40c580ed09ea))) (q (ReplayFast.packedGroup 6 0x45c6f080071ba606740178dcb002234ec0c28dcf02d6022406680c901de0c549a68de900ea1dd4041916a800f37640178dcb002234ec0c28dcf02d6009407782051ba2010c04483111bb60c146eb83f7061637540ce800700e20d0c17091a51b9a0e74a2e9092840b02241888ddb060a375c1fb830b043637520cec089002234ec0ce8dd3060a0c44185828f1bae376c6ea8dd11bb20fdc10d419d830a373c044802501a2004469d80713242376c1839979320e375a0c2c0250226054e6eb8089060e376c182995e811302240c28ddd019600bc6e5802501de036406b80d1002234ec0a98dd3033a138426d8de91bbe109c10281131b9e05ac3e798011482379a102c08902a6374c065802f1b96009407780111a76375c1499904833b00bc6e58025002234ec6f0935f022e373c45a8dd682a7032c0178dcb004a03bc0088d3b02a637440ce8de126be045c6e78dd702d6518cc0c419d830a37740088d3b09be13846f28de90cb245120a9c02501ae06146ee8153048600bc0088d3b051619646f484e126be4d940c88a02830b00bc6e580250022137427584e91bc24d7c6f491271bc9054e121802501ae004469d828b02a6375c14f8de7289e193c1058ddc82a7009406b8071022e52746f08de909ba19646ee408982a6374cc90808882a706140a98dd1047a47f40a98dd1002234ec0218185005e0094077936500e9054e01780111a764d940c2802501de06746eb815307d21de40c2802501de004469d8075040a000c1374153833a375c0c28089005e372c01280d7002234ec038824d04de07ac0f981e51b9a37946e7935f040a1dd4860827d1bba64546f4874b07ce467c0a9427d804a00bc6e581f31bca034c06880071922156402d841f21010816012802f1b9607946e7935f01de004469d820500f909be0ce8dd7005e372c0088fc51a7509360178dcb004a03bc0088d3b01861f3a0cec185005e372c01280ef002234ec0898dcf03ca1f3a0c2c02f1b96009407780111a76017c149828f1bae374408b81131bc2373c0b581e5030a22043ba819d000a42ba0cec02501de00449a78d3a811300bc6e58ddb03e2009407780d3002234ec00380891ba609bc0498095001e37546ef824b2fd637440ce8de126be045c6e78dd702d609d20cec0070126375412580951bbe009406997eb1ba2003c001802f1b960044282819d1bae0464126877504ce50da126c0111a760a6401280ef01b201e4ca3824c84eb43e4854981884df00bc6e581f1004a03bc0088d3b00be22043dd826f005e372c0f88025002234ec6f0935f022e373c6eb83eb209909be0178dcb03e2004469d805f004a03bc440877501b2034c0688007192214140ce8dd7023237641b388bd1ba2010c14c994722ea09366ee84773281067601280111a76044c1c74089805e372c6ed81f1004a03bc06c80111a76017c044949924f60a5c1498dd11bce375c08b8de1030a220487390af0eea4404002801500ee0a0c23586390939061604994fd1ba902260088d3b26ca00be01280111a7600bc0898dcf011205dc6f14089b24e374c1378185004a00bc0898dcf01de004469d805f01120a3c6e88dd906da376c0f383111102024c6ea9375049a0fa40ce426f804a643c017424db24e374c0088d3b01120a3c6e8802f04370b7c1a14089b24e374c0ae81852182009401781131b9e045c6f080ef002234ec02f808911ae467c87d8dd5321a376c0f3831124b622046f484db0499068e2fe85ce833b649c6e98185101e009401781131b9e0e341e38ddb03ce5f2a0c2c025002234ec01781853236374a0c2c85b0eea009401781131b9e045c6f080ef002234ec0448297051e379c6e88dd91bc611d40bb86011fd615fc01e854329fa37548f9830b1bba13748c8836d03090226012802f0226373c08b8de101de004469d8de308ea05dc03e402f9bc6375cc938dd3060a004469d8293004a03bc017847508f237849af8de70112373c48587c102ee18e4b1d402f805e37742af8de51bc6004469d8dd7324e374c01280ef241a1efc42380891bc2137c2fc8510811300bc6ee855f1bca378c6eb80111a76009407781151b9e05dc0f485fb043637641f59730805f375cc938dd3060a004469d8293005e1dd441490c10752022413a827d00321142044c02f0eea20a41d48dd7324e374c18280111a760a4c8608de109ba113400c827a805f004469d8dd7324e374c01280d301a2001c648802f1bca156c6f1846f244e37441de9035268900be18280111a760a4c01284e9005e07a46e7935f325e1724c71800925121f42017c02501de004469d805f257a09d46f0846b243a000c2e44025811237740d1802509fa54446f24025833a37840448ddd00da004469d8025005e374c14990ab00e20a046ed93531baa09bc31c90e921821dd46f197ad243d09be1408ddb034609bc0448ddd00da004469d8025005e374c14980710566372c0f581f31b9a379404c924b1bd247d4c2642b3833a378413780891bba00bc6e98025002234ec2af8de31bca11d42fc920d108e43d2140c1a30112105c6ee41a38566375404d819d1bc209bc0448ddd00da00940178dd3060a004469d90ab00be01c420f81a321ce02546ef84f726a603b46ed83231bd2225c0448ddd012a377c27b802f1ba649dc4f2863d1bcd068e1598dd50136) (q (ReplayFast.packedGroup 6 0x8049a943f387e60ffc39d4ef782da485a777c75b0c2d3ade2d5856d30e13a9eb9f91210fbd3a862e195269d3f27dc38a4e318386534a713c6b11ff922563ac88949c130d44b54483b876620ea6f6d3a9074137aea9095f3225537a6109856f25690f0e3af85bb07664c941e14199828a06626f3c5b923ad3796358928e9bc704d4b604de18b5a4c226efc45d2c6d377637a95529bb716ecc504dd989ea086a6ebd1212e7d37561f1874e9ba719ec38b4dd1a856149430b4dcf84924ada6e6c43f088a01548184dcb89ea14a26e4c28d20a135e60c7808a9aef3d7c254989d01d935d612e826116d12f3e37b86f9179d358e37e8f270de5357e350869b1a770c8c3674c91812642e242dc85b1bd637ba5eecbdd1f71309e0898238983f0b0c12a4be18eaa5ada59ac5c325d9299e1bd837d064a60d2520cef91d6205ac6cc4a238c46539a4fcc6f925c9225644a875093ef14c497d80590886109420f856506d250824eec3c706a24bda4ecc6f5223525361e68895279d252613288c4921b179ca9e49058bce234e29c92ee918b1bec45087251116200c46248c98d5209a444387fb118b57e431848bd8c421b4c9fa869c8c8f0b8437692b88bef0ee4aa192e3118e22cc2fb86468fbf15ec9714647904a5cfa30ec6fb2d71181e9f092e2871f16a437d958086e309bc32e42b19f5a3d5c1468f86805b0dc439386ff0e5e0ac445e832904121d2c46288c9005a0ecc0ef812501320e3c30394f709ae5c5408b83830831181e28e9214871f181c91683710dd61c9c37f872f0dd20ac445e832904121d2c46288c9005a0ecc0ef8125013214041c7845d29ee442c92481af0c3a0fdcbd48c95266e4234011814a8c3b10641b685648c0f0dc437f843e871f1c9c37f872f0dd204943a58209065214042e99093073a4924a1e84ad2b3648542b28117030210621b8c32904121d2c46288c9005a0ecc0ef8125078e5d4415888bd0132181c916861d2d0a0dcc1b883650c4e5d640a1804b00ae0e3c6c38a028c0f0ca4104874b118a232401683c726ae48b4326864706e61592301c5ab0c050ac63a5888313b61d2c462802d0ebe416c15886af0c0e1a9433283b70d6627a4460894d12e261cc4ee460781a60ecc46285010b864c7c303875b245a5b9c35685250c3d0ac63a583290a0201b40359844805b0ca4104874b118a23241f383af0356077c158801d00d201b4a42814b118a0ca43a5820907ce0ebc46481af2a16077c158922d00d201b4a4280d3026a0e741db86b32f56526ca668665235200b417d87df13b22524a58896c8fbf23044f7402d805a00743568446856348b445e874b04120ca41f3835105621cbc30e86f30e9623141948209119202641f381af03560ebc0ef950b117a0ac41a8872f2da21f7c29897148fbf1cbc39481432f5600eca2997370c3e0a1c2ac851f0d0e197a158c639117a03bc19482090e96231446483e7035e542c2fa8501075e077c1ce81ab071a0d4404c862528421a8446984af0946147402c974f04760a1c12a890526b20db40b1818d242a0464a7c83430ab20b1c2228465121a27dc15887dd0fbe44043e0943b1c12242c6f649f79c16389c7158d411bde247626e92a2921b230c05387810f0e441c3e082b11aee357c485c1e5042d2416bba814a91a75d24a1e84ad2382566a464c1db305251fa462c5b50b76542a45ec74b04120ca4280924b26a60264928982927be16d488548b782e64892456c1712fc1227e1a794ae8d971784365874c912f158c2b0815f26d922563ac841308220f5c3a7486980b2566c222485b813e37ac75382d31d6d20f63af942290770e0c9d84831821a506240ac4e90bf61134434857e901f20ac3bb844d018201da3f9c29925391fc627784ac8fdf100487e8fea80a3076c02881d88fc3015c88f47db8ed21b6431747d98252565a3e8c5db0c3213c42b347cf8d5e56aa3e6c5a30b8a4e7c2c4466d8d420bf427d944882a7054c3e686730cd91f36b7a8c668bb31764b9c47cb8d5a52323d6c039058a0c8ca7a47a584ca13641b147958ada4b1a3c8c62d05c11de63bc87911af20a3c77b479185320a346ba47799de235cc1498eee8edb0e749ab42dd85ba18c23b3c6af057a0eb417e4763910e1feca0f86308d7f09941a790ee8d7b1bec80246858d0a1af4c6686bf0bfa51c235fcf25052e364235ed8b7053a0a446d185fd1b3d1a163428ef51eca17f47ad46858d0a1af41478eff0bfa3e3a35ecd7f0bfa3722342d46d1f15173e0ac83512af1154636c8ff48a070ed40ec44d9a7ce18ca265c70f02f21eb4458445f8a76117c2b2449d80ae01340ca449b813a01ac19395cc88e3027427c937a840b081471c8e19059238c222dcbff0d4e311222ad78f06f6158c1a8835508a3080c849442b86a24d2a20bcbcd0d390f0e3af83b325e50ef618490d487531ac4292438f9ac63a7a19dd4750aa10ce635782bd0d410b8625292688567034c08a97eb09ad0a0e59a8c1f184d0a0638e86f92e0109f6358972084df1bbc1bc424d89be07d4440421b86524dfa105c3b3082908161028f95059e3d02102c2d305963cc20cec72b2ec90616080927482a72f849b88bea81130154ba740838d9e13ec350402f812e0ebc017407182120b8c9bc402f81665972012c4a100231ab4953400782a6001c6e9997b004a) (ReplayFast.packedGroup 6 0x51c4490806b1d5e05bc79e828f1ee13abe03580691d520a3c757547593d200a4a439358a8e327a4478546d875e5292a31c3b72f8d515626e844ca86f160c0d04da380da01ac0338da309d2366a8b2c06900ce39646ac81691a9536860ec939903a927a64f4892093df01ac0338299051a36824f4c02b003a515413889e9070e038c069806b00ce0d248eb49e9a8aa45941c3806d00d627a4a1b86251fca27ba8b2c06b00d20edc1c086f122c9518638e97a6a8bb188c3d25459876a02dc35882fe9d6f1a9c75b50398d4e188c81c545580da01ac034944faa1e1592a25c1e9042d510e036806b00d2543c2b4543d80d6019c6d4543780da01aca19c6250d82198aa15c2991b41507e02c9690a7fb0d4497a439f8de60e7cc13494d87560f34b2d894ca7eb1a6c3508323304d4296852835f0dba1b8cabd53e18e4655229e8c4b311492c26025808694fb2c2453e53bd813255529dbc7270e62185a9d8d39d1a314e7e3af861aa73b4e74b798be30cf22b129cecbeb307a2b329c9cc5b2b0a30929c7c7330e62077a9c6c3b505fd4e2e0278483010e107c241804f2aee019c06880d92e1a118c143865726d94c6e98d81549bff023c04a8dfe8b23164427c9748a71310aca8c9092a70f2c7c1998bc2a6ff0eb41d0537b8aca526c378936ca6eb0ccc58e478b89b612cc285878b01494dc6049808f012a38a29b6d1dd2f251b363ab86cca6cb1bcc9a7c541269d4d7e3c9853b2b0d4d3e29f803aa69b15b455753398ace14e42f95337977a5bbc5e05333af1e1592992c4e10a214c6e2759982a613013413851c3809a470a979d27901d64662976c61f03fa185a8d2d1a51abd37663ab8dd8a5cb0ce427d92cca5bf014c13852c984660462963cb9d177a520463452c18d4e4b22120c24106160ab295ed7d92f0a4a8a957c6af0c5a0aec34e520982de482293dc73f13e149561d682bd23c936b604d8daca36702448d9525181aa03a429451a98c46099493d4ae18dfe4952541d1a9205d20c613493e28f3f5784541826104ca2b82346c04f088d0fd6376868d0b3d086e0cd883100ce04342da92af24a2027410d86ef0dce1a342da83f503f6066c3cf818f1682318a3cfc5b507ea07ec033810d01da0c940cd8b410f3d4aeec6180068f3f43941be421b8336019c086883124a216d4957809d0436191c3cf869ca56730ec2b78c5ea4a316d495781fb0b3a167c37686a30652086c3a5940904624942957c0df095216742cf924b0dda1a8a418c5b5021a019c04d8831095216742cf924b0dda1f2c34d879f8e6e1abc3cf81892cdd4ab63a783d70ea14a7694e81d4a547010407c817100e94a7e1a18fa0a53b51740d9529b81260c0c8735199822e14a224bc49723325f6a16ec6a90666098416e52898b5a570ca734afb8d521a9c57d4b7d967a2df45f48a9b250f0994a01866b2c5119a63348a22a507175ca83527b8cd618ca90ec19b243949d615d862d04a949ae3fd921e9ccf15ac733526585520e52831d06325d1497ec2e925f30ad498637a94a0a4bf107cba0413fa5f6617420f813ea4b71a9c5c3524f8ada4f6a921c6c1254d48f6b86803b0c5a508291cc01f3065489e1dc9120a43f21ec40f8213243e41ea911cf471f460a347be521facee181290ed4fb07dd485e27d84aca42b176c30d52138bbe626a906ce5902e635260b68d48a3eb0ca41f351f387ce5e42890c3ef224244528f1cb870d4e2e728ebc67f1b6546a6ba0949aa34b1b1495351a3a0225d242b2519f8aca466ebc783252a1d430e06e970d2185465602d91f2a31b12149aa51838122161427280cea187430cc75517f81e24f428bbc1113279192632492769bb31d449468dd9277945b6106977ea2d30fbc40f88210ff622ac96f5167a8ea4f6a769c5d31d89051e0a392fc9d9b0ee438d88b90e8a43c436b975e9d8b14e42b14e999fbe4e0a533c6ef14cd35b661c85a918b922d67698ec51d9a3a6445a8d6ca2b3316c2b78c36a2af63bc6184dd79bae4b8a186c311061a3d9a8aad487027d453e12b9550a217174c8858dd0a28b1a4c2cc513d8772231a0a3cb410ba6569a09fc13f028e00ea7c3c1e31f0d37863538de09bb304546ec4ea784263a9a456c1e31159004e0808012a27307948ab512782026392891c5a92be923461d988d08c8b1c0c322511f8cea61ea826c1e52099446e0499862a21b03ecc1d510b8b5e571a884c3b32ac52d2e2dd8b4a833f07b40cf510385264e3224bc4e3092d3cc623b8f30a1ff045c6e54ddb8ebe376a418c067106143f608b9260a1eb025c8c646298c5260aa879c0f1302943a601f984aa1cb060cc0550e189de4c6a86ec1692fbd00ce03597dc804f00cc01350d98eb6556a365c7570d954356047953a836707fc0d950bb823a478a85cc4f92ec142b61d7965c9ebf14e47af50ab8a02459a854c6fb2581429e21395fca14b1be4ade50a3849658fa451c703114542862dd969496971cb45a5509d8d4e5a92840c6a9266541f635495288fd31aa43f4505181f64aca814c1692e95009e00f8026a02f16e49fe50158b6a5c927fac5c12d653f8e2d293b69f8b0d4cb104fad84da09c4122985a9f2b11fc9114f8f80ae42027c3c0f3042d2a3e0c68a8e9ecb0b2cc18439980d2026c122812300ae00ec82c839923bd3d5e27791089e63010c14e99349e4b)))) (q (q (ReplayFast.packedGroup 6 0x744ce93430bc65c1a478c52f16760d3c45148e3a73a16942978bcf087e2f8c5bd86ad05621c9440688e311ea2fa431292430d821a7424a82a901ca170c3a983b711e20e4247ac5a50a5e2f3c15888f511ee5614aa048f7803a53d4356875727e21d3c3a683e307ca170c28e80e5092a373247ac6c117cd238e31c88e316f923c61a78b3c91c71694158911891bb3784abe48c79bb2460244ec6a717c5220e15e9619067121f6baa914687f30fe41ce92b88fd714048d543f98d5a1294170869f0c4a48b2158c71b17da0fe4b3582b08fbf00749a797ef00751e261d7930089a31bcc211c01d0fd5102636097ce87ff175c9a143fb8b6647c21fcc71d17ad0bbe09b856f24d60d7a158c71f16f50aae841860884eb0ae42e080b7084600741d790ad00760e74bbe4273803a54ac97582b9269d09aebbc81de81cb1c747fd40e381f609d2070c047059e08fc05087890555034e00e86af24aa0af419c869f0dde37c48ed406d8226553202ec1172311007600e806d00ba0e14764406da9ba007600e892080d73efc7be86411fa501a609b93ec8053170c6ed401d803a01b41c1805c803b23c44b38273005201a4a43801d0b4227344d8856f026e57244c39167138500a613997b7110600a2034c05d00d601a44f7406d84e600742da805d01ca0384a3385f328850076a43801c80cf0a3463e402b9b3e36341468dae803b09cc069801d28e6017407280e100565b542f9401d80ba034c114820d04e62734071801d00ce238c47b94bd0e02445a033c01d01c6034c1068273139a017403580690af601b44dc897b0fbe22a445887fb10fe019c4638605076e16ac1bf89a1080e51a44ad9459069e591c49b406780ce034a036c273139a007407180d3041a09ac3808067222d00ae02e806d00d601a4015426b939a16a42bd820d00ce181443e813712e1019e02e806d00d601a42e1802ba88615a41fc94d8805301b403495c4803b017406982290056101c4da88f5005200740a5946912da04dc4f4402b80ba034c035806900ce0dfc1fe802a81c7034c13989cd01c626d4158805d045223d42d4856f0eb20834bdb89c305de0ff4135875085df01ac033802b803a00ac1388da88563038c13989cd136a16a402e80d3045223d42b78759041a0fe4bdb8751138609ae2e1860510f62144b40896c81c701740698229041a0ecc13980e307f209ac4e6856d0b5201743ac87510b86445c30286d529be21ea135c6f500ba1d644e6806b00d2238c4bd857b0e3e0e0437597b704d61cec4d5887f0d4a168c45f426b80ba1d64bdb87511356170c98640e3a8ce0172069c27300ba034cbe0936081a701741d9827301ca00a400e814b03be034c26889db26c21d6439d40d380ba0ecc00e80290296077c13996a301c201b403480d301c60b9c996947d2125038e02e83b303be0384036806b00d2019c01480e304d636cc4f48779041619941db83d3078e424c29c85690b86357472f816502e20cd2135c05d00d601a4177873b0dd6450c56d40e380ba01ac03480e308120ffc1bf40e380ba1d6439480e501c201b4035806900ce50f44a8877907f60e0437886ef06a24d2c2b4858329ee357c31c93971b160ac47598f6d1b3a040c48e40d380ba0ecc00e802902965a8c07180d300da01ac034802b068a09ac4b389e92f62066c02e83b7078e23744a0889c93d301ac03389e918ee353c1468d5098ef0a3c14c8e7284e70174139838311e2017413983830b7631dc65a81350056007413580e301a60d1402e82311ab532d6015801d04d6038c06983450052521c0a58967128227a263bc05d04e60e0c036806b00d2019ca3486af20921bac37394a707020edc1fc83f707a61de46d9867f18ee23d47f288f698ef01ac03480671cbe358465a829318ed35860b5816518e9357647a94ab11ed356e03580670ef201a475d97d31cc20a34a45427380ba1d7c56d8273076216ec6a1c6af0e7509ce07180d300d6019c00e802b068a09ca56dc06b00d21bac1be49ef86a20f1c1c049e980d6019c7348d4d052639b2139c2731b5126567398d51051e39b24a8c06d00d6019c78f8f6b1b560a346c4405da8d201744908067132a363c4f789511b6126564ca892105262544757499580ba51c449080e300d63ad4791912513de3dc202ed4711242038c6be9469224a0174757829305323a9202ec0e31afa2484a34912500d601a4033805d1ac20cd66ae828d1ab501760718d7d124251a472d9125038e06d44f49471132a01b4035806700ba2b6c6cb8d9b1ad634fc7528335066202440f590b70f02220426e8da30c1e457a56dc0e31afa2484a348e5b224a071c0da806715b60a346b7812103d6019c0368dab124252240ab90430f421ea46c590eb10664e446da86971a8609046d34adb81c635f449094691cb644940da89e9132a01b40338d891b0a35a419a8331012207ac0908adb09d213746c8860f1b19396ea38892101c601a4033948b1cb644948b2828d2929396e0ba816f051e396a8b2c06900ce523a6bed47100d2019c0158d7d256e48348b24d7d92a251c4490806b00d2019c3bc8ebb02ee05b4be9828d1ab927a6a38892113d2265407080d300d6019c4e68239042635f48b2947512a21de26bec99528e2273410980e113d2034c11c892100d2019c6be8e611d6a51d41478ef29d5f) (q (ReplayFast.packedGroup 6 0x4b8caa38a03026a0574aca949b0cbe4d0c32d419984560662366c9ef1b5a03b2365c6cb0d9a178a2a6c13720d24fbc45486e30a993bf6aee8efca637506c28094349d4f1c7caff4dd9870653c2313c707307e1c1c9ce8ea708ba4cbc6228dd903164c6c61698550c4e10cc1438d96a637295c2d2967d16d1189e332862703161bfc29892fd30aa4c6a9a7c45d24de1774ac1856706ee197a997c5d32ba94c069ce8dd982ba062c332879308ba1bb4aca865f0bbe176c14480ed13de0204b3f45e38eae178c4f78dd8a2ab10cc8aa4179829a05e275fd113265e44a26b9c7571ae50f0e1c183c28bab175425485989d4f3144383818b16d24e74c20863908ba4d14616856d1d4e2ef475f930114ad4d160c586ff0b7e14c497d843b08664c6e0a08d6f9b2235ba986c50107953afe1d9846502c60574aca838304523a7475f8fbf0b863c3463481e526361d02753c45d0cca4c3452b8ea730da31a2986c45d0316199483a815d2b2a30b43c9949b0b52551c374865f0cb604d414482870a024c3486852e38b5257a2753c2131d4e4b8c5ce88b1116621fc412930f20f631141db946c9d3b0f4c74e534385120a1c2809083261b36d403f8190a60316a4b3e52d387a203b2956c45d30b94aae1d697b2a4d714ec6b7524d876e22f2925d1c9153148f62d2852f27aa413a8b6d1e122da1d120a3c5b7028d48e62769094a45b16e430f520d89561a6a8edc3b523a702dc2e081da80d315d403451cb8b86066c2d851b18ebe08c41055197855222f28c9c5ad1bb90f0e11893df0786376a014c0292955227644e8be28d8b1b0c36280ec89ef1b0ca2684f7254d462617d903525bd459637b93c6a2bf084c6f550a18d52575a779c6ff2f71178e2f197229d3b0e0c44a4dd9b10a03b26b9cdd90e992ce60d38e5a966717bc07648e3afa6238c779816f1d39238ebe98d72906320c44718b3916652cf62f1875096730ecc2df86ff0eb247c2135c26b03b92cce47183b3106216fc4fb83d3247222524abd0933051238e41885bf0dfe255c47187552fca3a7a57bc6252c2d267e12b899b826a2cda4abc8e30eaa5adc5d390a117c6238c3aa88310b7e1bfc5bd8b3b146a2f6c109895720022bd413491130ff6207c8958a9892af1d5474f88308d9b0f8c36649319bb258e2471c8312142238c0c5899f133659644ab83b5314624c2471d39d106241d44714937894a24da471c8310a622fac85088e317b615ec51a48e3906242845f196e10292050409a86ff11c610d457b8f8f007622749d088f091c720c437f844311c6477c1a68b3295ef14c40a481410dfe10d46c88f8f1b2e1bcc6b793a10c422ce4478862f29922bda59bd32b2c065162599c2b10e1e550445487fb06be2cdc2d58b3296732ce4b188bea95ef2bdc59e48f1876a23c288cd1d305ed4286948883096732cf48888b3895ef09a457b4da18b7e428496881450456187c30d8055099e4d5c6d05117a73a34d26d6c2370c3d007600e8daca1a700749de50d1803a4dea861c01d26c942b600e934e929b00744a64dd9803a376284fc01d26d9420e00e935e827f007409f505d803a48f27c7c01d1f1d412e00e92aca08700748614d77803a35da792c01d1e490f0e00e83c2912b007444a4471803a11c23ecc01d0fb13fee00e9452912f007444b402f803a00ba7f3c01d21a5022600e80889fcb00749a24fdd803a5faa7e9c01d23b53db600e909e9ed70074c754f5f803a62a24f3c01d13cd0f2e00e83ca9d770074b9b4eb5803a5e8a54bc01d152d3ace00e97869d5f0074c3c4ea5803a611a739c01d30a5397e00e96649cb70074bd443d5803a0f520e7c01d039d37c600e90d087af00741eb4dcd803a42b26dac01d2b19369e00e8f5e9b470074ba74d9d803a5d621e4c01d0791365e00e953e8a3b007428e4d91803a5c326bec01d2e0d144e00e851286b300741ac4d6f803a53e26b5c01d283135a600e91969ac300749be4d5d803a4d4a6adc01d26d1354600e9380996b00748c94c7d803a4b4a63bc01d20b92fa600e92aa979f00749254bc5803a49325bec01d23952b6e00e91b081db007407649ef803a3f9a01dc01d007527a600e8fdc906320c45e849cd833616224d0c3ad134126ae2dc88c7803a1774463483193561d5437e883105622734bf28bc517c6238c59d87130cca252454c49cd906227344d549db87ba590c3458c9e939b1d54adc49ab97d62f8c4d588312cd60ebc5ed8bd72bde268444e49c388464b324d5d42d1061268615e964291c71a9c5e4489d8d522bd2418cbd1134222745bd89ab0eaa1bf48008be317b62bd435485a9056220c459d489d93561d5447182b117a22f2444e93b517b65adc51a838f167526e6358904a9357238c48289aa936b0fb415489b1865650324d5cbd1056226845e28bc917d6561444e93ab0daa58724d0d3b511c5261e2f3941a92f71ac4ad549718b5a3adc36986d527f6539a4b6cde12a9523762ba88dc92cf500c9f3952092b708acc0449518c4a5e624a0c3b30b825fca471cbd111c61d54b6288e3087e24845eb85a517c62bd459d86a904d20ac446249378d5a490a490c7550dfa400247ad6b71469238e4718bd091e31ac405b82fc91c72f5c21f8be316f6238c9ce8beb0d522bd435688f117ce490c360987f09420adc47a95850e1e23de7f088a891eb) (ReplayFast.packedGroup 6 0x5a4aad3c6c10d5e4832aaad55518a1567e28e9030a3df1bdc8f755978ab60db43a8558d8d56304aac3d2f5037a1d9a735cc510d4e301a2e4c0430b91303e95d8e6a95fb2bf460747ad88461eb401d520da856026c211920d007556163698ac2ab0314046af557daaaa1aa42b68b00aaf72e743548ae68173015405c5579973216a45c75577ad1630fc2d28c2495df2bbc3548bbcaae71a9c39255638b821294bc58d76981f303c3558b16989b1c6c38e8c4caab717640765539aa722c72aaac6a91619554e245861e8d1318b4344526ba4d6186a344c4230d12026ca1540b984d602e406a9092aaa330dc2d28c488a7f06bc2da853f0956167aa9fd55118cd425e31587ad8f5a54f2629c6d3212d2fd606b80d90d9d1a2621186950d120374a9f4bd997b25bdc62942338466065a57ccbf50d4e1aa457c55518d4e304a5facaff0d562fd2aa6c6ad24d253fc34d554b947a1a9c52b4ac38dee2b0aaa0cc390ada3172a9fc62b285640f4367553d894649a2a9dc4f90d3d29562ba8a54a5675e240ed4a63a566298a8acd15914bd4a8625492a0881b1cac2069828973f1c7c5cf4afb95f62c4c3558c0caa6b54d450855398d52319aa9ac6a914ad54ce7d88f8b051a3d6aa95c4290ac954a635695069b5b107c6d6526b89e614926a7d57324d600ea581c6252841284e6a6828d1a9d282e5058b030ae6284aa93c0370889544e55f8509154952de0c9945692a31b144a854b5a96a52daa85d50b1b3154462db9048aa1b3df40b78eb09f8365fc8ba80f11c7d18ee31d863d0c7e3f0231dcf770c763e0aa5bcfbf296e36eaa85cf7708d63deaa83c0830d39129e253869aa9ff0c8c16254fba856404c041862b207950ae34e869f013a108a791cf151b8e05ac76149119e4624446c782931e793c8e7b8942b1e4553e602c8444a16703cc85954f19e36386c1678f66a9bf010401f8006a96b52d46dc84671b6d52d623794b4a9bb142460953ab822a149a450c7d3054d1b7e37c88a1111618bc36f93aa9847561461154cd82ba3b4a611cc2317a151d6a3a96f0a9930f7494154c18d4e377217cc4df05f11f6e38588a91156221c3ed53c58136025c9e254bd8dbe153aa59c09b012e0bf29eeccdf1b3130f62d589d887c30f849ee85a5187952be07e807695b32b5c2d48ad8964f2c942d48b269b431cb41d78da0a94f4caca52d45900da23c2a4fc08b28ae4c5cb584f0385263c0a569cda304f929a65348a7904c22b4a599c5bb118d17c62f88b32a8033a5c6e381711e2937c60758df084e7500413949718ada25c24edc73713b54c9608193249ecb03c47b245518da215420d1c4df034510b627c842c922b119448a524582024912a38c101293d247607c891ca7db154ca3853d3a7a64fb24adc5bb12b51e262da878891070eb444142238bbe088a1fac73507e92cf63ab8b3c9bff02446ff52dd8b524b7216ac6fb05a937261828dc88cdb19b434e47db8dee1f6a865c71b23c11afe02f90ca856702b415946758cea1afa3cac5a90f295286275989285f303f417c4f5f812e3d7a6f8c0df1be121c60f788709aef14e46bb47f380861fca2a8c7210aa14d8e07f9950830b07a40c241a383d2068a216c42d26c5054614781508feb03fc3fa491588ee2452922c4dd2489527e0f49864a7c71c7c9f14e5f8d525af2602d65b1cbd2ff65fe8c04a727477c92bc059088d356e63e81d8949315c42be8a4898471c1c9c943e1a7ba308a1efc3e107be356a2f7d2570bde0f52a4ec2310b765e0c0929828a93335a41d054958e521cb417b54758b4a51d2a46c4ed019d0d2e175834aa2ab14e42e995d0846b1d7c11a90169eab5b6c5b14c59a34e605a2abd1550aad06c60d88c590b3a1bc47aa4c598362167a60dd5fb17ea169c60d4b83971a16b45c14c35986a15b462c548babb62d42521d8f314850ffe2d783fea28b1ac45704ea19d422ae25cbc57d0aee29422ebcb970b562e0a2a4c6db0a910ffe37685d7228a0ffaa29d3a928a5522672d823707621052a43c12d06f55216029805703bd35ce6da81de8bc7178c2f08d72a8ff14f4bcb547d84ba2c0282dc5bb0ebe416a54aca952d963092a3ac5ad17fd51ce29e815f0ac951c60949714a69b4d3455f546998ae15b461954679b224232a29c28b06320bdaa26c70318d9510e55f85a9155d50f606b80eb0a4d4e4e2bb9392a42714c49095419841217ca20bd3a9082d4fee145826ea7e31c7c5c951f5840247d29f7c5c32f792cf61f28b3ca7db45549854efd9dfa51b2521ca4f0ada290a9f3c4331b2d4f5635397c89bdb0d446f6966ca77b4ea49cd82f6a743008405c5391af1e60d29c0c531201e15829bec051017260a29bdc53931394db610f8412a6d35f5c34f53658326065c025959ea2b7148c8ad8117081d4d860c981970286021a9afc0d501b217ca9a9c05503bd4d3e37f85330de54d16c35803aa6871bfc4f48eba87c70f8c076530187b20f6c07652e38de20dd42b452df85ee4b7c17d46798cf219cc56450578e02168c2e290569b5b61542214d6f82863642313c20901d91536383983f0c4e19d4383818b1b5a4e7422e854d155e621c2989855290a10cc0af8d6e8a9b189c33a86651b5a1c1c9ce934f159e1c049808a030aea15349944dad8e0e189c33a939d157e4d1455793290b5215b422e818b0cca))) (q (ReplayFast.packedGroup 6 0x50d41d9932d06a2292434583812cd6157c249843e8bab261c0144205805250d4360802907a61d6446894350416087c41d87070cfe575400f82048aaf077c092975089731a9c5a24455b14629ca034c25d162500a62a68069005211542589869159d12c63538c1480d331a4014c06908aa12c453780292cca274c552402988aa01a425880291732447c55f44b1981a17542d585570b7e01a488a88b110fe22a443287fb08aa12e41d88b9d209e377409a90752a9615ec3b18c45261e415c10684b103b2066c97447638d5e4a3cc62964c8bab00a4628455780d200a4380871b08aa155c53785d50ec61e5453845d594de1c0438d8c3d0e3644544548a6b298262645554557897200a462886af222a22a442889d7185a15b4a71964d188901a625c86af29e61d9c8848097016227a41e492e50dde108c0d592f4805312e430184550aae2994537870109720f0c01487630baa2a1403489fa8bab4454454911f04ca3adc50e4029ac1e1ba43579109222a22ac454871b14d600a419e85d514ed299622a84b90d5e583c88486e9078600a419e85d5183629922ead3df0b761754aad45578aae12e253bc6f530d251845544557a7be583c37586e70aad29c65c0911f153d29ae2d68a6a94df1a9c4e995bc94db0ce497284ac94d71a9cb034a658e021c6c4ec954b2cfa30b24e9d11f170d1d8e5bf911f1539155e357910929e61d9c9728f5f13d111565b9870726522d1425c86af0ec62da488a88a71fbe274c94798c50aae115435986af16c65244b268b5a88ab1bfc2df86af07e627a42028403067a0ec4957845505c61a74c3f93fa88ab16fc0ed81df024a052490681b308a927a615e888331564aac27d8b388aaf1abc94798c5222a22c443f88af106e22a441f888707620bdc17f82bb016227a42df870716c629fc23d8b3b0aae4764532862508664d0a532d3a923ad1d8e25c8b69168a1d8c301c6ff0c051d8e38083c30ec500a68d883b70051274e5b1897116a51d8e5a995f5143119a6357964c8c071abca8844b98972180c3348afd0a9a628cc348a768aa31544ac289d88cd32dcc301c4b90a9a1c0430186692c6a2bec3b18a6b223e472457186212c2d1d8e3b1854d2c6a274cb678a6e93a72bec2a691151152221c13286368ec72bec2a6963514e64454454826529c21d8a334c4b914fe2b742a689d288f71a9c334847a8c07153488a88a90e3612e4301963514da56e45324a6d8a9a58d457d96d08c07180c2a68a6d13a744544b6c8a9110e274a301c54d222a22a4443870115aa2b5c353896d155a15d41e18a06897331a42a6871b0e02445445487fb16262bec5b489d909722aec6218b42897312e42a6911511521fec455875f0dea180c5509461028e2ada25cc54d222a22a43fd84b914e12d0e2eb96d517f9180e12e94e106c512e657d8ddd18365b545c18c43168616b45a7447b8b5615dc30185090b8a12e49cb847a9d6f04dc3b14aad9d6e29f431b4a6dab721c6c88a88a914e22994b1a8a7e94cb29ac5328a6d0b5a581a538caa1155a16b453856d1b0d2377456b85ad15a92aee55d8aa12d9f16ac53856cbb0921132b62c5770c055b066738cf9051e323a964c51f01024b22194c32908295af604c809d0b395ae61d994768a9316b42b88548ad670ebcb2156b182be14f488e56a584ba3ccab01d60328a51e2e07b878aa597050c9a947098d665f0a2a4c6f50a9222a438486d1259515264288548ad2b0ee45d04f1f86a259b267bcf1f19ee3622b48c2870701299e3768a66a89b1c2c88a944ca8231414a08549d8b7e00840a4826aa74316fc1d983f7080e60a40ef81412711255e9d08956a6fb08c42dd83b326f927761c189dc92af08c42dd949d12ad5a360ae8192ad1708a41c19752acef0a14a834bf397e60deaa44c75f07a650d498d8b3d29125752b37c3d3112959ae3ac8ef2accb16ac6ee565d957e16ac552565b90a258eab2cc48b0c2d59369bd91090b6a0ed49508d771cb60adc17b563bacce2d4ab1bc10f05fd58a67a38dbb05323e8ab10cb630aee2cea336c3ad057a19b25afcb5f22fd5866c64810d03255816586857715e915262a4889294ab15b452a5603a7520a1488c55fd815602c4362920cabf729842ba8c3897ab1cec0ef822b0ec129269d4968c947329245ea85751471483e2b894e28f4f483c3d355f58aea25b2538c7010e3644544ec88a914e257fc3538a6aabdf16bc2cd4a7194e21aac5504f71852e3dc2686d64307ba067468695972c9957a658685a916014dd653785a914d92b069ba8acc940b2b04502856f1561081606d809b01a2037406f9427217e0812abed5392aaa55f4b6f42058316025c1025597ae36565c1c055e181a203741a493ea84ab095437955dd8312124a6c5cd8b1da14f3604d809701a203749e64205840a36cc47e425584aa27a2876c3e507c540ae8ec905305f536ae87682409b37013c815980e9a1b06740ea839d0e9d33de78f8d9b051a36aa645cd0d19160a4c67b5375a6ea2f02aedc4a101d90b6616c96d314a5575636486c701d90d2e029834a943f15ec50f55bdab7a2b12510c5751441574660886a718c157361308ac2ab8f27bc30f55c5894a16cc95c859d0dda1d243e555c38d4e2fdaadec6a7154956e653986ab154956ae8c29952ab1b563458e47f18a321fc205cc26b0172) (q (ReplayFast.packedGroup 6 0x1b8453b88bc83630ebc2da86ad094a2e7ca9781b10dd21bb43058eaea9271be4aef4b658df6530a555c1451b4208ac9524a1b94362d942b78b5493ff4e7c54a49fd93fa15ec2ba8aaa93fb27f42b689fea73f174c2d7939ea733156c81a50298ab240d2179c05327326164179860a9cc322a445388651fbe1c2272ec0f52535105e9d49677082d36f61cd934a8987099c41484e91b7a5352260c4c109853966b0c9627141135660fd81fd2b492fd6b888bf52ac21b3a6a5c175292605bc72e4d499cc239646a4902902e635626a4ce591a92352ab13c3331421588e5808333175d58661998a2aac170adc17e42ed85da0d0a16cc33305b1581e8958af4abeb16ec17a81c7015649aa8bec0eb22f9558e0ef956303b9576e61380e72249549e0109526ab9f510425655cdae2255faae3c31b193d5716396872b033a07740fb8c62a37b14048de55b19eee13a47bf55858a9a2302ac0d2e1226a0beaabacac506662c4aab7c4f90be501b617e806d05fd55a69d497450741410e0af93d320860a2a83cc5c520f24f6a4bdc5b312f541de83b930eaac707dc6135077a0ee4f6aa43d4870de5556e1aa956eaa7b16dcae35511829a0dea990c705264153ee21a905ca9db0eccb37525f827e497aa70c05b0075537637c86fb16a55306baa94faa91760fc33f8f40a8ff0eb4b22543f86864e743438f40a7ab1bdc9ea540f98b64fee2d48c36980310dc60047cd8a5e1f326e6c6a91b994fc613e84952ae91876134861ca3e75eac06f80dd01b6027404c96b723421cac39691ab316647ca55ad3f11556169455a53f18b465b629bad6c316c52b665db85a9175d29ee1998adc84c329f42d48ad904c229ea56cd37504ca2b6209fc5311f8a04fa131d3f104c629ca9f8c26104d229fa9c8c35330d64f9a95dc6ad2ac529ee1348a7a9cfb1aa45394a078dfa4e441bf49f5800e4aec1698e7c93e727d44f98265140d4f4e1aa9794a79f050426853c788764f9a9b6c5bf283d317e62f85a918750f461d983d126d94eb662d85ab1825287638a8531143a1ca4395986b20ba108c210841f1d32158281cc6f70b5a40e29cbc15f20b9365e21a843d1b2d2ee65b285a916a92ec65d885a917712a0e3548a82982b0ecc1148c14a2471c6c9f8488d86a24b12317c88d0c5d2a0e1348ac28c5718ac541488d8db6448c446538198b653745f545eb8bd603b29bec6ad25de129474c4dcd8e3637324fac26913e9291e3838a470f26522a6e6c2691b994d0e2509368a61b05743c99083050e543a6e6c6f71b994a76354963ca4c3050482e524d8d8a4d4280dc347203662220acc15907cd483615d83f8a3af026c04b82faa39305749b0519b8a7600ea891c8572245465eb0c8194a3070ae4b1f50d181625272119c15d0f261174374978f2a1e466caca917b050e176c86880ed00fe08ca0acc0d502b2589a510c1ad144145b6c3f86a10d865d2282bd04308ae467a818c6f1213d3ffe02784449ebf1114a7c96c69d771fec4038b389ae702dc1da85c1265635cc0ed4eb78d8a0092757c6ad20621a6c93480ad00393a66ac0869a8947128c01d4de3816e0ed435685c1294a23c4a2c932b03b60adc15d9279024a0d24a1f93f6988344ec87447eb98820ebc5cf86ed0fd5310635685c1075e3104ae78b9e988306bcae243f98b6a5c141fc4a5594aa31026e6c7692c462b0a24fc5eb093d356e266905a879b170435893cb07661d644dc86eb079a3ffc80180b7265660a40928dcd1ab610526e6d7510f961d2c97743cd8eb20ecc1e696e32c9e4f3c986874e9ae70494b8a4d5b8ea21d3c101831d15b6424c2ca84d6987b2d0c7c749e993d2495260fc6c5171530560a196c6980b0ecc37797690c5a18ac0178dcd17df0164a724b9f894a5bea5c5c6ad26a21a6c16095da8fd7170425287cb2a5e06bc0d887ea97071ab425287cb17061b146af4b838b8212940d4859c96b32d645a94b818d0e34d25a1c0392ad10f26b0583c894434abc9064a1f943e28845c54b39a09e378cbdf4afd84ae0edc45e863095c716fcc35843315ab2b546e642f185e25dda4abd37d12ae424a4fdd8a315c90f7e1368028816b1aa4ae640af8d5a0eb415e8767016a02bc4fd809706b23014ad883df2baa128434f4ad585863012441c6a915b91c26a488709281d09e6252833911061bb413c4abb8a662ab63e592ef0d662fba532c2bd249922169918e9911090d5e1ab8a648bc71c6c5cf45e186a22ab21f1c7570bc6035c59e95d50e9a1d3c2f083e2956f1bfc2998fc527a52ab696295d929e52a863128eba953f41841dc9196950b1a9c3ed4a7785525c5a3edc6f50fb61b4c36893c694e3196424944b989722da2537d2610da21b74a5d4a658c5a307a50ec03728fd10b6376842c93f718aca9e48958e3645b241dc5a52db9206e2dd8d5a8fbf595c6b9476383de460a2eac10110350ace2e082b28857377c9c04275813609d21fcd6bd0fbd09e61fc952e840b03ec13c40298052619c0149435040a0c7498d83b308561abc2ea8eaf043e32d404d82fc8bab0cfca1a831d0eb20f4c41d941b316217c2215c029040a50d4383867f063a1d641e9883b28360ecc1a293ad22e608b408b8109021e22542ea876308561e54779868b274110ae0ef81d5253a1cc4215935713a753b41c04795ab36495a3b1c3d32836) (ReplayFast.packedGroup 6 0xbc05482ab0e5e1c9c95382b104da1b1401488d100e2045c26b42abb13e1894054802f03764cb416183ab04da00a400891f10d8609b401483510de662fcae5932d0756353c27b8c191fda00cc11682aa89ef09b4014840b05574fb4b6340a98c4a0d4415587270de64fb415595cb06a21894393802f0e524a9c0dd932d058662fc1d581a70d8a08b40ef80a9213d0aae31281bb265a421427b8665273a0aaca11868b2cf10aae842989f005e13dc332932905564e74232826d07560f1cae582b10c4a06ec1a898bf265a0fa439786ff19ae4a9c3628685024a600c0da814b280e31ec65f803d06de6084659468591a208b403881de8557587c15544f7878e627c0dd932d058213dc8d88231231e0d1227bc3ab078e572cc4f82b1005e18941a898bf09ee1ab40088c1f11a202b47e993f689ef619c84296d50c4a0d44c4f94210ce900beb6a986703764cb41608351317e627cae583c707564214348802f068a1a1439d82b10dfe03b41368eb709ee00a433291b10ce91a16ae583510c4a4cb4c5f98670582627c01786970d225b5484281a7171603b427b94210cca09b43af80290ceb3134ac68bf10cea28143428a1a8ceb3134ac68bf1159a0bbc33a86859292319a33acb4716aa2d7484e8b6a85df0aacc21961f15bd00be99686912daa18940dd82c306a262fc1e383ab01b20bbc39386f328825d240178ad5045a2fba177d32d2b960f1c1d5873b0dfe0eac0d588d1045a01c4b8a81de83775b5439583c70756572c0dd8415265a0b04c4f8345021e1cd4398905b230a5f949ca8ef3210a1684161835104da00a421f82ef0c4a619c3798c4d2e924a9c33a866516e2319c94e8b1c8ceb29c4a0342efab960704136872b078e0eac0dd8415021e07143988351210a55a433f8d0d26be2b343428c5a856345ccab342ab958e610c58a4147828e19d45f541d78b4a37720acc7252bee27620a3cb3b028e2f6c0ac8a3512822e9c109894d03ae2f8c4ce88f5112a2dec12b826915ea23c415c8d9683af2f440a38bdb02b228d44a08ba7042615bc2d4894d05de2fb40eb8be30dee0ac48f082ab113a14149f8827d094a2f5a4a0c941129b42145e4814717b6056451a8ba7042616ac5f186a703ae1bdc15891e082b30e2459d8be3153209945d38895041a0e1c177814717b6075c4ce82b120ea1c5c0ae968d23922f44332868126ca050c09e80d72ac216a44a48bdd1ff6056432692cd113922561778bed028e2f6c0eb83ef0ffa207436b834f1fbe2dec83985c30b8a25320a3c6fd0eb62254bf28146898316ec94c85d31696130430b4895912a051e0a38b7a912b0bbc8428ba717c62f2435385bb0eb6075c5f682b11d3e5fa4b76866528ea1bdc44a86d322c90e162df8e9e83af0edc5318b7b111a42145f18b3b153209945328a35070a2f4409b83630ffe075c5d38f0d15ea397c154946d034e06ac9c44385943a2cec1a88b03111a21641c2875b17b53c361a897c4943b0d441bd952514ca28d48428ba705de2fb44ce8ec9204a1c5c5ed872d04260e8c0ff8a1d17a215bc786971128da17cc5eb85c51f9d2876b0b864b143929961a8838725ed298e1778bed077242145d3494da5b62f5a47ac2ef17da0d3c1dc82132d5e04dc5e885bf14c90e161c28ba715322bd412e8387146a084c531881f0ff60d8c09a8137299e2f42177cb3b05de2dec4a68ba7285a23d24a6c385129923d63aa88f517b61d541778b7b07ba1d3c54f8bd12d661a54b0b4a9f8b5204dc2b7921f0a971fec428854a85df1d544ce8b3b069e051c5ed8be1146a2f9c54f8ba717a216a41774a9f953e2cea5f3c38529d92a7e2df814717b620c45f69085174e084c532d62b2d59051e7648147070a2e9a0a3c75b0dfa0e3454c8b3b14ca4a442db921325f6051c5f6813507725ab4b9e820d15ea50a430f861b200202ac2ed852494cb26745328b3317d9299659d97ab146a2f4409b904f0ff6207c3fc90f1069e2a643ad86fd2d5a5dc4b8b91292ec608340cd82a906562bd41da85bb281a076c30f861b0a060bccafa467590622fb45f18b3b0e02153438588a90cea2f9c311923924962f2233ac8310a9a2fb4380870b11522f8c59d963515ea26743128a65179202dc33a82572d12525c5bd8135111a4b9492a8d51265529965f1883117da58d457a86af0a9a1c0438588a71fbe22a49258a9f16f629944464a9f97c60ac44188a6b17a21abc5f68a9f27aa2e9c3018bdaa4971a9c925523997c6188c4188bed167658d457a854d110e19d412b86328ceb02dc4188bed0e022f8c59d876716f619d454c48c184ae00a22a5c35f0dc6152a333c3b90cea199c913906131462304a55876f01fe07a41879238ac9f2d0c53656358a9a58d299ad3351fe15936aba8bbcac7f1bc4b485607960e0ccc55c4a63ac0e2a624e9c6ef13a5295652a8a62825f1bcc81a812f1fb901f607c807cac7b019404a84e321cd0c16182828d298909ee11e828d1b920c1413d56278a9a0a5456656198246477c7c755e58cca1c5aaefc6652fd12bb611e8dc9051a625253cc1df03b60494c014a6994d229e4596825d15d955862b285670a724d7aa97c2fd05fe535618b936ea987123cbcd4aff95fe57945a740b98b7e4c2cb70853701713abe04b809d09ad35fe0b6816f1afd2e7e2ac903e94ef4bd43778338917b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27762758f83022236644ee8a711ef929d68a48f6694e311e42378f8132e63dda4eec7770f0613ac7c181111b32042c70d81171ed227747b28a5494cb4ecc531c2cb14ab1a5c7b349dd9ef262947bb847f028d25ee0888d99022a3be4334c1771ef913ae08b8f69061204446cc805f0216386c01f808f022a3be40778cef0cd23ddc2758f7d08de3fac3ba877726c622043c18f7503d2078c0f28f7f1d9e3ac44bd90b71e3525ee09580d106e64e647f247cbaa5a39d2334c47f022e3da418481111b32042c70d803f011e045477c8cef1efa05dc334855f1d621f2c2738f79097e401c2e985208f97079420f80ef01a21afca6d8da9023640a4a7046698222366408a8ef91efa05dc08b8f690612017c0858e1b011e03bc7bf85fb09da07a485a459d9086540a1e6ccaf0e750a0e37e87552fc909d625286ad0f964df474c8d5f0dd2167427a8e3123e109861e695772d061facabc9443050609d419982611ada3afc9ba43e1abe654821e6d683120a55da141c28315b10b661d78351035e51b41d383b705520b62130c275058e098453e85a915fd0a0ea21828313ba62649ba42838b420ecc141931f281d0a0e356968284eb25ec13a828314aa0f8213ac2752d0657a435883b30b4212942a083cd04fa50244ce84f50cd251dc53182e114e22992334c6e705c219a4538c2bb268d299635884a5234a09f405b9459221210345be8b8294c71bbc31686951fca23c24cec0b70a82129435887cb255e1a7c37686ef0dce0adc95c899d1fca62d21e6c6b1079a26e49e5822d043e1b9caea87ca92f757a4b41827512f655da13ac2752d0524364869509145d291e0ee82a9258528760d793fc84eb09d452393fb1439291e5238a1c94ab1c8c5314a4793ba16a43918b5330d2510a50ec2752bd2291c1418a1d120a317a50ec2830fd628745d883b50b4225045dc4a4784ea57a452a8a4715b129564ee8a6506a20af452a4a6396b261a455a4a55876a1c8c47883a704ae06bcb188b58948f27743918a47164e61a45454a4784ea57a44ee80b714ca0ed42d08723148e2d64b18825714c5291e13a95e9148e2774532872314aa378c12b9111126e2d8252ad63104ae378a523ca6514e227746108c2914ea22a43fd8a4713362d9a523cc210e4629542a3904f284a14e40ae8a4694eb1c3cadf8a5517be30d429c8be494e30ed488a9227077222a4459820d100e20948e983ed0656066c932940c93370d3c38793f328f6266c4594a658a9a503a531c8f1146a0aa409a8b3703ba567440f4a35a09e1fe4878834f076a23c4a2c82a906560e5c9d1819b041a474a50ecb910b522e6a50dd0ad2e5600ea4fac54d29551f861068eba84eb09d4af44541835a150495c4275aaee1bf42d083b52d062484a0489f5035e4c0c8e98351294a0e9c5a1951b0fc209d47c749f5ad0624844fa4a0583fa309a4fec6af076a0bfc8fb80b1241927d61da85a115b255e44fa85a918ba25045b149f5876a2d4c4a08c3893bb30b42d48c5093b309b41a18f40936b36441bc499d8b8209f45be85989337095c412899a929b1cac39483b50156622c51b47e38fc604d482787f90ff643c440f89b524551f8e2e080b7076a4cac0ee820d2439171e2e387e292830ee405b8941103e1fec403904f2b165efa4a0d73f2252083419591d328b2066c8a748f58df24292468cc5322c92276289843915a52256289827c90ab60fc8b2436186c2505c4008635107b215ca5e4819a5fa615493048138a624e5c2b148118ff62194aa247c38df64efa347c0f921691a1609b93e110a90bc6178826c8ceb491c3624627821a35e21dfc75b276e3fdcad291a1077e0db42b344f79f123ebc1498dc28783193c193939a877f4d54812853b2516158a1d5c5952fed0c16279862682671bb43778132856327d4607425f8126496210cd033005906ee08f858510e102a618a84ed22de1cfc40c402f815215341d5802f0376627c1e39085071a19fc13680290d5a097c6738f491e9e47c4201840b29163bd407f92a9102e1f0c7a78ef503ce0fa410a82190af63d8212fc02f07564cb416183512ad20f1c1c095cb037602a4c4f826d00521ab4842802f0cfe0ac441e83ab23e212bc2a6932d05860d44ab498bf078e0e341f48c190706100c205825f1f0a3dcc77f92a91026204487d87832996387c8ec8db31b4a4a8c0de8e7a84bf153412f8fab1e260a341828dc9218239243ba91d91b824a8c0de8e8a84bf04ac2a6831104be0efc0fa81e71e2e3c142ad828d09a261ac4fe8f1484bf09b42a68813102244043c194c5060a36cc12f8f0523b2534471c42b1815200a42a683ab265a0b0c1a8802f2ad20b04c5f989f2b960f1c3938d1f19f20ac418883c110264404a6283052d8256ac68743c18a9a0f1c68f86e70d5a4cb4160838d07d20efc1e081f503ce1cf469b8ccd1d3208b423840a9805e627c84280a9307e19fc177c26d19ce0aae1778a7481530eac99682c306a200bcab489dd313e0f1c84283812daa02a4394868b0d5a1a3cc1f874f0de650842ad8ddb0ce902a61d5932d05860d44017956913ba30640dd873b08161d6441e96d5317e02a4379909f00aa4fb40ce40a9878e0eac99682c306a200bcab48c19037662fcc4f9085180a60fc33a8ae313ed00be1a883c72cf606ec9968351317e627cae583c70756) (q (ReplayFast.packedGroup 6 0xfc7be8601096f3fac25ac77b0f8246721ccc9dd09d63dec07781050212041c6cc8f691df20fac0f38f7d0732000c25a43998c0205dc8c38fea834713ac7bd81a3073233bc27084dd09b63e0c7bb8f790ab250c21ccc3991c363df43298d99020e3be40bb84eb1ef61804c6b83991c36041c77c86531b32068c2758f7b01a233bc0028041008639d478d84b71f0616747bb891d1d62156cb0c459d8732386c0838ef90212194c6cc8f7d03462774077855f32e63ac446681e5241112de002800900063df43298d990732386c0838ef902ee13ac7bd860102123da40d189dd06124c94a6d88471d62438c2af844d1eed12d602f93630b390e6625a80d101b2068c06b83991df235847b486531b32277425b93b3058e0b4c1658f1b1ece016c8a445d589b63de225bc4b501a203640d180d707323be46b086531b323df42758f7b19de54340ba8e750246157c2ad91df1f1e17247bb44b581a203640d180d707323be46b08f690ca63664047805f0b8627742758f7b01de33b425784b3096a12dc7bc842130460eac76787b91f06138418485d521e61dd441c88810d761ae40f696b48bab194c6cc8f7d01a233bca8681751cea01642ea812308451ee625781a309d63dec2598f790b2233bca1845d581a201646ce43998ca6366401f8f7d034627742758f7b0c023fac0bb87770ef61e0c3e08f871d9e175425784b307311e2e2af8eb08ca7194c7bb89dd0906051a329c1051c36043477c8f7d034613ac7bd80d119de013c32984af09663de4210859130460eac2c18ecf03c61e2c0d0811b09a11e2e3dc884d224d194e2758f7b09ba043477c8f7d13ba4914423884521c61e0c90d81051c36175607780a28b933da478d85c92276532a231cecf073360947bc41a389d63dec7bf82ad03450cb67bf82ad8bf23df20d1c4eb1ef63dfc26f89dd07323ddc3298e1b08c63be408681131b323da401f80191ef212cc126878b065a480a00cc10d1b32044c7b481a309d63dec26f89dd01de006428588450f06298c452401982263da408684eb1ef6137c4ee80d901a233bc25786970d263d9c210944700321f7487d85c900b6367200cc2cb06060194156933d0476006478d8fdd29d639740f781f31d9e04ac7584463811e01942758f7b13ba17540d184eb1ef6137c4ee84631b32043c7b483031ece266442390e30d2e5f6c7bc446383d213ac7bd84df13ba03bc06c8463108e21cc28584af09663de48b1944688c700fc4ee90fb08c5068e7c187cb1ed2044c77c806513ba13ac7bd8a5521b6211c4218a9910de1adc0d14a9993ba2a2e871992294ab3be404784eb1ef627742ea47cb811e01942758f7b09be277407780d919de0cac18493250baa211c42288431df243ec3c18881236604342e481f31d9e36641268eb1007e3de409580a3095e3c9c81a8fdc8ca70e647bb8f7f0ca63dfc7bc841d020e3be40f481091ed201942758f7b09be277407787cb1ece53ac94d47cb80aa3de4084810509d63dec3e5914b0b9336646d485c91e351f2e20e84eb1ef6137c4ee88e68ca704247b484eb1ef6137c4ee9931020e3be403284eb1ef6137c4ee88471086438c3e5951503090e667bf8a9907323de43298e1b0f9704243e546539efe2a641cc8f790ca6366408787cb8f963da2329c3991ef21f2c7b481130ca51f2e184830314aa3e0a329c3991ef203242758f7b09be277407786530eea1dfc437884d245d194e77c803f13ba118a1ccc4eb1ef6137c4ee8ab5108e211487d878307323da40848113021e386c77c8d99007e118e7f58f7c873327742758f7b19de0c1c18483031eea3e0c7b383991c3612cca658f1b048a65cc02d8a8b1b32043423187cb1df1118e06c80d1083e120c01d84630ca647aa545d10321d10e667b3832b13ba13ac7bd8cef020a041c6cc8ef915163e04466910d1e624a8c5208f1b1cea0b9c1cc4ab593ba13ac7bd80ef0a1612cc70d810932623da254cc4eb1ef63dfc26f897b1c36041408481071ed226646cc8ef909d63dec4ee80ef0cd2017c423884321f6061400180769333277427599311ef525ee2758f7b1efe137c4ee80ef011e2664758806103e625ea4ccc4eb1ef63dfc26f89dd01de036406b80d113323be4086996f1b323da402f803f049a3de42138a9923663b3c55a917100f12ad66cc8f6913ba13ac7bd80d1220636a455a90f30efe21349928a8a956b04ac677855d1efa3e3c0ba8e74953300fc4ee84eb1ef603bc3ba884300f24c948818a8bb2e63e0a126cd99007e017c7b4808f09d63dec26f89dd01de035c259878b0a16480c16382cb108636a47b391b3049a4dcc767839d1ee926667bf81e9011e13ac7bd84df13ba03bc4cc897b9102033c42185830a1612bc259897a933308344ee84eb00be36642418619133127762758f7b01b233bc2328f7d08ea119c2398d991eee3e040878105021a107ccb98f691c363be47c1860106122a647bf8a8b03d240fc4ee855d00c23ac254cc4eb1ef63df423a8d99021e3da42338f7708e63e04cb98f83061213840868ef90c02041470d808f01de157c758806102da079485a4a8b89d63dec7be84751b32013c2338f77083e03446c849dd89d63dec26f808f01de1dac06784af0966160c4bdd0111ef113ae07781170216044470d8d99007e13ac7c1897b13ba01dc8bf8a712e8d) (ReplayFast.packedGroup 6 0x3c402f8f752e365c741838398833f00040b180191df200347bd82ad1c360dcc6cc950d03f23df40ba8e7501c23da40918239036a0fa4767842b1eea5c6c0cf8df11ece4eac73984371f064d6478d8da9077910ae00c8ef906e636647be81751cea00040b1950d03f206d40e58239024600347bd83cf07a63f9c8b0900b08565c52070c0191df20dcc6cc950d03f200347bd800101c2146428b8d6924ba00347bd80191df2183c7bf85f506e636641568e1b01e2017c7ba971b2e3a0c341ccc3992bde404476787631ef1038600c8ef906e63664a868f7d02ea39d409181f9055a386c078800d1ef6058c0009297036a3dd4b8d8ecf1be235a49d58f67086e03849ac8f1a8987062477c42ad80323be486682ac801b00340b191d9001a006477c82ad855a071c73a400d86e60034a868d9886e7058c066c0011495003606680191df249741b98f810316386c066800d1cea01149e980191df20de41a984c3083e26d47be804f02ea3662261cf81031600047bb846911b63de46d18fdd009e361c6cc935d0c7612d618e84fb238d0dce0068e7502c60004a7482ad855a3662128c4af087d003600c8ef9019a386c0b1800106e653a420782510132026c04e8ecf1ece3de46cc803f01ee14149ad800d0f0a3e0c87199731eee542cbed440f9b3200fc2828421083e3de47bb950b11b50dce02c93d3019a386c00c8ef902c63e040c5854d04a200e4210841f1ef23ddcb8a84b308d21c5c9f384351795094602c925d1369033670d81630002292c6cc803f1efa11d419782511f02233438b854d019a2a6a197c421083e3de446d8f7684a300040b18a4b1b323df40ba8e752a1a016409184751c3600fc07b825109023ddc46d8f79013a36449f682f9813a016467784d084a3016470d8d99007e33bca7c84430aa612bc051878521f643a46d481a3a78230f20c2c073028d03366cc85051efa124c17c80cd1efd05ee11c8a950e324562097ca9522b1032e07b850d014503263d5817a814f138426f8f8307ae3dfa00cc163000219a46cc80191d6205948ae8e74803319a46cc80011efa05cc44c8e748003000470d81091ed2032c7bf80c91df213ac7bd85fd09be277400c95230f8900660008e1b081e04247b480cb1efe032477c84eb1ef6068ca3883eb06e63dd2000c0cb1efe032477c81e909d63dec2fe84df13ba03bc04780190a16211442188490f061f04a3882170146058c0008047007e061478d8d9920a63da419780a6803300642758f7b01b212bc25994471ef103260658f7f0346036406a80d7196a044c70d8f69019239d425a87b309860b1c165812f1ece3b3c0f78251058a047c90344c3896a1e1406a80d701b232d470d810d1b3200fc00c84eb1ef603bc9e880a51ef212bca2344b5819239d406a80d701b232d470d810d1b32277487d90f3055b05d47be40c981963dfc0d181b51d9e07bc02c80c9049b091c13840c981aa035c06c8cb51c36023c0868d99007e044c7b484eb1ef6032c7bf84df13ba36a478d90e91f820b4c3bb830906061e0c7c18f6727a21a5c7bc40198b0613ac7bd80cb1efe0ab42618ef90226043425a8e1b01963dfc2ce80c912f609347bb80191ef1167607784eb1ef627740658f7f09be172c43a88490a21130e2758f7b01963dfc26f81a301de17f40f484c31eea0dcc75885cb10f21f1410b816d1ef9130e0658f7f09d63dec25a8e1b098651c41f58f69021e36642008f7c8987032c7bf81e909d63dec2fe808f09be277407787bb0f8a21bc42685cd0a161cfc2598f831ef21a5c186897b110201947bb44b589d63dec0658f7f09be068c08481071ed23be42fe81e9081e0dcc7ba83eb28e21eec43785ca881f13ac7bd80cb1efe041c77c85fd02123da408289dd01de03647588a4112161efc3dd87c521f6130c426859d1eee4c9493b864d1f050e7e25984211ef10e6635d8f7c825f068c37786f101ae33bc16382cb073d03362af950c819713ac7bd812f019a032c27084dd1f063ddccb9855f1efa3ac41cc840f1b32543425a440f9eea2774087810d09063da42078ef907d62e9a25ac1a30dde1bc44ee80ef01b2035406b80d119de366425a8ef9196a358470d8f69119a00fc90488ff02420b1c1658ecf073f0e7c7b344b59b3213ac7bd8601096a16766cc89dd21e601f470d810911990e662758f7b025e13747bb855f1d623df42708f8332e63e044ee83991b3254342ce85c91df21ea430088610b0315342c0412f9efa04bc0d183991b32194c1b9950c8733068c37880d1009e0e642b287b9883e3642329c12f0346366432983731d61194e2758f7b0b3a3be42e487a9109a540a2e4c59d22723be22cec1a313ba036406a80d7196a386c879877504ce0e6475890c51d9e0e6c6de822d0bce56821ccc373034504be0d186ef0de227742758f7b01b2035c0688cef1eea0e6470d859d1df204346b08d991ed20c1c7be865303da07c47678eb10abe3ddc35d90f30eea20a4a2a97db08363de41d5812f095e172235dc175036a39d2329cd99007e023c0d189dd01de45d46d48247268d16767ba820d0b3a3664087804f081e3df42ce8d99021e3da41f5830703ce0e6470d808f034627742758f7b01a21804329816d1d62157c7bb8d9100ca106cb654653811e42cc4c7898d2592237a2cec1e70732386c4ee84eb1ef6))) (q (ReplayFast.packedGroup 6 0x43cc3bb877b0f061f0410b840103ce3dfc7ba84f31e4a2f141cccf671eca3da21b9c47f26ed028e01f80f119de12bc26680a30c161e1c7bf87c1080105fe0908ef9019a366401f80f1013e00142dd85f5001a00040cd8f8703b61efc3de872d21f61e0c87980a308ca12bc9359696824303346cc803f00b20014006822b036a3b3c0908eb102462d040bf8f7b081e0c0c00984af09663de404e98231026052a181cf7b02fa36620bfc22b01e2017c2fa800d0c1e401c7bf8f7d1ef203843b185851eee0c0447284f118f9048600681eb0242183c7bf90c50f421ec4c1685830b0a401c7bc4121824207ac006916b1ef63664006877521e605f623a8f7c819b130c0be8f7b000a03340008f7d013e16ec2fa800d041a186430f872d03b605fc7bb846709ba0be615688991d610ab60f2890b08c61eea0bfc0590906157c0bf8145010905f600280cd000217d4006848d073240248238eb1028a3be448587bf0f4605fc1b940cd81ee03cc7bd8ef904564022009d0f301e249b2004c30101d90016002800908ca0034246847f1b323ddc0098eb1019a3de400c97db1c3620bc82081bd06e503366cc8f771efa17241814013800a000400984bf0855004e004800508fe3ddc2468d9908ca00347bc8013037a006470d401380020334004800509163e040c582ad1df23b3c0f1847f1eee3de4271848d1b3203e47be8465001a004c7bf84f3040e03b4180919080270be42004005819a3dec7be80590026180477c817d001211940068005012e02740c58e1b1ef23e0424784811b3200647bb40059d623dec00480051eee0ef4247859d1b310ef67588f7d000a00247bd80130c02577477c415b8a0203b2002c0091ef6004c7be86011df20014232800d09c2137426d8507014e3e0c7bb8f791ed2120c6cc8a650779004e7bd8009019a004c1568eb102b6137426d8f771ef21204241809d014e233455f417d824605f20adc013000a3ddc0ad81eb0a1900160028f7f03fa3dec004800d0002120424184fd1f0236640c580fd01da0c04ab5850c82b73df47bd800908ca003482284630eea056ca578d9882b70624009cf7d1ef60024232800d00023be4080815b090622647bb8eb109ba004c0f2830108c61eec42194a932620fa49b78f6888c720a4133844d002e43e20adcd991ef63be40028f7f1efa0024232800d065e386c0de8ecf03c648943df87a302b6125a197c101001a00fc87987770ef61e0c3e080a326b63e1c257846282b736640028f7f1efa3dec00681bd1d9e078c91287c10abe51947bb40059efa3dec0048001000a3ac444c8d99065e056c77c432f819a001475882ad824601640bec17d0295056e232840102b61f12002cf7b1efa0024232800d03e60cbc6cc847304ce0ab487c8ef9000a1fba197c14d0b860cbc004447388ca11ca156c00d055911ce07e84df0bf2462a197c4830acd0ab6133855280130ab47bb800d1efa0cbc6cc846f08e612bc2e48f7b09ba173407e8ef9001220cc3bf84ea801312bc1568f77019a0034bed844d1ef20024989807724da386a2e6c4dd08de491442390e321f611340048fea8b93003426784bf1c3603847bc4473855a3ddc23780cd001a0004bd084211ef20384bed8e1b105e071c0de87c11df23b3c20081e31efe4894a5c8f7a85f34324bed42ad819a01648f3417f80b204949b0814a819b00341568f7b1efa033417c817f028a28c20bfc2ad1ef611cc6cc8f7d019a05fc75882f9001a180477c81b51d9e4314820877b09d743cc1de4473819a0cbe0008b0885f3000423a8b091b3105fe7be82ad1ef6000417c847308ea3e046cc817f29d10be67be82ad1ef60be47bb80cd0a8600342af8f7f0bf228c42bf817d10ba48d477c42f9819a3df41568f7b001a119c29885c9024613ac3008ef9208e071c0be8d991c36238401f80e102920cbc7bc8d9105f1172629890908b3b0034a32891d20823be42a9d0c50a1b06d476744eb9efa0ab47bd8467019a150c0068a310afe05fc42f94651b31033606684651efa0ab47bd8543001a000429884811eee4b440a4814129d210cc6cc946510be15fc3008ef9038e386c0708f79013a417224bd0c51d6103360a282ad019a59fc38b983f1f010c0e000842a855b0ab40008303085713bc2934303860612346cc8465055a00047ca8f771efa150c7bc842b1efe13cc293442b883a003440a80e11df20ef60e38e1a86071484156c001055a3ddc2789648855b3df400684cf097e386c7bc8303055a0e660bf9008860712fc7bc843706063be47be84af0a860004758839908da3e040a2846f29d236621ccc41d001a20c440a97db092e3dfc417858309e617cc820820306e7431476743039efa00342678437097e386c7bc9047055b03846cc419faad63ac2070c46f0033107427188e721e50036000816300323be40068f7b06e636647be950d03f203840cf8239210a28bc2988df12afd067e00c8ef9001a3dec1b98d992a1a3df40ba8e7501c2058c09181c919de1834b8a86130c2a183c29884cd1be23742070c0191df20dcc6cc8f7d02ea39d40da80e11ed2006477c83731b3254340fc800d1ef6067c28b8001073235747b383030c1e3dfc2fa82ad1c3603c402f8ecf16821d8c7bc84210fe10e660068f7b00323be40cf860f1efe14642fa80e11ed20dcc6cc82ad1c36) (q (ReplayFast.packedGroup 6 0x1dd488390fb01f2001473a804100be082400084f31aba3d9c1db800d012e47a45e78305178a0b1c7c183011ed242c412f82af267a00540f1921881973df40028e75001a3dec30080cb1b320104c6b40cb9efa3dec0008f7f0016386c04b8bcf1f06083409d860102fe3ddc03a8f79083a07b47c0848f019507b60f6933a8197002c06541eda1c6211c893417f8002025c5e78f83041213f4076830106363da4992884b10ee1ae420f8483248104ee7be800508ca119ca2b84eb1eed032e66f8e1a814f039c7bd8d9901fa017c000813b1eea07c406580a71ad2653c7b340cb801a032a09dc00d1aa2032e4668a0280eb01d42398e1a80eb04ec0058f7f00ea3b3c2ca900680eb01d477c80051cea002c08f81e3065e1ef480387b1286d01d67be809d001a032c6cc817f1eee11bc87980751d9e0e64179800a80eb032c24a80751efe1654803800a82ff125406580751efe3664213842b099105ee000991c811700040c1808a8277125403a80cb800a0ef400540759b3203c47be8f79000a39d46cc8041001a01d4a808f7a817b36647be8f7b000a39d400680412a0101d600084ef00ea12fc2934075897e3df40028e751b32010400680bd00ea1dd4133886f21ba3ac42fa8d99200e160c2e1809d000a39d4020800d00020b947ab8f8108fe3ddcad894a10b963e0c0fa91d51ee902f600082e51eae23346c3847f06963ddc70d80bd05f23b3a043c0051cea010400684ef09e23de49b38f76802f0b1c78d82d31ed2027ca78831700020d12009c5b7087d002e0058f69010e366400b805b001a0c0c46182c70435002e0438303010e05ec1638d99002e016c0028e750276047c7678099023a3ac4005811b1ef603dc022800d0002004c87984af096643ec7bc84211b460eac1228f7f1ece137c0bf8ef9096a49fc7c18f7503ea097a043cf7b0002005c02d813b000a39d408e8eb1010e120c7bb84dd1efa443c77c8465008a130c1cf80ca802f027c0008f1b002e0b1ca7882d326f23da200bcf7b01ee001473a804501421e1487184411f0207b4027813b023e3b3c04c811d1d62005c0068001010e443c23284831df23df47bb8601247e137422781e703d218ec7ba8bcf1efd11060f68001203907b60f6817b9b32003418188c28277001473a8045001a3dec7be85070a1a05ec6cc90f30eee1e6c09d854311860b1c00984af238a07b210dc2cb14e907b6163809f0002125c9bc94f082f70004c8e8f7b1efa141c28680051cea01140068553095e05ec09d87990f3a1ebc43081ed1efe17e42bf41ed8842001473a83ab30463b3c2c197d9288a3be40f6821b1ee905ee7bd80f70a0e10847bb84dd0aa612bc02785430882123c0bd8f811ef63ddc26e8f7d0a0e143407b800d0a22211c42e858082f7150c2578f7d001a00042fa86010bf23be47bf847103fa0eac180817b1d9e060c0cf45539ef63ddc26e8f7d0a0e14340028e75008a032a286c46708563dda283cf7d1ef6001473a8045001a00047bc84b30a0e366428684653191143600680051cea01147bd8f7d1ef212cc2838d990002236cc8e8f768a0f11d400944eb8abe064a264c09d000a39d4022800d21e6004c25790110756160c1cc8ece898713740028e75008a119c06584b31ef212bc07b800d0c02449c42487c1042e3e1c0f48ecf07563dfa24bcd991e3600347b48da91e6d11ce00294cf0992108402a844682ff17f40bf442b88ca000423998c9085511ce2328421000211cc808858f092e3d5c7bd44978a0a1194002830325f6013c220447388ca000425f98c9060510ae6cc842b08ca11cc25f830288e740442d8843e885711940008f7d08ea3dec80384bf0b2a2d04a5c4399800a39d408f87750eee1ebc3c181a1000207bc0f68f7f1eea13e46b58d510731103e0a78eb0865f00147be840f000a39d40f188b71ef60cbc2008f7f0abe401c7bb858308de22b2197c1e3000a39d408f8eb121761ecc17981a0819f03fc41640bd89de17d404e80051cea0004022832f1df2434c18080cf017a07d47ba83211aa23d9c7b482cb01423d9c0028781220e108480384bf26164cf4c708f1a819f023c00280cf01e2103e6cc83bd8842401c25f930b0d19033e274806505e6033a197c08f09d201940028e75001a00040f480f3216a085c18087bf1fce1e8c0ff94d71d610be62fa80051cea047c274887105e7160c80340cd89aa10fa051c4af0966110402a8e1a80fb003410381fd1d62242c77c40058146386c0e38ef9037a3b3c0f18005000201f42678373019a05f68068d98819b3ddc2fa800d01f2085c3df87c121f6033478d9839024311bc7be40cda3d2133c677966905ce0bcc7b48f672b62446a03ec0a31c36071c77c81bd1d9e078c00285f5001a3dec08082170f8a213403e8f7709ba0334a858510819b3dec03e8f7709ba028c70d81c71df200142fa800d020200047be846705f101f6000807d323a366203ec0a31c36071c77c81bd1d9e078c00285f5001a3dec08082170f8a21343df90fb03a216ec000806f019a01f4c1c8f1b236a5664090834b119a12043434121895e13242ea850a819b05f47bd40a3800a17d40668d9902423be40518f7b02fa05fe078800d21e60cbc3bd8f7f0f82512a051c17f1d9e06fc0908ef9019a36640028f7d013203c42fa800d0002028c1b98f7708de) (ReplayFast.packedGroup 6 0x6c758855f1efe14a42fa860d037606e4767401b8002005403e8e1b00f6006c7bf407b8032366407880051cea010400681f329ae52b43d040458032366400a80011f0201147bd807b1d6201f470d80cb000a39d408e80191b320034c5390f280fb133c9bb407b802a403c2788f810316001473a80191b3201040048ef900ea3de404a800d000207e42af91c71efe0c04272807b1eea07d41b88fd31ed2233407d86be80f73e040c5800123aa5fc2022cf81000a39d400c8d990082005403a8f79001a136c07e847700ee1dfc42680451d62157c1968510808b003400c8d991f0211dc0028e75008203f403b877504ce43ec282818b002a002477c8001029a535c86281f31d9e3dfc27e90d3032a029a00cc17b002b002477c8015008a00640c1900880333ddc6cc8121000a39d4020804500ea3de47bb841d00ca002477c8095001a33bc00c97db101e386c419879b036e1dfc767807b2e6a047c07d876502723da412c92851e36014c8fc4045808a002477c801508ca022ca85404580123be40058e1b1ef6005403e80fd008901f603a8f791eee5f6c419877f00123be40058e1b002a001473a800d2e6a01168e78d98802b005403a8f791eee1074271804531be1e82022ceb1000a39d40069728803700248118ef8802b3ac400a8f7b095e3ddc0048ef90002006c70d80451b3212342b380618c1e52e2022c0751ef200340708f7c80373ac400a8f7b00ea3de47bb84e300123be40028e75001a33bc0db8ecf03d6006c7b4900d1b32010407d8f7d08de01dc2318774803701548fc9284802b12bc0028e75023a01d47bc8f77083a01940048ef9012a003400084b31c364e940db8ecf03d600540818f6905c60bac7be8f671e36411411f801a802b07ac0028e75023a3ddc0048ef900ea3de400a87a10f461ec4b1e81a1060216147bf81fd196a14047c18309061e3da41718f66802b07ac0028e75001a535a004c00d002a07a40048f7b020217f410b87bf027600240058e1b00c212bc02a8045083e110a030c0090016386c022806100be4f72030c01500123dec2fe810100ea3de427281e9012a003485a80090016386c04b80150b86000418080611d62021c09d80bf1f060c2403e8f68827700247bd8f770276119c7be413b80ea3de420e90e3001251547bd40bf89fe03b42ae989a810f002400a8f7b0bfa040403a8f79108e40b203ec3010012002c70d8055000233bc18a830f1eea3d9c9c282e309aa134c1f9834680c3001473a801500123dec2fe810100ea3de4272850f31d2211a022c0451eee119400480151ef617f40f480051cea120c7be80171b3101162328009002a3dec0f480751ef2003420e8f7d28aa20bc3e09224801300540f480051cea00340048eb1029e1e8c82087bf0ef6011418080bf042a0fa48068d9900c24a8a022c01500123ac40028e75023a011423280751ef213940f48095001a42bca6d80f91ed2632c6cc4009a01a366403e8ecf013207fc7be80f900be01d47bc801509ca07a404a800d000217ec04380090d1d032e23c8f7c80fb366407c80051cea017c03a8f79002a13940f48095001a161495e97d90f6a1ebc8dd87bb060208541f48061866249e47b440459efa00540f480051cea17ec0be8017808212da00ac20d00ea3de40028e751efe3df400a84e309b6139c7bb8f7b1f06011400b8d9900823fac3ba82670abe103a00bc20d1efe01d47bc801509c63ddc26d8f7b000a005a022cf7d000a29c46cc801789d6402200acf7d1efe083400b8f83002a29c46cc80451ef6002c09d8e1a808b005c7c18f7d002a29c40be4015802e3e0c00a8f7503ce3df47bf80751ef202540028e75000201846cc804101f23fac0f187770ef60c1c18687830f823da400e804500fa386c30082e323d23dea030c0171f0600547ba8f7f041a001400081ed00c205fc186801d040e064c80480051efe005c7c18001002a3dd40f6806102fe0c3400e82071d623df4106800d1ef6002c3008e1b055a032c7bb40619efe01947bb80610f1507b6080900d1ef505fe00b8f83002a3dd47be81e700ea3de404a88810f76003485a80cf244a17d47b48f7b091a43fa022c1e7000a39d4006800b2a6e033c10a82c71ed20fa487e4017802a3dd40f38f7d00ea3de404a80051cea0c540bf8e1b008a03cc005801702fa078e02f81ec802f001473a817f1c3603cc00a8f75062a079c7be8f7f00ea3de404a80171b32017c23790e71eee42ec3c5401788ca05fc70d800b000a39d407980151eea0c540f38f7d1efe083403a8f79012a000402780850326157c7bb806508da1e3c7c0878321ae005ca9b417f9efa3dfc106800119de05fc232821b1b3204ec7bd84f323d2133c0f1421b800211d42378f7b1eee133c1b9417f802a3dd418a81e71efa01d47bc8095000a39d40bf8d9900be010407c81eda1363faa0bfc0151eea0c547be8f7f041a00140008cef01963ddc032817f1ef613cc8f484cf091a078e1da83a90c16148a0bfc1e700ea3de404a800d0202180485a40cb8906157ca5b4015819605f47bf82090002032c2798d5d1ece3df403a8f79012a001473a800d01f200542378a711eee3e0c2af830f2e663ac200ac0f9000a39d40208f7f0412000406584f31aba3d9c7be8feb0eee1e0c00a8e1b01423d941638f6906364a5200ac7770f36)))) (q (q (ReplayFast.packedGroup 6 0x6e4f9801a82fb10d49a2417b8586053615a889c8297179496d413f8d8a5f3a09dd45714f104e67c983ca81c3153438540a396d2028c5b193270276051c0708b6f2b7e2da40518b63264e04ec0a380e116de188c38180cb16a61bd44b588a9115e229c443889129ce2d142dc88c716e61c6c09f8575143208d4a668b2f16b614bc2d286e52bfe0d3456e83b5087204e422584570c8a190c13b86b32cda4abc1db803b295614f459a413f96d2028c5b193270276051c06580e116de188c454888729ce2d1442892f92c7504ee0658b530ae21c3c45488511bc258ec97c8b4481c34c9c0518b6301962d4c22e80e1143215d438788a910a24cbcb1d40e188ba028c5b180e1265e2d6a070c70716d2028c5b1932708ba038400c83b5165e04e60658b532b2a47042e185dd0de22dcc88a94ab107604861dc8b2a81c30f0c3af80cb16a6286446e8b450462405a051c0e101962d4c5b48b6f2b7e22a442880a3026a5592051c12116d2032c5a996ff12e22d145b795bf115221442d4856d005e2cac7538add01462dcc4c3966681470ed40658b530ada58ec29c80a282432da45b795bf115221440658b532dfe25c45a285a90ada17d4383812116e61d8438d95ff15ba0ed4b1d853926fa1b9c1fd412181962d4cb7f8971168a2dbcadf88a910a215b4482963a81c315340658b530ada2da44b8870f168a22a442886252c7614e449b80e0823f14bc73040e1955a2dca065cb69023e15340708b6301962d144b59075143215ec38788a9115e22c4443883f106e21fc0908b3b2d8a11ec2e1941b16e5048629885bf0dfe4bec21d9391279d047e0658b4501c22d8c2d58b2f20ea2864109857b264e1c3c458887f17a618140a385c31bbe56ec5b740e1823e16dc37f896b027e047c58180e10b6e25ac50c857d2722051a08fcb6f01962d14add8b6881c32da40708b5b0a66153408f8b2f0e1e22a4403812116e60ffcb1992832992066c1db934f07262caa090c54d01c22d6c0658b451fe61884370934f06a22cac89e91cb2ebd047e06586ff0052583c13640e181962d1438e85a725222dcc38084b92c39032e38386ad01960384b358de50031032e5b4896b16e604845b180cb02720ecc017854d1656445408f88a9114e22c45ad8fdf10fe168ca48930f1d4e1acc1068add086a10f48e992af26560494bb9413996e604845b180cb16d21bfc3838b2f0ec23794bf288830bee2caa090c96b086a206208fc541157610f421140e1823e03845ad85330bce4bba08fc7571eaa047c454854d0e1d047e48287571eaa596a08eca7b14fd03863aa8b71086e0384ad78b6881c31d545b8875716c6032c3ac8b2f20ea286410985a30e1e22c443f86050b8625ac21e94fb02be63d2065c5f5086e588205fc541094a1ab4a69827d257602cc21187ad057e0b8205ec3b127923a72053c5b9046a5894824400da30a0032051c5c12cae26749f792ee811717041da80b7148e23c2043c0b105f501f66df82931f4d01eebda8dbe80eb0ee4ac2404ba646223c401835d0dba2312022c5ad0fb5006e5078a1704ba280200cc01b002e09b41a180452c9a2c4c5de8ac516d2097400c948b287e0e2c79e89d700964ab4616856d02ba31447698b33188a075c634404b95f6012c63486c1086e4604abe404b962609743808ebf22621dbcabd8277076e3c7a022c01b002e09b41318045128e012c34381471e92339c1c58f612c0a15c42dd925f1601012e56e96310096623c454404b95f64454385870f163e278c21b957c808b005c00d804504c609b41a186a900962cbc4b58a7b0aa23ccca45943f0b420e2c4b6911516e61b2c95682608097005c00d98a2808b115453f401b8a9a005a00cc3432c9a5a945624017963a0d0c560826d0556522ca1f8f330716005c0c5932919aa54e4ad49337159a00642d080450d9631bc75f8ba320ea0b64aa84019959a3fc4b0693e305520edc5d183512a31005e1a1826d15820aac66a943f291654e400d8c6700322c742d08ac106863ccc1c58f3d0bea11944f68b7117822b3436588c918de1f4c40f8ebf054e0a848958a53174609dc1db81e706a20e040c080171cd9006e1a1826d15820aac799838b287e522c022801b18cd01161308ab71801006e1a1826d15820aac66a9539003323145b840158dba4fa2006c759068a0f54938400b8bde5622004d1d914f10016025818d0295000600280011efd001600a800b08fe006405e400180123be40028015001611fc7bd80751ef212cc70d800d0032366407e81b71d9e12047c0818b09b600040fe84fd01da157c180819e800b003400c8d99001611940028e750082005423f8f7b01fa01dc3bf884d00ea5fe47bc400b808a002c00d8f7b00ea3de400a841f003236640068f7d08ea01ec7bf85f9178e28c483a80a280f7006c7bd80191b323df423a8045002a107c03a8f79000a00342af8559032a28b4b7080a2808b00646cc801b1ef603f403a8f79002a0114cb98f8309ce107c0028e75008200342578f7d08ea01dc3bf884d0a1617e47bf80112e81002e00d807b0016386a03dc00500f617d403a8f79002a0114cb98f8309ce002477c8e7519de13540e681b70c223b3c0dd8f7e80f7001497e843e8037005400084f10a4a33bc000801509e201d47bc804532e63e0c27380091df2001473a84af099a) (q (ReplayFast.packedGroup 6 0x41c09a8045157e413c3fc87fb21e2207c0a28acd02f61d743aa872d15222b3c4a0973f22525c5c5398213059a280c83a826120d505ee09e8145159a5adc09e8a7f020e04d4546904f1002215c0228a0302f60b44557826111a90b4609e8145159a041c2e0892502821bf429884370e2605f47e2868082f7011455f856f0af20e3c5574145951a041c09a8a7f008a2afcbe6854d155e4fcc0a2857b140504f6083813514fe011455f83af0d5a04f4bf28ae10dfa2abc13095c9159904f6022802f02f62b341418acf14fe2a4435683af020e04d455f835105e62abc13083a9283a04f4501821320ee0b4455c83b70a725afc975413d805e041c0bd8acd0e4e249409e8143070e0d44141815d211a4bdc11983250076092c12782872a510ea6083813514fe011455f856f0ad6280c0a3815d070e050c38b8dd320ae4234562866527363734b018a7285e70114017817b159a0a0c5678a91020e2afc0a28a0305e615e41c7c437028d0bce0228abf020e0514501821314fe04d416883b720f65abc40e88230dae3f7c43f9073261e3a82168c351075e041c09a8a7f008a2afca3683a31572066c2d185c5261e204443d417b94fe2a440838135008a2afc38397cd155e0514501838b0af6084c8b483b706a21534a8884ca80db1ca4036819c820f041c2df92fb020f01141308107159a2abc0bd8a91269a153438788a91166214441282d11dfa538c55c42d1959a153438788a914fe2a343e195bd14fe2b342a68a8d1522266c00c417b94fe041c5668045155e4d3413083b30a9a1c3c45487fb100e00bc546967d0f86444c5018257045200a404585c114e6076416892c2820f05ec1c4810702f61d741798acf0dfa01141308aaf14fe2afc50181370ade1c4c3b88ac50cca2b2c31192891b9a2a948008a7282f729fc54882f3159e2abc0228abf02f6280c09b856f042641dcb568ab91c122a320bdc10702f62b2c33d968e82f72b1453f82f3159e1c6c022810704c22abc55f838f02f629cc73e82630c3a0ea4462438f94fe011455f8aa52b7a40e41c783a98cca5a3c501417b876a29fc54889250b824cac05b94a712820774a8d8a8d034e05eca0692f122490bce5578a7f008a2afc3aa908515222a7c5f08a02820f041c0ae8387232d041e5578045157e051c2b586fd04c229fc5018137020e084c548875d07522b3c1798ab920f2459ca8997e515190bce38d82f314fd041e501810707532abc53f8045157e1d5454f8a91124a2f9a083c045157e2abc0a3856b14fe280c09b8acf20ee2ae41d482610e361bf453f937b020e1d74179d6b90d4a0bca083ca7f008a2a4411c96ad020e1e2454643a994062abc53f8137008a399c55f40cf83ce033a043c3b5010d0e7e1c3968c87331abcb054393876a43421b9c6250c550dc61c391f2868f16b42a74061822a0182198c5a524f90cbe2d29780836306c43f5432d8b66127a186c0a316e10c0e1008dbc804b1b0c01242f98d5e57f2170c75f0d9908ce29d952a84231b9c533420f86ce29220f1c6af0cd906663128688822f119450540a780b64262022c04505c2066455781171406029c5488303159e078c2fa8923123e15d42a682ad1152201c98e8ab916825bb40cd8a8d260a489c89e8075061e0844107948c83c704dc53f411786062b3c022892504563b245668701022e153453f81e3026a050ca5d9089069a2a340ae8197010208cc84690570fa2173ca1341e3808a08acb464117808a3b2456682f9028e06645578303159e1c0408b4199808a078c186819919be2aaa186c30d159a078c0a38a030afa01142a696fc861b011476441e38dfe16ec49293910a624bf4c2a93ce822f15c447b9068808b045c55781e314fe0114566838714060c0c56781370eb61bf40538a912fca2a341a7904f2d5a0ee43fc8801041a63dc87888572dca066cb8b8147055215cc32393db15710c0e4928b32808b029c02283018e0e006217cd4cd1571078e53f8117155e2a9402295b90b76078c566838714062a94adc81370b5a23d20f1c5ad014e2494383854d1bba15241c58acf07c6051a022d80d159a153408b8aaf158a078c55295bd0089078ec068acd0a9a29fc05b80a7159a0ed42dd8925071608ac0ef81351bc6095ca4b88a9118e44545674117822e60340539726822f029c5398a7f2e4e5fa43328ac504c639f408b8aa5296204d49858ab90e3a169c4624117afd219943ad86ff2fca227c54640a7924a16ec4638acf1bb6177c118939f2dd213cc2e19085159a27d41db8a7f2362029c08b8e5b1d662abc4ab86ff1ab5029e2dd9085159a2b1405389250a9a0be4a4481e3159e464c55242f98a9a11520f1c54d0ebe24941d881e329123fbc3738acf155a37742d28ab8814f1a9439185bb158a56f473e87cf0c062b34557854d2cfa280c1c180a685e71bec44988a9055a421456642e19d922b3216cc5390dfa1d6c2d784c122150afe395925e855f0ee445e41598dea0562156c54d2229097e980888c84b3375c5cc42358e5a1cac80d421ba70e2b3a10ace59140507ce980949883db099419988c9114107ae63783b91781078e1d88d4283af1d54b0483dd06a2565a0ddc5b71d3d0686baa91d0833f159cbfa864d2a2d06561488d3e8327386470f828f1a8d060e382874283031e7c5648b1704ba2db20bfc2ab19ad) (ReplayFast.packedGroup 6 0x2340488093143a2614982880b10fe021496c85e526f626cc2e180ed1bd223cc1c3815d20ad06fe2da81bf015602c4048809501263ba476c8ee705ce0b8c19082d904e613e41048eb485b33d8c4fe41bfa1c2458205cc0b90eaa06fc16c89cf035e265c4c289f1036e06f40488093260a202c43f80851fb626cc2e18de9073e23ca16cc0b90eaa0b644e783ab81220254049899713e226144df906326090b660df80b90eaa1ca405881ab045f066419c41bf837e02e43aa94f70e5202c405b822f2e0a0fe42548199048e358a117c0b90eaa53dc05b822f0eaa53dc126c1b320221bf4a5f85692b9e03a42cb422f816e128c058808d0356429c01d413f815602c405b8a1d034e06ac15e94f3027e128c0cc94c0837f023405c875529ee1ca405880b7084206fca4a822f07f245f4256422f815602dc12692af035212a433a9012837f06dc0e280b1076a1bf415d869900763fa483340b9838a1bf41ff4003b01a16ec048808f01260b642d481bf0b16000cc0483ab0b766024117875b0c2e1cdc2dd808d012a023c0499693274a60940038e4d1c52151c05c89a30b4e4a644d640b98e6e16ecb4980b9087610cc1ce8ad4800706fc2d482d90b761d6c001860f2cb25fa21d5c1b5038e37dc3488dfe8007147c2dd875b0bea186ca0a8517037a000c2488712800711940018595075610bc2c881252c121142001c003018602540478e4d1c1e12dc6a245178e6e47a495241bf8b520b64b7397130b62145c2d981bf0b9216dc24897e88b930ebc5a581b28b670ebcb7391e90b6516de0c88d4911e516ce4f28091011e024c6fb8dff192a1a5c6fa8e050c8218f46fe84851c05145e28b808d0b765c4c3ad86fd0122023c049860f039a06e463e89311c0237dc6ff83210d2e37ec93d8e048b635c4c1d789e50b761d6c37e8091011e024cc04861725da08bc0e681b91bee37fc00e8c951c0a37d43208dfd169640422d4c6ad12d21d6c16c90170a32256c37e808f2e2607340e488f3086e001c09b89b285b325a4bf4866505b25c4c2c5875b011e024c2d484af0b5a0e144d79081127116a64d4875b0dfa5f944a285b113090b66bd583af11e616a409b859d12ee15cc97382d912fd16a61d78091012616cc49c85a912f916ce5a585bb0eb64bec0e481d1037e187c8038dfe8b63024404985a9aabe097402243c98d5e0af41e4459d90123ce22c7d08513d516063278bcc8a6f097448b43938dda14dc2998535094629b41c9803a8aff27f415b80ab0bda17aa2bec3b50b6a27f4a4283f88aab4db41ac455381d64d0a2a8c7070a9a628c18643cf879e4b4a23dc47b16c5153e04d809d01ba037cc5c4549883e584a294cdad0a4114968c482f68a471d641da91450051144675e8db902de3f1a287d15105fd142e808974c894700e4126c6af0c5a0932205c09b0815093615d840a83830dbc2b241198e6a09c4a594085849a13441aa83531b461344377835306aa070412684a306a21abc1da85310dfe1a6c350809b056e00ec2aa841f086647044fb8d430ac215942808161003a02ac285852102320214286d4b5028d046635786ef0d361a8400e82df0231142e2e98d7c823314043a48521235606d498b811889471abc25186a1013610d401d44a3813a128a126c149038313441a8824d0381102e34e92170d41093600f86af076a4a3c058949d00b625341cc8d7683834bf4268835506a60d4437786af076a14c412694b3007610d42198da3083e1a6c350985d056e02140e085bf251e25346d3826b05c6142c281850d043e056c20586751ce64b8c6d481530cfa051ca898fca8a1b3c1cb8196508a170d541a884512e06424a0e0c5312e5a0702042d4572c6e0212126c24d09a1141e1f28f9289a3533c0a086af076a14c437f81a32966052426844ff84c62c4a265cf231afe132a275d7e72ea10a9e1538b62816b188c33580b480174c6c752800b0d9217c2273d7ed2336159220cd14108311396654873a82b707f40ad44db836206bc95942b18ebe54f20caca5d0cd6295a0b4c2b11e5e05a442d41938326065469e82971c25065614e819489a70a44bfe44cda3b2062453c44cb9ace05dc75144c98cd65472261c26514ad11d623a8146898311bc0a343618b5a09943538360896b24440b9848c866b0cd448844b3a3b247ec17f449faa364d6224bcd51209511ee8278b98866b12346a5847b02d20cd2246c99514260a641498e6888f7352ca4744799e763dbc148953288ef0c74ae344739b6604f2231d4a31b71115609e96230ade2c341998bb6889f3564631444b8e4a47bc221c8032bf1110609b88f488571b7481c42a7a2262e62039c33300e6084c15390712255103e3118a8287ff0ed46a143fb8dae03821f0c3e114a50f8e13283630f4a20f440043d5876228621e5c6fb0d7a4f8c392832b04ae2034bb682f6877b168c2e296868763099409e43a98d4e16ac4a4438f910e0bce132947885a315e42b98c24859b36a409e41c1a5f61cac38a417b80364f8a09ec17b027a1d5437e8145151a0ebc08396450382276c39d413d808a04f4b2e8107026a29fc566854d2b7a29ba0bdc13d159e56f4562871b008a0514546965d020e04d453f86fb06a21da482f836304ae561c1314145808a04f4b2e8107026a29fc38f834f2b7a41aa09eca7f027a2a341a7871f0b82))) (q (ReplayFast.packedGroup 6 0x1c44a3b83430d22362a0a7cdb3029e064a0d6c5b5075e318c26d41a9811e024c47d89010fd224620abc351075e02340488095011e16d4be381af07b60f6476f8df9074e12a465a82c30d320144861414f862e451a063c0c7017202440d4814f125624a4b08859d041a04d40ab41a9817224b44ba8091012606a20a7c0c7029e26120d4c9552abe0974484414f8772053a0abc93d125a084c1cf88d8829f02440498395100e051640f9763028904c67808f98818f031c05c894f13160244049897328de249a069c4c52629031e0699661018e04c4ad296392f4a1a5c1f2808d01da024404990d51daa32d4082810906da0dac45a413181a602e4063813121aa59842f394488263598437e8091011e325434c8697193e0824c0d8d5d0b2202b46fa8e050ab2198ca778dfc818f034c05c86fd018e1a5cb1c8c9f0eda606a063c0d302ae59843aa873d0dfa031c062808f012604c42ca820326ae06cc228934b2b9e1bcc6f781250b8247c43498007037238cc70587a7029d04c637e808f01265694b1c82010b2e388c1b2943081a71d5405c86fd01a604c40d480b9011a024404a80931dae41641908023006a00e40d693690b16417413041ad812a02440498ed7017206a482c82451d96094c64a8ed10eaa034c37e874b0d163bb40e6887d1d8e3b6c1468eeb0bf6245a0d4c0b901a61d5437e8091012a024c64f81a91dae3b9464a94ff0d161a547688245039a21f47658ec71db60a341f58908835302e406981578eaa1bf4098c1c3038a06f439d858b25f60982069c6fd012a023c0498e291bfe034cad28c9f26ae1a2c34a93f481a7023c04a80931c5237fc82c803509d502e637e8095011e024c05c81a901a606fc0d68e291bfe055cad296392ea20c0c098964a82af093405c81ad1bfe023c04a80931c52034c0ab8e452e5e3c920abc095035a023c05c82731ca206a40698dff036637cc0df8e4f001e031c06180c50e7e1e9c0ab4273849a06a406980b9035a37fc0d981bf012a023c8fa8e450ace02540478dff036637cc0498e291a7602ec0638095011e18e432c8f2d1c3909360d480d3017206b40df86af011e02540498e291bfe03a4849813126961bf4b258dff036640bc34d41ad837e034c0d481ad01d603a4b3084fb07ce09cc250824c835b06fc06981a9017206b414183b521aa0b641b4940d22a60b8a1b4c24d21a90b8e8498037024a449499584ac85b30c748f24283817243540df80d3076a58e4141913723c90a0e04780b9012606fcb1c80d305b238920d6c1bf01a606a434b96390dfa06b497082732696165cbff4273837e58e406981a90172024404a808f1c0238146fd873f010a09ca0d6c1bf01a61a5cb1c80b9076a024404782830b8242f41718e011c0a07746fd873f026a06b2171c3b529ea4abc05c808d03ee0694a72803b00ae378a141c1a92e9240442b081bf835202e40df80e9040607f41038dff23b6468a0dfc1a901a602e437e8091011e024c0df828309f25fdc2f98037288211446fb8df90d2e0d9464f42838dfa37fc849934b26ae00d437982830be602143aa82e3139226444b189af2d6e2a7c4764283811e0254075850109fa18941b489e4837f248435885f309f213cc9fb40d3835202e40df828301a60eacab7839a875702440478093034e0fe21cdc0b90122023c04983f9037e02e405d800f011e024c1d5839d281a38bc1cd8e23184e0db47058def085f3bdc71643aba30606ac05c81bf076a1bf4bf283ab15a6016c02c806c875712fc069c6ad011a034c9fb41bf857a06fc05c839b811e024c1c38e22837f06a405c86fd075606fcb3095cf057a10ec1cd90d4837f0eac0df81a901721bf40478093085e12ac15e90d51c5e0c0cae780b9011e001c1da809309de5c4471581df1c1617f42df8c2511d204dc5b144ab817206a41d5843b8ece4aac349964e885f0244047809329ee0fe615e8df6875702e4047809501260af471443699c960a2c70e41bf835202e43b384a3256d06a650e8085035106b64c5859d12e506a60df892101720ed41b481a9035a1ac41da808d012a023c04984a5133a4fdc71483231ce63f4c15d889d05fe2d0c7af43698b6a024404780931bee42f46fd82d985b2265a0dfc3b50dfa021413081bf0eaa162ca3b41bf8b6a02e41da8091011e024c4cb81bf1bee42f416c8dfa837f265c05c8095011e024c0d481bf1c524b8472282d993e20ee44c241bfa9ee021405c83b5011a3f6c25581bf1aee63841cc41bf9fb616d49508539076a02e40d486af2b0206b4042808d011e035c0df82d90d2e1a646b1856306d2390471d927b1c850b661da82fd05f64d64ab141bfae1612ac35785b5076a1bf43ef814307f20aec7c782fc81730ed437e81bf0eaa02e42da8d42817302e40df8755016e0ed437e82d905c616fc6a142e384c2024404982e705c626944bf92c112bd0b8e04880950e3a0b8c95f42e78122024c4d1897d25822572171c6f710d60b8cb16895885c721b4406886b0dee3ce4b16897885b302e40df8755016e024404a8981139226f44b187e51e72162c405928f10d64afc4d740b9837e02e4a3f4273931627144dd92bf10da203479c8972837f02e40df89cf27fa0eaa0dfc0b9016e273c4cb89a913e209cc0a38509037e0edc1dc945f130909ce05c89cf0b6a27c44cb80ab0162) (q (ReplayFast.packedGroup 6 0x2cca071c0e316b6116c62298690279038e0718b5b172a2ecc4e081570a9a021460e899b0ada2ccc61f40e382ae0eb40a7883113820d44a3f964305720ad407141578a9a055a0a7c14f0601055e5ad8b07314631120a7d42d0a9a311461f8bff12e2021460e413181ae03646be408b8116201459b40e3adc606ac44e40d3826e152a063c6e325b9031606282cf05a633ea062ccd10596334a05cc0b905260a7c7c640b99ee23eca059d1ed26b102be23381468153143c98440958ae6051a049c0b72f05024633595c0811f04d4045408d8df248ea001c0910006023445480c501c21b4c156854d011e024c4ef82dd124d024e0488003011a22a4070870313ca1534387942f0aa227242b6857b0aee26bc47692ad10610246001808d1152038438189e50a9a1c3c1568091129e50bc49e856d0af615dc49c88d9255a24ba048c0910006023445480e10e062794042942f00060234454854d0e1e273c2b689b28123000c04688a9018d0236049808d0006025412b809101522684156835109a226ea054c09504ae0244049880701523ce4042897c815302144ae4095812a024c04687fb0006268415680e12bda25ca04ac08d000602cc0704091812a024443292bf0126023400180af02ae02a415689c4815f02540488865257e024c41f880701c602e40d840a98a86024c05781570151024e049894512d209a44ea40938fce023c04980d305b61aa44ea40d3811a1fec001892901870fec1ae40b3900e1fec04880930dae0e5c1ae8952811b0234062800307d20c02046c085100e034c098808d1346030c4be8279135e000c04680d30a9a04c44598825135a257443287fb0006024404a81a904ae0d74b1886e30e461632046c0d3026222cc41288650ff6023c04981ad04ae06cc059808d01520d8c15e83ad026a4bc405b940d2656406471140b384ae053c13c88070ff6221c001835d01661b842a68632836702540488865257e201c0d841ad812a024443292bf100e06b40d8c9a5143a25e479c8958835b055c0d4c0c50bc202a20abc0c507d2129405b9459076a09f41cc9278829f028c00141318fce031404789d5026224e4a058912826327543f380c5011e024c098907d28162402098c933125202540488865257e24ec4038f39036224aa069c0d313a9038e4de8a1d0165034e41f80b90d4e12bc45580030a9a034c4ae89bb01c6628c13082e7134224e2069c83f017222cc4128807018a02440478093260a25f40698a1d1dfa24e409a87e912b9034e00186a711561bd406940e380061bd44dd93b501a751844d640c7855a27c2062c9d512d20ec44cb89690122024caaf802f1309030e79c895c8173025404786a7260d02ce4b18f39130102a643288070122025404680b31e7202a2059c865100e25f479c808c81534afc4bf408d812202544ae92bf12bd0226402912880930ccc09e400f8dee55ca001c9eb0b1e000c063800f00920e740598697193e53dc04483872f21022609880c70166003c1618089018e0ebc05c80e3001e01241ce80b302621bf41a8944102ae034c161808d007602a4b6395cf0682265c047800711e6030c7088e4707d638da061c45502e63832054c0490166003c063839d0d2e327ca7b81570586023409886fd06a2510401d80e3071a023c0db97112b9e10e447980a901770b440a340a99ca6391c0548e568167003c0638049073a069c06989970172025404780b3000e38f472283870176383c6318d45241623ca05dc095011e06a2059c00f018e01241ce80e304c2162c06982c1132e02e41d786fd012a07140db873b046a02ec1c380b281773ed478483eb1f3d02ce0478711229a47644798d4906de053c083404981a6003c06383510176031404880952f8a01247318dff1dbe0e1c1b5836d229a47647688e9b1d965be46b8404981a6031c1a88157075e1bf4048808f009207746fc81d50b820e1cb8895ce809304c437e80c706a251040ab800f0586023401d97c501a60124059979d2cbe1cac812836d018504c606980c70356556a071c5bf25f6034e05c80c7001e0b0c06980e320ca0e1c1608997012a023c0988dff073a06d47228e0f03530fac1a18e34826304d40488095037a451c8ec8edb1ae23b2c14c81a881c7024404a808f1dbe06f471e40d3818e003c16183510dfa0234a20869923d6016401d40c38dfa5104285400f818e0d440ab80b9075e02ec007808f01260e9cb5983a101a60db406181bd036a4dc46f78e0b217210bc71740c3817209b406383af06a20e8405c815701a60dac1d381ab0dfa02341ab80c3084600ec12a944104c2162c35040c3818e0ebc1a883a10172055c069836d070e56cc00780c3011e024c02a80071bde38540988c2718c638846a0816701c504c604780070126382c0b2801a81a70d441d783a703565acc04a808f01263e5c71190b9038a06f40db8f9b035a01540498f2b012a3e5c0478e2301a604c449e853716c506b60498e7f0dfa0d4404a8f972882023c711808d00a6034c01d813104862d8cbba92fb11d2064e09b8c2482af031c0d7853f075e1bf404681570eaa51dc1fa858b04c215549a74157818e06bc05c81b1132e0ebc37e835128da055c1d383b707b60dac1c382c32d5241940d6819311f6240448b88d7121e249c37d82130d5616ac86541938dfa024404a808f029e) (ReplayFast.packedGroup 6 0x55545cc808f08f505660068369020e1ab406382570b82030c4598825115215b4be6813506ae0ed405b8fe128b24cac59b815929660e64ab18db5176614b4196433b818622a437a87c31732224c36d81598a9a4b72063c0c311521fec15380c311521fec2a680c706b9041e1b480c311521fec130839b020e095c153856d02b20cec854911323c50cee59184b9072905661cd80c311521fec1b4810704ae0a9c2a68971018622a43fd854d04c20cec1ca81591651041e1cd8369001a030c459882504c20eac08383950d4a2bec73584b90d4e0f0cbe6967d177a275c1d381352a960cacae983be872b1c7c1ca43c3818622a44288e6b0d4e15b4a718c44820f0eac38f80c311521fec37a88931cd612e4889810718190efe1da85b5202a28dc0ef85032baa02c451041078dea224c25c97cd026a099408343ab97322e1c2a6897117390e6e1b48c2507361c7c5c743a7876a47dc2bf98b48737030c4548bf727aa30b2161c57105850e5606188a904c2598a1b4c5bb06ae0ed446383618b764ebc9fc4357801a0c0218bc5bb07fd08de38e87ec845b09b42394225846e08942dc851d2b3e11c497f420b83b64ffc0ef41578a56181209cc7510a021d3a08cc7c3014500761d98557305100361d989870eb24c6c1e9941b286a00749ef8231236250b459e83171cb600341ef401d9bb20ecc0ab820b003a00c400f811927f10076105941b0272087ca1a822d003a055c1eb940d00522d0cc70413984163764a1a83d326360ecc3ac9281062e04e2105c157018622c443f88a90ff6506c2e18dd9286a0f4c98d83b3130e1d641ef802f0b820c849fc835704160c5c006c5c1076645cc0068c77015a44b4228435784c2083454a860482af030c458887f11521feca0d85c3286a261cb358357010a0f7c017868b06420d841068437106215dc30285a302ad0d866ec943507a60ecc3ac9281041645cc7b6810927410d5e1e983b30eb253b420880d101ba4f042918344868f12e4889925a867712e4194d11317390b8697682e0864329f41534317863a0ca2181c26116c90b9eb8891c685c73c0c6bd42d19b5650ea126c3af2b31040e08184df0499094e83586e313f1038e0f38307019e1f0412940e1826e0cea065c0c31152153437a88931bba1c7462540c38186038494880850a9a445458f80c301c24a442a691150196628c63440e18a9a44540718c5d01c2038c06180850a9a1c3c88a85770af6051c9568a150aa2296a070c0e3018602142a680e10e06445458d855118c9038e061808501c21c0c17180e31616154462740e381c6030c37f82d10a9a1c3c6ec8b970a623f149e3883085a3030c171808505a10b8e07180c3010a15343878577028e10dc1ef40e38186021418040c38a9a1c3c1738a9506061534387870705c60b9c4868261222a308c232845d01c656542e180a3062e15b40618c50862f028c1308c2d0187038436a813d30d2099435280c310ce5b5c921430385c603844f180e10e061534a34870e85cf0b9c171c0e10e06153488a8c6d0a9a1c3c88a82e3187215c40a342e38a9a4454387845d064215d4171853b23822982171c54d222a1c3c190857505c60c5c181834714c20ed4a5985bb08ba0574aca91c12f5e5fb4374873b0c220d5c01d828724e90d5e2dd92ca868f1abc17143038a9a1c3c1908575222a0c5c17183b5068e1abc1814347a75e23e21a0c45d0dd20d6c8e0951b31b90c0e051834104ae153488a83170606312c19085a50e1e15d422e80e10daa04f4530986902ba56548e080c30962170c2ed88670872161c8418495048a586c31492488683153488a8c688643153488a8c38862f153438791152a810c0e2a6870f222a53348aa8a3885c70b8c18042e793c60382171c2e702ba0e0c171854d0e1e038438191150e0e37645ef8c3508ba1e4caca97ed0a7214ecbc7950f28320a1c81e807f2d150b9e171854d152a1c3a171c3c30a9a4454c5e95fb0e1d0b761a883d9051259b216dcc550aa22c3a16cc2cb17190b4649f855113950b3e5c98575144906a62b581a90dbd0b2e4fd8b248187417c45580c282b3056436886dd21dd0b0e2bb8c248007000c34742b58006199a156c00322e90a0e001876a84f3000c85742738006433a12ac0030f2d094e00191ba849b000c83f423580064252100c137292d0716aae828a8387099435383610dc21b8c31a9559068d06fe29d84570ac106de29c84590bca15820d9c6a9118901ce39e80728363080410195a4833f1bf4764926f0bba4604bf4836d033e0efa0d6cc4500e7312c03989c1035a16844638260835b2d6c0718073183a06b461f97ab149a15cc1d88684835b038c0d68677027906b66258b5b00e63074071856b03524a7436f8b071242116a0d4c6d90e4218ba0a7d607176501ce62587552d6e42145d9814f187e312c5ad8ff70cca038c5268ab904ca01cc0428b06829f4a4462540e39896038c6248147029e2d6cb738c47188a2ae44e0942d172a4a1c4d5845a829f31148428c3f035230745d98755029e2d6a0d4cff70cca06a200ac721002906a65ad8ab904ca2ecc21b808517fe0d0c136960719aa0ea20a7d025153e0e1c52640e381c600bc0a7815796b61d646ec8c45149a2ae42a898992cfa2c1c6f28c1c829f2e540a7802917fe30fc2d58b5b04ae116c9f1414f9382))))) (q (q (q (ReplayFast.packedGroup 6 0xc1c032843f097e133c2578c8718e6138c02380f505a61f1c0f381f518f2408c6464117828e005c39986fd0dfe1cbc2378d05087e133c14c84af05fe326c1698b5f02c6045a19fcc7b19b611bc671433d867a1bf4658433d9a6a03de39887330e4e1cbc07b8059066f0d6c1e6425184a203cc9318d371a3e07d46478ce70086005c6878299060e03ec69a82ad201e349a188c20519fd0ab623784e905590bbe00b80fb04ea071c1ad8ca6854b07d427682ac84fb0a6462094ca84eb005c07d80f1192d09ce39986ff06c10946373872f0822094212ac337058e0062128c6fd201e0944245867c84a303cc00b8c8f1a1e339c68f8d2701f60a64021823d20462fa43078465287a01e425784cf0eee328c3c194ca847b323c02180171a1e0a641838ccd03ce08f42718d2f31226184651423d991e005c68780fb055a11bc69a420b8c7e31aa0bfc639307d05ae96f826c82cb1bf49ce41518dfe108425f844681ef1bfc23f91e681e7016c00b87330dfe1cbc1368b4304e2111c267850e81830a7c09e401d8cbe60fa00bc0f702fe03cc3758165003a0de4203816b02be05840ae83e9002e18e437386fd0dfe1ba41058561237a1a1c232825104aa0d6c06097151949030602180c1198233c40bb81e72f75030611e828f02a2030407c9233198d09566658cf51a3a338c07c831108a909469e08e5b04d9082e07b80170dfa620207bc0f30dd6059400e8379080e05ac0ae80170e621b9c39386fd0dfe501c32f855f0c3628bc07b8d3482ff03cc3758165003a0de4203816b02ba005c39887270dfa1bfc0bf845d0abe631c30d8a2f191105fe3758165003a0de40b58161002e1b9c37486630ac20c748de817f021e613c00f995282ff05ac0af815d0dfe32241ad971518e900760b580f307ee0074640810f31cd007607983c707fa0fdc0b5815f02ba331439886fd0dfe345cc6a81772d42297c4ff801c82d7059407986eb22860df20b2c0170dd20594328856502d6058c37f836f02be05fc66b935931a905fe0b286fd04ae1a1c1bb873301e61c9c1b78413022605840b5816306321bf437f872f068a52cc4f3812f1a2d05ae0b28665002e0a1c18c827701e60cac37e817f02ba05840af8a5f143204f40b5826504ae006c4778029113a1a1a0bfc01702ca194425e416b94be04f489780c282cb09dc07983e906561bf40bf83f7080e0e0c1b7820b1a3e333465d81e702ca297c09e815501861e8c45787bf0fae413415241658e621ccc393872f02d6059464792670799082e37e817f06de005c3748793273905fe00b80f30e621b9c39987270dfa1bfc39786e91a32062c2a6817f067e4ca49ce8c3708ba59e48e08a5f026e1394acd83d109363f4c13e84cd287105fe37e826d02fd04e63748793030e639a07bc6e70dfa1994a03939c81e71bac37e80f306360c64bad40f3a24a005c37e801924f20d248e8936f058e03bc07980f7028e2d349ce8ccd1a6623ac68c865907160dac1b78d3902c6347c65d84e1062a09ca07bc6390dfa1bfc374846508ba47041c598d11932331468a8d1309ba24742298cb91056057c3c197152a6e6362079c6fd0c721bfc37480f308ca11748e0838b31a200040a895910682345a079c6fd00320b1c37f81470d0e4e7468c8d331946323c1c5891502c65b041288b5e802f1bf433f801680e31cc43938abd2a9d005e37e983f002e34642038ccd07ee347c0f386fd01ee31ac37387270e5e09d4163833d027203a47c990132a0e357c69c93a900e253f467c8ca319ce018c320804701e6349c213820b0d6a31ba105c31501d21f1c12a84af10f212b42c185e90ba234da09cc01701ee09d419e8d19080e0fdc21787310dce1bac39987270e5e396c09c9507258a4a84038820a84eb1bf41774017885e1c9c37e983f22fa454c68c838b02c6057465d8017092e33340f2815520821dec13a831d1fa64dbc8e883f9191e328c23290f284eb1c9c69c874f0e9a37541b58adb0be233e469980ef0626138413940178dfa454c07b80170dce1bac39797fb082e4b3489a975a81ef03dc217988d08a2115c63886e70e5e5d5437f80c70e621c9c37e944d115221441868c3314d62a5c608814704ea483c62344578dfe30cc06188a90dfa1bfc0638c710e621b9c393872f061a31b462b8a6b023e304413a8c4688a3318407bc6fd307e1b9c37f80c70e5e5d54a8384510d2e34e49d48cf90c82349c98c847f0d2e34e43208d27062634cc2328071194603dca7e8ce708aa120c6474455847a0a3c8fe929288a31bfc06386e70e5e1ba474c8d5f235a1a6a21dd11f027910be373872f0823026c04e86a087f70aac65243f9828e480447543f581d2206a1f3c2b72eaa47921f2c231016e16ec1da827d094a5294a8d83dba6b209aa1ebc3b923c109362dd824c87871aa430e408b826a022a048c7230122099448343bf815602c4446835126024bd497281ab08450eae913820d074d0ad638080c3114e3f7c45487fb0a9a444ca40906100ea0ad412d85c6874f0ee459c439b810a031a1cac3b512810da61a18f328677416464a94d8865b026c04e9268818f003438380c7020f268400c40c7820e00340638baf02b2030c459882511521fec0518b8f2226267c82741599602154461640c78e0e0c3408380c31152201c3fd836904c2031c12b833b02b2) (q (ReplayFast.packedGroup 6 0x4d4060801d007e02040c385010dd62f3c1c0832701da080cc2840c5802e347468583eb1995030603c80690b861bfc06386b3028e0d6c06087410cf1030603c835b007e005c37e8d0b1a6a1a0c66f8a330c72193c6508ce315da33d203cc01d007e1cc439987270dfa1cbc03c8147014a0634656857101821a1c1e640c18dfe19cc61640a5807e1cc439986ff027501e60348501003a00fc39886eb0e6608640388187031a02040ec96570702080c19380ec80e300fc39887330dfe0022034c01d0dfe00fc3988733001200fc37481870ac5007600e806900e201e401f80811a321bf409c983e80f3345c37e86ff025d01c6247803e80d3007401f8069009f00fc39886ff0e5e013c21f84450842337c26b40698222372a00ec03f0dfe007468a8069028e01c423495b71a2501c6b648069803a00fc398872700d23464244861f007e043437498e70ac901a600b8d01003a062c01f87310e4e1bf430f8617021a056c19396270001007601f86e70dfa019c24884871a32007401f8067092234640c5832700e227ba033c6fd0d0e1bf49d840438e62026404e80db235500fe09e80670e5e005c399803f008609b417d8b430dfe02dcc70406780ce09149a34067807e04f4021c04300ce31ec1498cce80cf0a640334043802e31fc669828f19d50106149813c807f005c39986fd0e5e00fc33f983f2752323c68780410086339c17b829914e5010e00b87330e5e090c0b54041858e09b400b8d0f19ce0b2467f403f8dfa010401f826d008631ec023c30d027a098c0344043808200fc023826d0dd204f414c81c119ad010602380410ca2323c09e82990caa339a01fc0410dfa1ba401f8c8f0d0e32041b78792807f011c01f813d0532195466d403f808e010431c803f002e1ccc39780790c9e34cc475865505fe339cc488043047a02946974079808e18e401f86e70dfa196c3438465002e1ccc397865505fe624403c8ce11a56010c62c823c80f301e46748d31008608f4052d1a722f101e6184813d0532337466b90df06d60dbc66c81f11965011e0208639007e005c6878d0918fe19443278d051a2201e464b8d0106d60dbc6818cb7062a07c486f804680f3005c68480fd0caa334c021846b0e621ccc39386fd0dfe1cbc04f82ff00320aac0638029030212bc757807905ae03146ee831f04c2089420c4079814a2a2c3c240418caa005c0208c7f19a6019614e813c808f62446834041818204f414d865518f500fe07a804708fe019408b803f00f201046964079b12212fc0a8404181ea00fc64480171a1603cc671804308fe348c02390510c7201e201fc0f508fe005c07b8165007e079c07c82ef198500fe079803f008e03d423f86ff039e47340b280f700ca045c232818b0082010c11e817f0ef61f04655810b0dfe5c540e38163198e1fcc2008d1b060a3492020c0fb0216017c23f811708ca062c37f8cdb09c605fc0208ca52e2a071c0b18cbf221a038c3bd8cd90f820c142008ce4807f059407b80f3008e03d423f827503ce081466d8c93007e05fa102c465008608f43bb878302fe42dc64d417f8dfa05fc82841e781e6011c00b86fd1a0a334c14e804302fe4ac20e7c16501ee03cc02380f508fe119400b84af099e09d40e78d0519a60a743c641cf84ea0a7c0e78cdb192600fc33041cf808608f43ba8777104e1e0ca658c9b09c6107424c416581ee03d423280f3002e059425784bf099e3374683827d1939059607b80f3008e03d423f8065022e11940c580170dfe0594085989100aa348466e8d07088e010c11e841b0eea1dec41487c1298e34c427a852701da17d463e81e1233a33220b2c0f701e6011c07a847f00ca045c2328275002e054466e8d07193a0a6c949913b216d054639887330dfe10840a840f7808e03d423f8065022e1cc439986ff01ee321c2109891097e05460a89257283e073c0ef41178cca1b9c193865b311903de07b8047002e31fc0798c7b053603d423f81e703161cc43938117021647a429380ed058e17d463e8c790c361fd41048c82822f03d423f8c8501e631ec00b8c7f08ca011c37e8c73216e1e14871817f302d03de07a847f190a107427180f318f6005c63f84af099e31ccb6694ca81eb05940234079b11a011a032c0470cca1b9c37e801c808f1ba402384f1022d011e07a806501ee03d402380f3040a122c03c423d85325f4203cc465002e343c673829901f6010c03c87750eee099c8608783312e33e4188832519ce005c687823d021642dc651423d813649cc6b58f251976132c8628cbc840b03d423f80f701ea119407980170e621ccc393872f040a343c6738d27053203ec021835b0cc20f34697805902a1081631c926283cf1ba408bc4f30ac103de02386fd191e19fc07a86e90f260db464040f581e61bf43438c8f19ce34d407b8116808f03cc02380f50916339a07ac04701ea122c64740f5808e119419e82510c72005c39987270dfa010c07a8d051a4e346c14c80fb060e01e43ba877d21821fdcc4b8cf30c9e34a410282a519fa349404d831f17d2105412a8cc681eb010c128833d008e01942328639002e1b9c2458d0f1a3e197caf3829901f60c1c11e832700f203d408a87751a6e20a423898171a5d03d60fa82ac80cb122c69a4047867a03cc37e8147067e2e0407980170dfe045c63f8c83190a) (ReplayFast.packedGroup 6 0x2bc491383210ada0b2a07cc0c31166209445487fb018e098419c80f9018622a4428854d063a0cf60ab85c325b2538c0334339975e455c1f7431d976a096462a431b8e0e30ac3818bad0a9a031c96a83b71bda455c2b68c55244e2e62164d36f300e0adc18d831d2eaa5364c3f82c880874f8c12b8042866f0414138431786a2287497a83bf00ce066c92a9087045f207c40e88651fbe56b444d408783560af411783390d3e021c31297fa81130224bb842fb816e010c12b91132abe1fe440087fb0552218c42b881f05f659c4a71832b2ce50c5605b83b50d62143c17f805b2a362b4a188c3ad25e24462187c0b713d10c1635885b902750c0e325804483770c0c13281470cee12bc80681ba860712bc294843e837706ec34381471ea63d820ddc5210eb606ec21f41bf9b2a362432084c8833f46847fb85dd24de46040cf836d037e159c8c685bb25190bce1da977680271d6c91680133011023e889904f04ae023a178d3b500cd005e00b831685df005c29242bf802e0afa170c01707fd0b5e00b82f08593005c4e942c1802e2e7a158c01727310ab600b94868347005c0d142ab802e2a82152c0171a8509f600b8bf284eb005cb074273802e2f52134c017272508ce00b823284cf005ca3b4255802e47c2128c0171a9d08f600b9756844b005c82d4219802e379a105c0171371082600b93f4840b005c84f41ef802e48da0f3c0172fc9078e00b8e26839f005c1f941cd802e658a0e0c017305d06b600b98348353005c80041a5802e07320c3c0172e1105fe00b91dc82d7005cb424165802e3f120adc0171ff9054600b92d6829f005c201413b802e412209cc017211d04ce00b8428822f005c9a04111802e1012086c01723bd041600b90348127005c39d4045802e1bca00fc6f72141007606188a90ff6028c0228105003e00740498257009a46e48fd911301ae0354158810d144a15ec5cc410da65a02148a44093803a041421b8028803b024c0228105003e4764086804d04e2414c8fd8fad048a035c06c8111003a4cb450f410d81260114082810d005e2892086c0290aea15ec61285192dd1024e022810523b2028c06188a90ff6444c8278257026a00a404985750af65e0c6124093826a04f4132801b0126290a082c707008a0e2a07ac0170dda40c2022c0a30e0e0e0c0c38081090601142b380190d5e360c44682bd04be2f3ca9d40458ace170c07a80c311521fec022810d22260ec4082410d802e098406380c3114e3f7c454886517324704a4d97af2d0a15b4296806701962e4c3528708808b170c07a8045020b031c06188a71fbe4b1a022c0c31152221c2a682f3008903f600b84a3318200ecb848133034a5ac207cc56d064103de9808dec81eb120cc2e401f803e034485f40c1802e5cb43794073802e016c902406780e642140334073976601cc5ad4079875e1abc15e888d077e2bf417e407380f2019c1c397ab188a01cc625871b07d230fc060968f0cf6199409e902507521ca4395872d17fe10dc130929d160e02dc4a08de3172a546c4469255057a0f6489297fb259650aa060c01700ce01e4bd58c3f188a01cc625871b028e030483a96b702ba098460e872b0e5a4a740d48b0708b625041b98b9506a24dac0f140c1ad76019a03ccc45149a03d410980c100f209a4354912b0892208203cc0c101ea03dc37d8a4d00f21c6c1e186a9042609a4bc680f915ee2a2207cc5f50e360984aeb8aa881ef03045268c4501ea084c6238deb027903d66228c3f00ce16ec0608269058e29341f497e90cca09b40a7834311923cf440f83f1041a05dcc0491771b0903ce2a18137060503060608c45187e04f452680c1160e02141308265183a15bcb4f40e3877e1d9a062c579028d0306583980d00cd0296b9e813c81170ee41e54079835a019a038c25d06661bec99a900480d344544598825114e3f7c45488072ee241849139481225201d40f7830f01fe13b46484067988a019c09e826516b5019e5ad806900ce006462480c311521feca4b9113026a019c1da95e10d5e312409e8c47172a61a431283bf24aa116c1f3912529c901a662480c31152221c2a686230c65019e6228c49001a312c5ad802f08762e52007c6a70e3647bc221800e809f0ebc1a8930107425f1416081a701d9010e0458a34807f034c43d401d8ebe0b8200bc043002e007401f87310e4e1bf437f86e9091e120caf3983f1a32366c863812e80871bf45a6939d00ce00fc0278a8f002e1cc439987270e5e0cda00bc6fd002e445c5a68017807e123c37e8d35307e007400b8d0b1a6a00fc373865d2386338c14d813c803b00fc3978733003a010c136804d04e21ba400b850f220a158c01f801d0e5e1ccc021826d009a09c400b850f220a04149e091c30dd62f3c1c0404380e20d6c0218069007e123c69a404380e2010c00e803f002e1bf437f8665014a03046858ce300f20a6c5588a81026e297c1b5818f0706031454940c186b601c2052c069090600fa03cccf51a6a1b9c37e8d230cbe082a038c03f0e621ccc37f8071099a1cbc00b873300f20bfc02186fd07f501e603891d9007d01c6034801d007e1ba40c391b680d300fc66f803f003a01c40c68069271d01c60528069803a189c01f4043803a00fc021818f1451010e03880690a021bfc063807904e6010a03cc06900f2))) (q (ReplayFast.packedGroup 6 0xc244d38235280612e2098c5ad150901e607e8bf701fa04c41a880f91b06570c06380c3114e3f7c4548865110e1534357802f25ea038c03c8a1d0336021c12b8c0300ce1254a988630826303f4ae180c7018622a437a912311262d4cc34975d0a9a030c45487fb100e03e4063912327aa309413a8baf01fa570c37a889316a661a41da85a107562aca089c0d5026103f605180c31152153407e8257311d03f607e8de301f1040e04280f881fb00bc07c830501fa051c05180c31152201c3fd854d0d621c1c34385c1011e51640a78b990aee3f4207ec0fd086e031c07c870702064cac11485c1076a02dc35882728207028c06188a9026a0ec4a4b40fd8146030c45480f901fa0d440818135292e095cac3410386a20ed421b85c127f202dc06188b3104a22a443286b126560774981819b034e019c08181130222050c0f98239257e14545064103834e06ac05b83b50d625034287814c81fb03e421b80a3018622a440387fb011e0ed42e093f9016e22cc41288650d62289407e8103292e04d409b932b03ba066c0fb8143281a143c15b889d112a144c2a0849507ca019c9748b9882870834195811107e22eba081c0c3115203e421b80a3100e1fec04780fd0e0228941da85c127f2095c13288f1150e1c34033843908620aec2a0803a81fb028c06188a9100e1fec07c808f144a10dc06383b50b824fe44288b93059e04dc9ed8067087210c42528a1b05761e4207cc5510602030c45487fb04c600bc57391130145033e24a80bf8b32019a019cfdf055d007600e9075087d007601980bf02ba1c1c00c8085018e00740c88143019e4f3407c845f08ba1e4c8418d910ace586c29c8287215503e601987070032058c0ae80bf0a9a021400e8191026a031c3b083b5058e119433f80f901fa0a940e98e5481fb030c45487fb08f6028c2b6904f171d03e61a88268819f1c1c00c8b4327824adc1248d9102d6128a00ec7070066153400c808501f202fc0c6801d00fe031c019815d08be1e4c29c80fc803b1c1c019854d003203e400e818d02ba058c33f8f151d2e3b0cb9487a30f7e040c7eb80cf0d5e0b247d941038e0e00cc2a68019010a03e40ae836504661a3207cc01902ba058cb4681970286415c9b793eb261a19fc7608f0f1fa23e940f2815501fe1e8c3df9225042e033c7e585fb1f7646bc7ea40bf8e0e00640ae80330fa253348d18085018e02fc11185df30265654817845d01961a946af40bf810a031c1da815d00661f442dd82e10e524f1407c8351017e08cc0769257146d03e6019815d299a0ed438380850b760b8439493c5018e1f448d194291afa02c407c83370296040c1449602829744d497091f6820747043dc975a81f3031c37691a481ef021406540bf81ae0b7405f40cb818e019c06188ab0dea51840658c1b167e1694c4c8a9c806708a41159075018e0984113821d041a1bd4061815d116622ac41280f90066040c161856d028e2ebc07b91230ed20fbc1f886a5076e455c1958551036e055c29c94d9029603ac28d8f5d2779055e0ae911d0ac6520c2da81571d6906de5d7854d018e2b5c49a8b05056a0b2a0abc2b705dd052e10e822b20ea05740198103037208a42b68baf041a031c06188b3104a089c07c80f707e20cac1f79157076e448c37a826111561da4352911d29b24ea4a138339050a4b7a07bd075175e0b0c0a3815d018e098407b8551029606e405f414b86a2030c4598825115221940ae80c72906146c0db852d0b86019c2c4908b0336055c58240f786a241d45d782c3028e030c454886502ba153406382611862448418d83b70372620c3c9946d0746170c29689cd00cd00ce06188a910a241d41158c25006603dc0a581f500ce1164907814681ef09641159075184a2d8c07c80c31152201c3fd8229041a03da12cc03304562d8c06188a902ba41d4130846103ea2e643e186a51eba620a0fac033045641d461280f902ba031c1308229041a052c033852f2cea0d4406188b3104a22a443285892116066c5dd82db02af4b3ca2f403382ba41d40638229045608740ab81b90066009c16e8db48373031c16181470f26117499c4157845641d46128b6301f2030c45488070ff608a40638227041a02fc07bcb99054e11ec38f834f00660c6c2a2833904ca29ac451808f154500ce1158b63173241d461280f9018622a442888070ff6153411480c7041a00cc2a88de104b2538c0478bfb17520eac60540bf804e03da019c22b02062d8c106821d044e41d411480f9017e030c459882502ba031c130831d176a31541a8954707de04d41db8efd1bda0e841c08067006620ec2e19882820708341159075045203e405f9075045609842a6820d02ae170c0ae8ec5018622a47f08066817f030c458887f0a9a09845d78c2502ae170c0ac81b90a9a055c06188b110fe182445988251152031c1f783f1060e07d405f8b57136e040c40b83c50e3e266c9ea8bf8817f030c459882507e20cac1f783b7116221fc304850511521c6caa18dd7261e4f54352806723ae51b405f8b7e83732ebc0638c3122424c3cc7792db00cd03e62a68229045641d40638261041a1ce41d783b5037203e42a8833904b20cf45748ad705b224d4582860704b601a212ccb0f04b22baa19ec0c3115221442a6833c8673154406188a90ff61534063870721ee) (q (ReplayFast.packedGroup 6 0x19a157c59300cd0ab62f280668557174c03341af835e019a154c5b500cd0a9e29c8066854b17041ca413382660b0207ac0f5112d09eebbd82e683e70d440f940e39b06038a139c097077d09ae0cf844e84cf1ab42a9425f87120dc20f9d76903e5096e7af843e82fb16f40be425986aa0ab212ad8ad13d1069e38281a6809f170c027423f920a019a11ac72315e508ce66f938c844702ac2f8421d84f6000210ccb63173229f49f142179a9a0a5c73441f58bce019a0f5c6511b5107a63588218822714240a341078276044c07681c3020d07963fd8807011d00360068c6683a7003452f41b9801a07aa0dbc00d2759069e0068c6a83470034b7541a1801a4e020ccc00d2b19065e006953e83230034a9c4187801a252a0b5c00d12dd056600689ec82af00345bc4155801a2f020a7c00d182505360068c0882970034598413b801a2b42098c00d164104960068c5a823f00346374113801a305a088c00d1749041e0068c3a81f300345d140f7801a2622076c00d16e9032e0068a92818f003461b40c3826e4ee205cc3832d1902a60068b1c80eb0e74ad140698a66019a014c351008900762dc8254801b01a401480a9001a007403a8707307e31a45ce814b061901a60618067018e02e4034800d003a01d4383983f173a2ef41dc956c817316ec05c406980520b1c006801d027a01d462789c717322ed45b1866f20c25a2411f8068818f01d40548c68818716d405cc075001a00a41da80a9003a1c1cc1f8c69173a0c345de944d0772489c3f088a881630ed405b8de3268e020e357862d255e0aec1f38082814702dc0d485c1007609c4a2c8111081a049499540298052028a054c39b06ad0036054800d0e0e041a054c3af003a62cc05486af057a038c978951b2a0e016c0cc40a9805e0c02036ccdf203e02a2027c5c5022d00a606188a90ff604f403a870700322c4c0178c4317390076027942f01720534027801d06a262ec05c8355069a030c45488070ff61894036813101ee12e41ae835f04ae04d401485bb076a03f413582a9056e02c41cb8d9103360fd4c5d81130d5e18946be86c5094d01b6027801d31761abc1aa8353069a1bc406188a90ff616bc09d80a305c2176417c83b506ba0d7c12b813500d902e600e86f10a9a189403a80b9155a31a205cc01d009e02e418283510b720d5437880b7076a378c0d1826a81730554027c01d06aa0d4c1a8834d018622a43fd8625027a1c1c027832d0d5a02e4190954d00321eb4252800d00ce031c08f843d02b102e60278025003a0e6c065808500ea1c1c5ec87070d0e0d541a981a90b821d8405c8c1504e22b4c8cc945881731ab42a6813d2f363f446e38367029e02e2065c625065a1bc421884390555031e03a8b172c8e2db2027c14d003a0d4406188a90ff601d4027802904ae0ca4051404f803a0d4403a80c31152013c06385e3076a1abc1a688070ff6189438386f5173a1d84449928f04ce12e4033911304ae03f4154839122ae14bc0ab40c7803a0d4406188a900ea1abc1aa8353069a031cc3b924305520ed45ce8807072e066c9b68da2809f00741aa835306a20d3406188a9100e189403a870704c22ff42eb80f9268e053435783b5251e03f43b082a92b4e0e5c0cd936c803b00740278191076a00943568625065a05ac0339421018e061c022852d018622a442887fb00ea032c07680d504be170405b826b026a11ec9278e61186103b600e804f0322032c1da8625065a05aca10818701da0af415d9093040a1704a0f40ed83221894196802501da031c383933f0ec206a20c8c625065a035c07382b72499032e00e804f0c4a0114a10816b00ea0c142dc83b5004a18941968187018622cc41288a90ff602dc6f18c7d23b653941798257290a04d43ec815d06c658fc59681032ea1013e00e80250c4a0cb4a10816b008a14b4065804f02ab1ab438382250031013e06188a90ff601d4612832116c629f41d7804f06c604dc2e080d7015a04d43ef8a4e81971ab43128067018e030c03a8154803b053400e862502d6508402286250d5e019c29680cb02af031c06180751cd605567308c68803b18940b5817f2842061c022814d0d5e62ec1da8a6d22da128c15b82050b7609d408980b1003a0d241ed82fe829b1c1c1ef801880bf28948898a18806f00d401080372085000e02f80028297445445488070ff65a2404788c08287518c033413180ea2e7208cc0850031045e469806682074954aec888c81ff14cc29a86ed0d5e102c1c940fd8d5e0bdc0d082fc81f34d1c0144079822e0aaa03ac1030a9a01e4098807500f203f407f8b8701f21abc06188a910ca0d4444682bd25ea0edc0cd95850d661a7c24a92bf143a019a07fc0c701f21abc07f807500f2030c454886501fa2e241a892f503362874043969900cd03fe03c80fd00ea00bc2a68b87005e03e43578971173216ec09d407581f21abc03a80ff071a030c45487fb01fa046446083468233030c08c88a881ff168409d826080eb1c7c03c80c311521fec06380fd0dea01d425888930b5a2d248898265154d01d603c854d026201e407e80ff0b4a019c5d580f9018622cc41288a71fbe5204b9f912900ea170c106832b0d664abc2be40ff8e3e030c4598825114e3f7c45487fb01fa03e416386f517565204b9f912900ea224c27680ff03d2) (ReplayFast.packedGroup 6 0xed40aa80c702b210c435280870b8206a405b812f01f2047c3f18757047e026c1db812502ba0bec0cd8ff503ba076c89f8f6a813f0aec6af409d827e049204dc09b02b22cca04dc1d3018e021c09b808501f2413c4008857047e5a040924085813617d41868085036e065c38f834f280a0ec4006409b82b2049404d80ab118d026ec5e8124812f009c1304085810e03e2039c02d01f101a696f82432929019e15382ab035e019a030c4751b0900a60fe82c8804f16fc042853125f604d4030908500e601a40148099006202744b2894313260b04832809725222784013891b12065d9c4c140978e3a23bc842899312ca036c0688097139608e410985a305aa240c7034029a5f6050402c842300c24bec2988029018901a697d80610a6201a4310802901365fa47649213018a034406e80df0182120413f997328a101ce12f8072813701a497d80610a621884014809f0e2a1c4c06280c101360274cb986a2813f41d429880690c4200a4030908525f6594c0624069810a09b497d806100b2421429880690282027c062c14100b20214298905d0846425c210843304121ca41c2409f88465822039d6b730ba5a3c24082be80d30d0c09a818b12d61e9473e87a515e623f2030c119010e4bec0a0808503220524034806108664172030c0cf25f6021c04281910282027c03980cb036a087c034907503a6052409a85312c264884b0a854913ee0184823842509ce0b04a76817f03de1c74164814d069a0dd4280906b1dc603145b140cfa5f6021c0428191028201a40a494fa819702140348149028214c40654073810a021c0c8806925f605040a4853100e6032e2b0841f20b901ce0428087032201a497d81490282003409a853100e610dc21a817d1b22059402281530c4208d2039d2fb028205240428087032201a406780cb0a6201cc156809f20ba00e42128433083e139c0f789f722b606840238f44819f0ecc042853101aa080c10394130aca10dc21a817d02ca5d02065c08725f6050404f83b302920b0cc1480cb05920f4c3ac966b082a135499840cb810e021406c850104ce4e9204fc3b3010a484c6ed82312dd20aac8f482c303b501a6006818b01ee061c44f816a805f008425780cb05e2021c07c81b9005e065c034402f895e055401783b51b420c340548199018e16b404693e30d7a2034bb740698042032c0aa8135045616ec0ef81d9013e06bc07c819b05e2047c2dd802f00d24b4406386f90b5a524c76688410b86033c25d4069805e01a415780c72e321be42d69410819712bc09a822b0b76021c06580c71b422aac96881d901fe4d5c8f497188197021c2d384af045616ec37c852f0196065c07280ed0e5a041c0cd861f045604d48f481d4820f14bc2d3977f0b1103b60548021026a08ac2dd81d9033616242e180ed0e52186a076c0f902aa00bc11e8893028a047a072c021010e03e40aa8135045616ec01783b50d5e140c11e819b023e1c9440697710619032e0cb86f91ff200be38d871d05e2047a00cc019036e0664054813d04ba00bc9f180f880170ed411e8125058e06ac07c830d069e056415b8085001617c406381550156065c0838225076e0bec9eb87530336074c3638db523b502ae05581a70d4e0032055c5a1010e02ac065814b02ae0bcc9f140ab855216fcaab82370156021c07280f90772047a072c5a10e3a1c9441287390e6a03941f6811101da04ec19983cb026102ae2d085bf018e0c34055844103a502ae154871d0b4216fcaab88b910c608dc0638331092a006439a924304aa056436486c70ed2214c19781350502066c3958db503aa02ac87682230ea109562d087350d36188442a800c84470a040cd86c91b6a088c0ea41a78b82053a072c5a10e8a069c38e85a111723f7c3a286d501c908de2dd82a9046e0c1c08f42378b82065c2e185a105521c743958751076e1cd4043873902aa006418683cb01f103962d0873501ca1d1c3599874839f1c7437d87252b1e08da043c02f010d06ae01680a8827f0b2c0634087803200b64d083af010e09d42dd802727fa06ac446813f07b209cc92a9125069252144e1802d2a0904fe3578027027e1d9a043c087055206bc1d782bd14ee0b841d2809d056a0f243b04087823e1c6c00686f7075e021c0e782bd25ea0e9437783b7259a04940cb86b30779021e092800d04aa021c08f871b0b461bdcb1740878336047c97484950d5e00bc04342558132053c0f38761078e0c3a0e7c2bd0d5e02dc2e081e7281a1d840e78254860f17140924301830a04f217cc2f91f8504be39e80f90372041e0aa87e30619038613080c7265260fc0e9812f026e0c0400c80e101f2102413080c7001a1d840f38197020e1c6c988430184c2031c07082fd805e03e211ac0a915e60c32112c2bb017d042e3118235081d00866ed813504620ecc3af82fd082a5e0cb7482310b760ecc0ec82030ebe485411291f90042042c759925285fb5e0cb74810b0ebe16ec118921527be0f3a169ce3f1f420b4c7a242f99f92161477042f78dee112a179c00d04ca0c320a6c5a30b4e053205fc2a7017d01de232807685df119422642e788ca114a0a3c47d028d0b76235814685b711b40a342d98ce2051a167c677028d0b2e2b581468593160c2f942c38b06424a033c59b00cd0b062cf80668577129403342b58952)))) (q (q (ReplayFast.packedGroup 6 0x3a3a07bc04300ca3a0c01d95db224a063c18c8d53052e39da072c04301ca19ac0548c5708ba124cac198070cbd039600597e918a1019614a829f053639dc6a991c31cdd0156005803b00ca3a4c74780551d1a13046a983872985015602180651d2603b46a9805501ca009c8ca8e6f027a0a648be8e8280ab009c02180651d26194473b863901da354ccb98e95083e1114af8843f00aa39bc2578007051e2bb4a2d8e830f920d0c3c182c7114903b620f80271ffd019607b80ed1d06632c6a980f900b6019473740f9804e479a07bce8d05b63a3a076c13d053e0a546a9938b1ced039674784c124ee3a32070d5df0015037e08b8bf681b70aa417040d986a25f140cd8fe3035d034600580cf870e00ea065c56f16a50316134900304d9030601d80c11f160a7414d8d9f24ce11e2060c03b05220a3c1468dc524ce3ec205cc17702ea3992055c095028d02a6bf4800a813f010c597404d8d5a027a01dc00b009a3d148d0813d007602a41328c688153002c8d0803b16e502261328b728077002c021813d018a468404c867b009a3d1401d8265015602247e697fb0d5e3e8414680a9000102ae021804d1e8a0d0c5348a7b1f4102260628099009a04f435986af255e02ac00580c5013219ec02683b528a500ee0058043027a031404c867b009a3d140608d7516d22ef458992af00763e84a79828d004200041dc97451f6d00ee0058043018a02640268f451aea2c4c3578bbd16d219ec01d819b06565e7c0448001004202e418840c18016010c09e80c52342026433d804d1e8a5fec7d0828d2c9a000435780a98b02093c20b40998e2e002a026c00b018a374c00591a100760264062804d1f96546c13682c701823f240658fbd00b6159c2b084e904e207fc153823b048a090c1618f9900020e34054830b22661f7487182ef05ce10743208fc3185e3f32065c0c5009a12047e540c180160314764803b29ee3f0c240826d058e00ec0628fbd00b6138c20e827105de08ec1228243020a20ac7cc800126ae43ac18598f8809b5794005403b80161c5c021803b1e8a01341a18a691f42098caba40b980863d14146846329aa3e82026c03b018a04f402680ab8002123c231404d801600ec0628dd30d5e0ed401ec0432c0500ee9e0951b1686016c01d8243048e423406280b9143204f405580c1058e0eb406582651e8a4154138804d007a014c6dc8e3f01e20286050913b00ed032e05c8a56815702f409e80ab01963e8401b800b018a19ec7e5951b05363d12065c04306aa454c89a837b04b25c3c09683190c4a06b205ed1a1001502ae0058043017204f406280ab010e0ed401390250e2e1cac33d96a3017a5decaed976b1b72281c7d08299300a4d647a240c58016010c81287290e5a031466f806d2a5e002c02180c5204a1ca4396806d1e8a337c7648fc7068629f416982cb0193009c580406d80da09b2062c0270016031438b8fc71b7213047de8651000265cc7e68639017246548f38f4508c60154a2d8e3f21821dd48bf40c58016031406480272632032c8ff84fd204a1cac05f82f90016409439587292e86135c21f40cb8192632406c91fe81933ef47e382db0d023f2a062cfc7019203147de40c98016010c064802723fe107c06c80e91d92409411c872d04b503260058fc70e2e409409e872b0e5a527c6dc84c11f7a19440008463018f009c91440c589825e6c6dc40c389aa0692060c0ab017302e406083011b7102e60608db9018602e478540c38086002c0608db902c6030c0fc80271d921c5c0af97112ef6576c7e3867b196a3e840ba8e3f1d125aac9ac828b043a3d12061c5110183030478581631f8e05b40b98ebd1d12048c01398028183058c04380bd8086002cb53818923b25dec63190e52b8a07ec813867b140d02e60bb8fc68157010c10a929e815300e41ac82b926fd0296021821b06d1028e021826d0302086c1a18cd4813b010c136818104360d0c79e409b815e33da047d5ff2d3502369f18b8e810f3b240054085858614f4ab84083804e5aaa039c19316c5011e2698216808742140054033835e5f12017c13701a60322010c13d04ca2e7200cc6f70e4a22e48b2880d006500362d5800e8017009c04380f90e3e0064130802f018e1be4005872510062034006808f0619003600c800d01f20984005830d03464f8a00cc30d00320084063808701f2376c91e82aa805f04f40178019058e031c0a785ad00160c340d580f901864ee40e98135045202e400c402f861a031c0a785ad0df2002c042811f0e361c9440180190152310c17e40198016031c0aa8019023e0214016830d010e03e40218019023e0c34063802d0016011c9f14019861a055439e871b018e1be4055800b010e03e40dc8073029e16b404680c307ae4ee4401880d03a6083401783a7076a0062039c0f90fc60294054402d84c21694178400b832e064403980830322002c182809d061a031c391834f018a578c114959280170644005811f005a04ba005c0830e461a9418680c70322026c051809d017a055404380f9069e0794af1881f026a4cac1068227001502f6352830d032202f404d400b801626c41f840a3876a07a2041c431018205640c883b50d4a170405b820b018a30541c180a3261a020a062c191061a003418280c70e46074c070813707c604f2060c30d0322) (q (ReplayFast.packedGroup 6 0x1b605e813d039a2dcc6348265018e3d1a034c0bd00d2026407280c5020e009c3968729027a04a4036818c80d302f463680990d020294034818101d6039c06b807b018a1ca439684b300fe051ca4a8d5d2e3d051e06e8b4328cd01ee0a3813d00d206046d4807b06460294a068b43004e63820a3c681017a04f403480010302037424484851b525d1c01d8b43010e317430082e3038242346b7814680d34ea4062872d0e5201a40524181817a0604145824f018a1ca420b4181813206042478680839b02f401380870251060609e8da9017a016c13880a5048a0924357950680f7000403e807b0c8251aa052c0bd04da0604052419f81ca0262060c0990182031c0f5418dae8e1954b144127818a1cb4394809901ca04f403681272e8e19447df406d9f46337c0368f4705fe062613181a682835d1c8df9222813b1cb49d4809d007a4e9c0344133aac240842b3412f820e186a094cc5d059630e2093c0af05ba36ea014c5650ace00a4153412388ea02bc8ff8db681a30574ab040c188ea02bc6db409baaaa086203bc26d059900ae09e802b01362442015c4f719ee1304015406586ce0c0a02cc3670399001e326812f023211841b28132800b00140688007008f009c4344005800a04f2020c72b0e5a1332002c0270182001c01d8041031a062400291d9075e048c53c872b00c9010602c80070082049c6cf803b00ee36bc14680471b19049e0608007019e034424f80e28183016400380410076049c08b8d9f0076127cacd8d8d01820a340888daf019e06a492b412780b2001c01d818d2422600c0918127070205040878064816306d400d8f3a80cb015424497ec80b3001c01d8059031a484406b802730065aac094812705160734091856480b3001c020802700ca00ec02c83190516045cb554043808602c2005c19f0015004e009800a83b311dc00541d780860c4207ec04301f9074e021827a83a3093400541b18362002a00ac015001501d60218074838b010c9e141c180865dea0dec0432ac506e6021826b001506de3b8800a836b010c10a41ab83ae002a0d3c0432c990696021969c8347010cae641a18086576a0cec04323a1066602189d8832f0e7c0054195808645f20c9c921001506460219124831f010c5fa418b8086588a0c3c0431cb105fe021915282fb010cae241738086529a0b6c04325e505ae0218de282cb010ca52415f80862bba0acceef0015055e021913482ab010c9b741538086594a0a7c0432ff50536c06800a8297010c87241498086318a0a3d79d00150516c04800a8283010cb97413f80865c4209dd6e5001504c6b89800a825f58e4005412da1b2002a092d5a50015047e7fb800a823721640054119993e002a08bc38700150446388800a821f1d5400541078eb6002a082c043175d03fe0218baa81f7010c5de40f9808608e207bc043144d03c60218a2a81df010c5df40e58cf6002a067c04306850316812800a8173010c50440a180862eda041c043178501e60218b7680cb002cc2f8d8d1b5e0a6c6e2867b00ca617c9d482f503a247da03bcdc51b3e0a546d74041800e01bc03b8041027a020c03c816301134fb40e0408381823c8414b8f5a80f3002c01d8493004e11741c3849f032a03047ad4041801601dc0208007007602241c3808300ee001c020808900b300ec005838706ce010c9e1805927da01e2044cfb1027a0a74c2f8f3a80ef002c0208007007619ec03b83870112617c9d4836706de0dac0418f3b1f223ea4050801b26fe0bd451281bd1db9020e18c8083051502867d7816f1d710226021803b1ede3e241a180a1038202240bb83b51df6071c1cc90188143002c01d838727d90226005803b070e286409e81c109863c8203bc007027a0224147800b00760e1c03b8a188113002c003813d00760a3c33d83630ffe222c044838700ee2972044d1a900160a3c01d838714ae01de013800b00760e1c24f8f5902de3aac091971480ab1c4c00540418082009c02a40578272071202ac00b000e015406796aa80ab002c003805900aa03ec195803b027a0a7c14c8f5b1e4219ec240858106d64ea41b38f591ea23d2c794810d06de0714755811b02de07c413c4055800e0cac5a18057256e2964136404780161c4495b81c1048e0312003c0071d0602240238d5300aa090c0208e7680ab4d1c044404780aa123c02340078016022401d80071aa60e1c82940078086002c04480e505d6001c174805505da3a3ca6f80f1014201dc0b180b92e26576a050c00b00aa011c044867b274e39dc07282df1d020b1c3ba910704810226021800b00aa011c07293cd1cde0b1c01d8e8f0e2203dc741917d027a022424b847726de47441a48d53000e537c07780b90141022674180f90112010c0058055008e19ecbfd8e9501f2039463286af2f3e39dc14786411aa6122474640f98016010c02a804722fa454c07282c70cf61cf4bfd8e950d5e5e7c73b828f1aa612240878e8d1ad219041688e8081ef04f4005832b1cde039402a80470cf600ec14c828d1aa639dc9d482f5070e4762072c04306863a0cb26826d04c639ba032c0432c9a099453d8a68808f034400580431d2604f40328e8301ca3a44bf4871301ee454c8be8343033a4cac45d90f50696011a07bc043140903962e18e9300aa04f40328e8301ca17d407b8e650bf6) (ReplayFast.packedGroup 6 0x2c0138261022e005450c8031144a1bec01c8193006a444c1ea8a5680730004005802704c200c408b8015144a2864a9a817a802b009c0008039022e002c0d081b9004600545b1813d008e032c0058261023e19944888c8b04ae12e403b8b68808f000401c813d022e002c0d081b90046043c0d4804704da2442023c039041a005409e800b16c615bc5808b4f020a37ac5a84015827a000401c820d022e06e400581a1008e064c0188015026e002c1308c2d04ca570c0464015800200e410681170372002c0d080470326098400a8023023e1994246825700a6015c61695c3009630ca02bc031001615bc5cc8e6b27c5014e6aa8e85052639e2023c0150046011c09b813d04da1232023c11f0cca041409e818b07e2207c58088c9185900e6000811f022e00e4000811f022e530c00a80231a92011c02e81d500a612d409e405380020db40928053056209c2026c213013d00e609e94c3000200540118d4906da011c092805d0ef200e402d4047800206c4018836d02561edc09240398ab6536201ac0010062045c512871f2a9640da018c02300610056011801500630f740d596b30d2a046200ac0010062043c0db800b004e098408b8035027a026c00a8a1915ba2dbc5b4915f013d005600080350016009c130809b027a002409a8117292e207c00a953502be55ec109805707e100569f18b65173a1b6400a40358002045c01381930f2900c60008117008d008e000813d004e0dac031811f02321604851812503ea00d416181172d56017401883270be2002c13081390a5a193c087824f049600e401185c307820dbc13b8665088e49a40d480ad092a161c43388890faa01340b48b13163246a456e4063821e141a02ec0010016045c0d081d9033a075202dc05b066d015e0248045163e002c586810f036a2a7c0644051822e0002022c00107720d3c02480090ffa01145868213022e06d2022c001034e500c3fc8fdf069e0ee400487fd041a41b413680490b76045c0da8001022e041c0a2861b00aa45dc2e188e320e60dbc1b6870505a23c72020c04915cd00f608386a50b76054201dc2e115f500de8ec804102f900266ba84fe800300040628729017a0114004819f035a1bb420b4009801200ec136803680771a0404c4037801200dc00080c50e5a1cac3948099010e009c05e864b050e00f401d852102664eec0ae837510d2068cb638250807b033c09380af1f3a06247a14009808a0004062872d0e52026401e80e5001205548e18232807b4e6c01e4009818a1ca439693c9006e00240008051032a01742864051804e48a4a2c843e808b021c01b919f02ba0704062872d00020c7c9788375050a0c9406e80090e56015c022820504fa0a9c042805080af00dc37680c50e5a0004043919f02ba07041ba828928e61cac013810d2e2a4d4c02b404d827a006c0da82a0806f000404c8651006e0dd42ae81ad008a03ac32440378132000432880c50e5202f41088416801300040628729017a02640738161001219449d482112a0d00260b0917b26650006004817f03c203a407380990cca02f4043802700d21c6c09e800100c600dc026819f0d9e01b4ba382e300fa0c4c03a803b090a01aa03ac1010c0213846128c5718a240e4141406b80d60022036c009027a013404c848900d745ec0b097b0809b00240bf80e901aa021c9288141007663240608122806f00240fd81f906fd002604c8087009a00dc24480090296513a004c027010e0314395872d006e00240cb804d006e009c04380c50e561cb400480810132122444c944e801305240044037806e0314396872900d64f2409e8da9168601d401b813d1b52009c026806d04ae5d1c0cf80990cca021c034871b00f63144616856f14ad01ee1308077958625243118b6e80db00dc09e8da91686546cba380c50e521cb403593c90e56021c013807500da39acaa5856f2b8630b203ad08d02ba12746c8406d816e5ddc28782b301f101ae01b8076809b02f4043804d01da6324068979a809b009c01b9229059900de0438027006e05b4914952727ca10fc02680cf018a1cb4395816525962b4a026c087019e009c0d08d73087d00de04c8665010e009c13080690e3601ac382813d00fe013404e806d006e2cac4a48b9c806f067c0678195018a1cb43958729010e009c05e803700f654940f981a12d4601d4084977703ad0276026813d01321994043802704c201a438d80fb1292027a026c19f019e02f402680fb0d4e010c07f404d80fe01ac0348705033e06540e2832b018a1cb439580bd004e01b40268b9d2a4a00dc03d8d51013a5a8a036c32b017a0264034838d077244a40ab8fb9103a01b43b9404d80fe067c0ca832b018a1cb439580bd010e009c034803700f60684b51809d02ae496c161826f009902760cd9525035e0edc2e2822f07d901fe09e80cf0132199405e8087004e0984034871b16c63144132807b118a06846b98e6a80db170c2e285f9054e00ec242856080d704f40cf8c61017a067c0a780cf032a071419580990cca021c013826100d21c6c0778b6f04ca252475f95d117424aac03d8d511ae501a605e806900da067c0bf8195019e01ac06283b50e5201fc043802718ba01ec530856f187101fe87a98d280f75c7cbba815680d702f4036819f18da01a40a780c501321ca404e848100d5))) (q (ReplayFast.packedGroup 6 0x4f40178e87016600247a0402f827a007408f80e1004e098456e8b73013e2da45b1871b003d0076054801c805706bc97a402186a200cc42780d8803b009c00e8105004215bc130813d01f60994aa4402181420076013801d0e3602a4130802104265ab409e8025171e30b4132808f16ca0d8c58095c30ff602dc40f8102804b084c2b7803f20ee034c2e182a70f5605e42b140218152007438d802500425552012c027027a3094079826518a10086010801c80470b3c1f14021827a02a46288e6b04ca0d8c3fd881f00420a945cc4021816e040a00ec027003a02a41308163023e04f461c8c5d0ade084c069802f103e57acc78829f0049007608f80828007094c36d86dd27b10006015802100020074028802b0cca1ad435b871b027a008c50c8a110072295ca9a894903da0f846f585ff0776000a011c01d005604f4004826d019e0004028801700a6015c0ba8177004639b477881c90396024a011c02b003a014402b806f00462bec21b84af02be1c8c39e80530a9e04f40048333023a0114024804103a22c3202bc13d001209b4067866500ba069c03082772986120402b40618546547c26487d315ba2beca4b8137086e2c0202ed4c31b09014e015805129861a9400e802b027a002413680cf0d66008c6c281a7090206fa011c01d005604f4004826d019e0004332817502de014c754801500463cd478c873f0c823cfc2af8cf680a700240d39323111e200c1b1801b94f6027a000c01d00a200ac33286390d6604f4067826d00123cf40c381a7008624446c7801b2752008c35287371d5a238c991800102ce223c7388803038e385cc08404380a2530a00dc0511222363c00d93a900463d3434f842d1d5a238c0d68167038239c40e481308043005c31c811a803b00ac31c86b3003a00e43578051002e1cf41708021144a0d4444692cd25ea0af400a902f0d3e16eca7b4021802e0b842d083b500a22864357871b01160144029401d8d5e1cf42a7813d058e00ac00b86650d66017401383b505c2010c2d0801d069e018407d8c2d077204dcb578062803b00ac00b86650e3601e45ce8b8f004240e45c38049003a2e62031c14d18a1018601586650c46099426c911280872da439e86390e36009c5a9903900862d1202ed2af0d5e014444692cd07b20eb415e80e3002a373c96f902b0322352202dc1ed1bd605c408540579b0219046c4402b827a00ac16c802700a2015c02d8135027a10fcbcd8173001206646c98185030d016e09e82d900b6014402e945d030a295a02dc051027a28640c2805b00bb0144434979b1aad016e09e8a19030a04d421f979b02e600246c94057818e00ae09e802b0cd6015a015c027005630b40288b690152295c1308c51042615bc01f80d30e7e4d2202bc0a9027a00ac38d802704c202d438286b300a2015c5b189d114a201cc6128b0d04ca525c0e192af103e232c6038055076a1cac02d907307de170c10680f5290a05aa02dc3b707724aac5cc405780a204f4015871b004e098405a86b300ae286456e8b53042615bc02c9321076e0ee49558b2a80b3170c2e282a71fb200542b1405780a204f4015871b004e098405a86390e7a09941d489490d4a153c024953500a7552c39e80428093084cbc68049007e2c045c7888d076e0c5a01fc2130ade00fc95a40498b861cfc2e2907b01be080440f40478e36295c50c8a51075228f2015c02b027900e602880f08057027c01380a90142014407881050ade04dc07d866b04ca3d84012c49f1d2d0006107800080470dbc000401b86d6000200bc111000100561b680008023009c00880150045004600080270046039408881a9014e033c0088627022e21a4012801b002e0dbc015401b8002045c06781b5003602c40308f3c804b000401180e5022e009c43481110352030ca9385c1002200949fb86a50072079c00081f700465374023811701ca189c10682c3017e157c155801704c206d4b2080f0804b00042e08117004e008c072864d0ca221a408893e50352029c06780110c4e131c0ad987d058a07040ac855f002e04f40da801b016201844884011804e008c072843f00460094326811505ca0042012c11500460394012957f00021ab4312832d0046044411081e703522542023c0070e36028a01cc737019a077201ad255057a56d465a40238002008c02a81070e5a1cac394811703424f240e08027006a00e40b280b7062a127c0ee81f70a2500e6000803500aa041c08b8027006e0694b3f40358002008c08b8055020e06840d18315004e10fa011c027004500c60cd87cd035d00a60248b008047000402a8107022e00c401b82610e5200a401a836b06ce195c02c86590a5a0a9ca6e871d00725f14953819b092a163443588bf2a6a008c09e4039992a1a7201ac00100aa041c08b8037019e08b2014c00100aa041c08b813f023e00a41b792308063000402a8107022e00dc0a9813f023e1174b3f8029022a074a011c001022e015408381a1030a009c05d8dc71b620b3c0d34017806a0004011801702221bb43788031070258fc32781e706764d42018c001002e09b4067836b006100d600b8001019e09b40328031866a04f2011d4cf0029005e00080230222005a011c00101ca045c0d081a3062a009c00ac0e5087d001e0118015286600040878015036e001c08f40158002) (q (ReplayFast.packedGroup 6 0x1994017802b18c204dc0f681c31632304415280371741005e0288a5c80230014000802f00a22974002802f0ade00aa006c005027a00bc0098001001a09940158d8f00a229740448960801b00140178c6080135a546364005800e001438d871d002e028a002c00d0026006c00281370051001600d8011000e003400a801318d20014aba8008800b005c00e8c0d247a006447a8b9d000a1a9408981d118a1007601b82a517390066257852111ea16ec01d4009827a0034004826d019e3cf404a80288023006400680110b42007404b401b800e0064007813d0cca00340088013002a09941c788351196006c39185a1012e18dc0a2803f025e223c282826d019e170c401802106ba0d8c01886d70a8e5954839401b8026003400c800f027a001c00886650046252494e8135026e006c01380512a69009e0078665029a01040288046803712c49958b1e801b001c00d8033002604f400680190022003c2dd8145002604f4332801500a200d40c281ed01920ed401c81bb008200b2006c2650e36003c3328097004e06cc006802d0082032200bc01701b500ee00b803a807f005c1704027804e309201cc017004e0b5a01ac027148900ae0138c328053014452b4021830a02aa00ac01301f6005409e800f002e099433285c103ce01e444f82e102bd005601380fb020a004c07f813d038604dc01c4001802a03ec02880170026005401f8029005600cc000856f18a1000601381370002098406988cb27060edc1dc8c5100422e72014c14d005100ce0138c2c80530054014800718d100a609e8033005200540098051034e00fc09b8034807f005452b4035801e033c028826d002600241b18f3d0ff6017440f817707e100ce00a80fa805304f4013803300522e3c00b81e68067009c082801307725cf45804029802600b40198029004e2be2019c02728fa004a014c027020a0004382906f0e3600a40c183b7171e2c041d7835100e2169c019402d804e2fda00ac02700260054082802d0e361c140008043027a19ac132906f006a2be401f894901220d340228bf6806b009c00a8105005a00040098705027a09948378043006a1a9c5bf888d04e649541db832b030500d6009813d04ca19ac0a68034808b1a9c000804b110a169c0a14043827a005c0d48017004e0054082802d0002004c382826520de1c6c0f3803f804e19ac0828ae500a2016c512402d802e0054009813d005a01040f38007004e2c144b38b92805b004c00a813d004e00b461c4035804e0984025402d804e0994335800b04c2570c0254015802e004c09e802d000e04dc0288015007e285401a81a9147d00d6009813d04ca19ac2d68034807f005c02882650cd61aa4a909287111e289440181e706ba10ac51f4015802e0144009802d026e04f4335871b002a079c81c8a3c802b0054000870500a2004c0168137027a0994512805f20de1ffcb0080b8802b005c0d480010e0a0144009802d026e04f4132866b002a289402f906f0ffe03dc4458a22802b004c0168137027a19ac0a6835100021c6c02890391476223497a83b70029005e00b800e806b1a9c025403180a22982016c013027a19aca2e402b804e30b4634800b153e3142009c01302790066340800e80272da40138013006a006444180cf04da027c08e800f002e19940048b731e7a3354005802d16c601dc0db82ca8027009c01a80191106033c136809f023a003c00b86650e36002479e802b002206dc165903b16c616842d2843f002612fc15580be8057009c007809f0032002456e871b1106005c332868116de01dc6f585a104c20834aa94019806200ac0208018806f003c00b81e28033009c5a9800f013e1c6c33284b9168a16b4357803700322caa015c02716a600c439e871b001e199437b803f0056010425c8b450b5a2342020c00f002e06a201fc02716a61c6c00780170cca00fc5b7903903522d1201fc00f002e06dc1d682bd0c4a031c07e40378d660004be78b6e806b009c5a94031800e2dca017c0e5001d007e021800e803b1694155812e802b066c0d78fe30b8a21ac4678746801f0144013811f002a28645308a4514ae0f5400e8a3d0b5a003a00ec027002a295c50c811f14c20f5438d801d036a54d40cc80e104c20bda00ec027002a286408f8a6101e21ac41528a2506a2074400e849f2b0d007635880b7076a1704995817303ba06f40e0813f2a36143c15990d28037009c61c40158152009c00e871b002a006c09b810504c201cc09e802f1602007c616402f804e058c00d8015026e04140398213003a04d46168027027a098438d81050df60994bc68b8f06a200bc8f083b72f8a00cc0cd85c5039d00be01383b52b864cac0d081c1027e00d200ec027002a006c09b811f187100560548b63009a009c5a98015023e0074015cb730242027a00ec0a916c615bc00a83b7023e0d44be2803116e50056013801b01522d8c5a9856f013e084c0b18055006e00740088f11002a359200ec027003602a41308b63023e2dcc5a9856f16d2058c02a8037013e084c09e813516de19ac9908059031e500200dc01d00362cac013811f16e6027c1dc871b16a65374054826116c6084c1f791e1104621fc25c804f1bd1006e013801d013e2d4c08f8b7300360d440548b63042615bc83b802a80370074017801b027900be0138163019e) (ReplayFast.packedGroup 3 0x3e001401780010056005c00086f9001a003c09e8665000e1cf438d800b0026005409b800302ee5ab400c8011103e0fbc895800918c22c6401e8948802316ec009813d0ff6224c1b1803b04ca09740208b108007001c000800d002a004c09b813d0b76004410696ad0032034c001881f007644ac0208b18803300142dd85a50b5a0aac033812d1709004600285bb027604bc01d82ab0b4a000a006c0010056000462b8015001a025c0038013026e0092006c001002d001e000800718d9002e002800d005e0004008801918da002c62b4019800a00540098001005e005c002800f027a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42381 : (runProg 6 (evenMask 217) (s42381,get4 s42381 0) p42381).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h56 h64 h78 h84 h90 h91 h98 h107 h108 h114 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u34 := (R u98 Z1712 98)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s42381 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3569,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z745 71),(R (R Z4762 u84 84) u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1642,Z5730,Z1642,Z1642⟩,⟨Z2472,Z6929,Z2472,Z2472⟩⟩,⟨⟨Z185,Z3763,Z185,Z185⟩,⟨(R Z942 u27 27),(R (R Z5086 u84 84) u90 90),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u98 Z1847 98),(R Z5990 u28 28),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z7113,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4127 u84 84) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1129,(R (R Z5274 u56 56) u120 120),Z1129,Z1129⟩,⟨(R u71 Z2023 71),(R Z6494 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3019 57),(R Z7424 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z575,(R Z4399 u114 114),Z575,Z575⟩,⟨(R (R u91 Z1393 91) u123 123),Z5535,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R Z2267 u43 43),Z6793,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3372,(R Z7595 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3616,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u78 Z788 78),Z4819,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z5767,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2507,Z6971,Z2507,Z2507⟩⟩,⟨⟨(R Z268 u14 14),Z3833,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z992 u28 28),(R (R Z5142 u84 84) u114 114),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u117 Z1900 117),(R Z6086 u108 108),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7198 u108 108),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1169 71),Z5312,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2077 u120 120),Z6630,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u62 Z3181 62),Z7496,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z621 u14 14),Z4514,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1495 u125 125),(R (R Z5578 u56 56) u120 120),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2348,(R Z6814 u108 108),Z2348,Z2348⟩,⟨Z3424,(R Z7692 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3675,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z823 1),Z4861,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u98 Z1760 98),Z5821,(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨Z2632,(R Z6998 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z306 7),Z3877,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u117 Z1064 117),(R Z5176 u84 84),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1952,Z6298,Z1952,Z1952⟩,⟨(R u117 Z2862 117),(R Z7255 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4230 u114 114),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R Z1229 u84 84),(R Z5365 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2128 121),Z6719,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3232 u64 64),Z7520,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z4640 u56 56) u120 120),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1575 u27 27),(R (R Z5650 u56 56) u120 120),(R Z1575 u27 27),(R Z1575 u27 27)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6854,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3472,(R Z7753 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3732,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z877,(R (R Z4902 u56 56) u120 120),Z877,Z877⟩,⟨(R u107 Z1808 107),(R (R (R Z5854 u56 56) u114 114) u120 120),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2664 u123 123),(R Z7049 u108 108),(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨(R u71 Z327 71),Z4004,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1104,(R Z5207 u90 90),Z1104,Z1104⟩,⟨(R u7 Z1987 7),Z6382,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2946 57),(R Z7357 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u107 (R u91 Z538 91) 107),(R Z4286 u90 90),(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨(R Z1312 u28 28),(R Z5398 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z6753,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨(R Z3315 u120 120),(R Z7562 u108 108),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z705,(R Z4692 u114 114),Z705,Z705⟩,⟨Z1595,(R Z5693 u114 114),Z1595,Z1595⟩,⟨Z2435,Z6896,Z2435,Z2435⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3593,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z751 71),Z4771,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1650,Z5736,Z1650,Z1650⟩,⟨(R Z2480 u64 64),Z6933,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R Z191 u84 84),Z3778,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u91 Z961 91),(R Z5107 u84 84),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1854,(R Z6014 u108 108),Z1854,Z1854⟩,⟨(R u117 Z2746 117),(R Z7132 u28 28),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4139 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1139 7),(R Z5292 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2041,Z6514,Z2041,Z2041⟩,⟨(R Z3092 u64 64),(R Z7447 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z583,Z4416,Z583,Z583⟩,⟨Z1439,Z5541,Z1439,Z1439⟩,⟨Z2318,Z6799,Z2318,Z2318⟩,⟨Z3378,(R Z7623 u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3642,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u78 Z796 78),(R Z4832 u114 114),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u65 Z1700 65),Z5773,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2548 121),Z6976,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u78 Z284 78),Z3859,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1023,(R Z5149 u84 84),Z1023,Z1023⟩,⟨(R u117 Z1911 117),(R Z6130 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u62 Z2790 62),Z7204,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4191 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1175 71),(R (R Z5334 u90 90) u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2081 u120 120),Z6650,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3201 126),Z7501,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z4543 u56 56) u120 120),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1499 u125 125),Z5601,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 Z2360 62),(R Z6829 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3430,Z7700,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3692,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z847 65),Z4867,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R u98 Z1764 98) u114 114),(R (R Z5835 u56 56) u120 120),(R (R u98 Z1764 98) u114 114),(R (R u98 Z1764 98) u114 114)⟩,⟨Z2642,Z7007,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z314 7),Z3881,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1077,(R (R Z5182 u84 84) u114 114),Z1077,Z1077⟩,⟨(R u98 Z1957 98),Z6326,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u117 Z2866 117),Z7308,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u78 Z484 78),Z4246,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5372 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2157 u34 34),Z6731,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z3245,(R Z7529 u28 28),Z3245,Z3245⟩⟩,⟨⟨(R u78 Z690 78),(R Z4651 u114 114),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1581,(R (R Z5660 u56 56) u120 120),Z1581,Z1581⟩,⟨Z2411,Z6881,Z2411,Z2411⟩,⟨Z3500,(R Z7760 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3738,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z882,(R Z5060 u84 84),Z882,Z882⟩,⟨Z1824,(R (R (R Z5861 u56 56) u114 114) u120 120),Z1824,Z1824⟩,⟨Z2669,Z7082,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z331 71),Z4023,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1113,Z5237,Z1113,Z1113⟩,⟨(R u7 Z1995 7),Z6398,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2952 121),Z7383,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z550,(R (R (R Z4303 u56 56) u90 90) u120 120),Z550,Z550⟩,⟨(R u91 Z1370 91),(R (R (R (R Z5405 u56 56) u90 90) u114 114) u120 120),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R (R u107 Z2241 107) u123 123),Z6765,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3323,(R Z7578 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4722 u56 56) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1606,Z5700,Z1606,Z1606⟩,⟨(R u107 Z2440 107),Z6900,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3608,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z775,(R (R Z4781 u56 56) u120 120),Z775,Z775⟩,⟨Z1654,(R (R Z5744 u56 56) u120 120),Z1654,Z1654⟩,⟨Z2490,(R Z6942 u108 108),Z2490,Z2490⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3789,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z974,(R (R (R Z5124 u56 56) u84 84) u120 120),Z974,Z974⟩,⟨Z1863,Z6030,Z1863,Z1863⟩,⟨(R u117 Z2755 117),Z7164,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4150 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1146 7),(R Z5298 u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2055 u56 56),Z6530,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3115,(R Z7457 u108 108),Z3115,Z3115⟩⟩,⟨⟨(R Z594 u108 108),(R Z4447 u114 114),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R Z1469 u30 30),Z5549,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2332,Z6803,Z2332,Z2332⟩,⟨Z3385,Z7638,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3649,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u78 Z800 78),Z4842,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u98 Z1739 98),(R Z5778 u114 114),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2582,Z6980,Z2582,Z2582⟩⟩,⟨⟨(R u78 Z290 78),Z3863,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1048 u53 53),(R Z5155 u84 84),(R Z1048 u53 53),(R Z1048 u53 53)⟩,⟨Z1927,Z6174,Z1927,Z1927⟩,⟨(R u126 Z2818 126),(R Z7217 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4208,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1187,(R Z5350 u90 90),Z1187,Z1187⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6670,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3205 126),Z7510,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z641,(R (R Z4578 u56 56) u120 120),Z641,Z641⟩,⟨(R u126 Z1541 126),Z5615,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2380 126),(R Z6835 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3443,Z7725,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3708,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z854 65),(R (R Z4886 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1789 u43 43),(R (R (R Z5840 u56 56) u114 114) u120 120),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2649,Z7026,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z318 71),Z3886,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1083,(R Z5192 u84 84),Z1083,Z1083⟩,⟨Z1966,Z6354,Z1966,Z1966⟩,⟨(R u57 Z2938 57),Z7326,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4258 u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5377 u90 90),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2162 u34 34),Z6737,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R (R Z3260 u123 123) u125 125),Z7547,(R (R Z3260 u123 123) u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4664 u56 56) u120 120),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u91 Z1585 91),(R (R Z5669 u56 56) u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2427 u43 43),Z6887,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3506,(R (R Z7764 u28 28) u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z160,Z3752,Z160,Z160⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z5067 u84 84) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1828,Z5947,Z1828,Z1828⟩,⟨Z2676,(R Z7091 u108 108),Z2676,Z2676⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4038 u56 56) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1119,Z5245,Z1119,Z1119⟩,⟨(R u71 Z2010 71),Z6414,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2963 121),Z7400,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z557,(R Z4310 u90 90),Z557,Z557⟩,⟨(R u91 Z1378 91),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2256,Z6773,Z2256,Z2256⟩,⟨Z3337,(R Z7584 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4727 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5709,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2446 107),Z6906,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3612,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z782 u14 14),(R (R (R Z4796 u56 56) u90 90) u120 120),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1658,Z5761,Z1658,Z1658⟩,⟨(R Z2502 u108 108),Z6957,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3823,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z982,(R (R (R Z5135 u56 56) u84 84) u120 120),Z982,Z982⟩,⟨(R Z1894 u53 53),(R Z6062 u28 28),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2764 117),Z7176,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z386,(R (R Z4167 u84 84) u114 114),Z386,Z386⟩,⟨(R u71 Z1161 71),(R (R Z5304 u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2067,(R Z6562 u28 28),Z2067,Z2067⟩,⟨(R Z3123 u108 108),Z7490,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R Z598 u108 108),Z4485,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1484,(R (R Z5569 u56 56) u120 120),Z1484,Z1484⟩,⟨(R Z2342 u125 125),(R Z6808 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3412,(R Z7647 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3661,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z809,Z4848,Z809,Z809⟩,⟨(R u98 Z1751 98),(R (R Z5787 u56 56) u120 120),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2613,Z6990,Z2613,Z2613⟩⟩,⟨⟨Z296,Z3873,Z296,Z296⟩,⟨Z1054,(R (R (R Z5169 u56 56) u84 84) u120 120),Z1054,Z1054⟩,⟨(R Z1945 u34 34),(R Z6194 u28 28),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R (R Z2848 u53 53) u56 56),Z7243,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R Z461 u14 14),Z4215,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1205 u56 56),(R Z5358 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6710,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3209 126),Z7516,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u78 Z681 78),Z4586,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1557,Z5636,Z1557,Z1557⟩,⟨(R u126 Z2388 126),(R Z6843 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3449,(R (R Z7737 u28 28) u108 108),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3715,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z866,(R Z4892 u114 114),Z866,Z866⟩,⟨(R u107 Z1796 107),Z5846,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2658,Z7038,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z322 71),Z3983,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1098 u30 30),(R Z5201 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1977,Z6366,Z1977,Z1977⟩,⟨(R u57 Z2942 57),Z7338,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u91 Z525 91),(R Z4271 u90 90),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u121 Z1280 121),(R Z5390 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2226 107),Z6749,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3294 126),(R Z7557 u108 108),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u78 Z701 78),(R Z4686 u114 114),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u91 Z1590 91),(R Z5687 u114 114),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2431,(R Z6891 u28 28),Z2431,Z2431⟩,⟨Z3517,(R Z7849 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z164,Z3757,Z164,Z164⟩,⟨Z924,(R (R Z5075 u84 84) u90 90),Z924,Z924⟩,⟨Z1838,Z5970,Z1838,Z1838⟩,⟨Z2686,(R Z7103 u108 108),Z2686,Z2686⟩⟩,⟨⟨(R u7 Z339 7),Z4048,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1125,Z5258,Z1125,Z1125⟩,⟨(R u71 Z2018 71),Z6442,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7413 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z569 u28 28),Z4379,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R u91 Z1389 91) u123 123),Z5519,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2260,Z6782,Z2260,Z2260⟩,⟨Z3353,(R Z7591 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z736 71),(R Z4756 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1638,Z5716,Z1638,Z1638⟩,⟨Z2459,(R Z6922 u28 28),Z2459,Z2459⟩,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3570,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z746 71),(R (R (R Z4765 u56 56) u84 84) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1643,Z5731,Z1643,Z1643⟩,⟨(R Z2475 u64 64),Z6930,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R Z188 u84 84),Z3764,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z943 u27 27),(R (R Z5087 u84 84) u90 90),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u98 Z1848 98),Z5994,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R (R Z2716 u84 84) u114 114),Z7123,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4128 u84 84) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1132 7),Z5275,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2024,Z6498,Z2024,Z2024⟩,⟨(R u57 Z3020 57),(R Z7434 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z577,(R Z4400 u114 114),Z577,Z577⟩,⟨(R u91 Z1426 91),(R Z5536 u114 114),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2295,Z6794,Z2295,Z2295⟩,⟨Z3373,(R Z7596 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3618,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z791,(R Z4820 u114 114),Z791,Z791⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5768 u114 114),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R u57 Z2509 57),(R Z6972 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R Z269 u14 14),Z3835,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z994 u28 28),(R Z5143 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u117 Z1903 117),Z6094,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7200,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1171 71),(R Z5329 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2078,(R Z6638 u108 108),Z2078,Z2078⟩,⟨(R u62 Z3191 62),(R Z7497 u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z625,Z4515,Z625,Z625⟩,⟨(R Z1496 u125 125),(R (R Z5584 u56 56) u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u62 Z2351 62),Z6815,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3425,(R (R Z7693 u28 28) u108 108),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3689,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z840 65),(R Z4862 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u98 Z1761 98) u114 114),Z5822,(R (R u98 Z1761 98) u114 114),(R (R u98 Z1761 98) u114 114)⟩,⟨Z2634,(R Z7000 u28 28),Z2634,Z2634⟩⟩,⟨⟨(R u7 Z308 7),Z3878,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u117 Z1067 117),(R (R Z5178 u84 84) u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1953,Z6306,Z1953,Z1953⟩,⟨(R u117 Z2863 117),(R Z7288 u108 108),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u78 Z477 78),(R Z4232 u114 114),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5367 u90 90) u114 114),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2136,Z6720,Z2136,Z2136⟩,⟨(R Z3233 u64 64),(R Z7524 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z686 78),Z4642,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1578 u27 27),(R (R Z5651 u56 56) u120 120),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2401,(R Z6874 u108 108),Z2401,Z2401⟩,⟨Z3473,(R Z7754 u28 28),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3733,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z878,Z4903,Z878,Z878⟩,⟨Z1814,(R Z5855 u114 114),Z1814,Z1814⟩,⟨(R Z2665 u123 123),Z7062,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u71 Z328 71),Z4010,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1105,Z5224,Z1105,Z1105⟩,⟨(R u7 Z1990 7),(R Z6386 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2947 57),(R (R Z7358 u28 28) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z546,(R (R Z4291 u90 90) u114 114),Z546,Z546⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5400 u56 56) u90 90) u120 120),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),(R Z6754 u28 28),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨Z3318,(R Z7563 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4698 u56 56) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u91 Z1597 91),(R (R (R Z5695 u56 56) u114 114) u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2437,(R Z6897 u108 108),Z2437,Z2437⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3595,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z754,Z4772,Z754,Z754⟩,⟨Z1651,Z5737,Z1651,Z1651⟩,⟨Z2482,Z6934,Z2482,Z2482⟩⟩,⟨⟨(R Z192 u84 84),Z3780,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z966 u84 84),(R Z5108 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u98 Z1856 98),(R Z6015 u108 108),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u117 Z2749 117),Z7143,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4142 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1141 7),Z5293,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2052,(R Z6518 u108 108),Z2052,Z2052⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7448 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z584,Z4419,Z584,Z584⟩,⟨(R (R Z1446 u84 84) u90 90),Z5544,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2319,Z6800,Z2319,Z2319⟩,⟨Z3380,Z7625,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3644,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u78 Z797 78),(R (R Z4835 u56 56) u120 120),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u65 Z1701 65),(R Z5774 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6977,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u78 Z287 78),Z3860,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1044,(R Z5150 u84 84),Z1044,Z1044⟩,⟨(R u117 Z1914 117),Z6142,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u62 Z2792 62),Z7210,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4199,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1182,(R (R (R Z5337 u56 56) u90 90) u120 120),Z1182,Z1182⟩,⟨(R Z2082 u120 120),Z6654,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3202 126),(R Z7502 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u78 Z631 78),Z4558,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u126 Z1530 126),(R (R Z5605 u56 56) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 Z2362 62),Z6832,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3433,Z7703,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3694,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z849 65),(R Z4877 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,(R (R Z5836 u56 56) u120 120),Z1765,Z1765⟩,⟨Z2643,Z7016,Z2643,Z2643⟩⟩,⟨⟨(R u7 Z315 7),Z3882,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1079,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1079,Z1079⟩,⟨(R u98 Z1961 98),(R Z6334 u108 108),(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨Z2868,Z7314,Z2868,Z2868⟩⟩,⟨⟨(R Z490 u90 90),Z4248,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5374 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2159,Z6733,Z2159,Z2159⟩,⟨Z3257,Z7534,Z3257,Z3257⟩⟩,⟨⟨(R u78 Z691 78),(R Z4652 u114 114),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1582,Z5661,Z1582,Z1582⟩,⟨(R Z2423 u43 43),Z6884,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3501,(R Z7761 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3739,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5062 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1825,(R (R Z5866 u56 56) u120 120),Z1825,Z1825⟩,⟨Z2670,Z7083,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z332 71),(R Z4026 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1114,Z5240,Z1114,Z1114⟩,⟨(R u7 Z1996 7),Z6406,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2953 121),(R Z7384 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z551,(R (R (R Z4304 u56 56) u90 90) u120 120),Z551,Z551⟩,⟨(R u91 Z1372 91),(R (R Z5406 u90 90) u114 114),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2253,Z6766,Z2253,Z2253⟩,⟨Z3326,Z7581,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4723 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1614,(R (R Z5705 u56 56) u120 120),Z1614,Z1614⟩,⟨Z2441,Z6903,Z2441,Z2441⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3609,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z777,Z4782,Z777,Z777⟩,⟨Z1655,(R (R Z5750 u56 56) u120 120),Z1655,Z1655⟩,⟨Z2495,Z6946,Z2495,Z2495⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3818,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z976,(R Z5125 u84 84),Z976,Z976⟩,⟨(R Z1869 u108 108),Z6046,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u117 Z2757 117),Z7165,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4151 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5300 u56 56) u114 114) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2057,(R Z6542 u28 28),Z2057,Z2057⟩,⟨(R (R Z3118 u108 108) u123 123),Z7459,(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩⟩,⟨⟨(R Z595 u108 108),(R Z4448 u114 114),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R Z1470 u30 30),Z5550,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2334,Z6804,Z2334,Z2334⟩,⟨Z3386,(R Z7639 u108 108),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z802,(R Z4843 u114 114),Z802,Z802⟩,⟨(R u98 Z1740 98),(R (R Z5780 u56 56) u120 120),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨(R Z2584 u34 34),Z6981,(R Z2584 u34 34),(R Z2584 u34 34)⟩⟩,⟨⟨(R u78 Z291 78),Z3864,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1049 u53 53),(R Z5156 u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1928,Z6178,Z1928,Z1928⟩,⟨Z2825,Z7221,Z2825,Z2825⟩⟩,⟨⟨Z436,Z4211,Z436,Z436⟩,⟨Z1193,(R Z5352 u90 90),Z1193,Z1193⟩,⟨(R u121 Z2115 121),Z6682,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3206 126),(R Z7512 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z651,(R (R Z4579 u56 56) u120 120),Z651,Z651⟩,⟨(R u126 (R u78 Z1542 78) 126),(R (R Z5629 u56 56) u120 120),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u126 Z2382 126),Z6837,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3445,(R Z7728 u108 108),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3710,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z856 65),Z4887,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1790 u43 43),(R Z5841 u114 114),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2651,(R Z7031 u108 108),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z319 71),(R Z3903 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1088,(R Z5195 u90 90),Z1088,Z1088⟩,⟨(R u98 Z1968 98),Z6358,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u57 Z2939 57),Z7332,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R Z4259 u90 90),(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u98 Z2171 98),Z6743,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R (R Z3263 u123 123) u125 125),Z7550,(R (R Z3263 u123 123) u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨(R u78 Z696 78),(R (R (R Z4682 u56 56) u114 114) u120 120),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u91 Z1586 91),Z5670,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u107 Z2428 107),Z6888,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3509,(R (R Z7765 u28 28) u108 108),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z161,Z3753,Z161,Z161⟩,⟨(R (R Z915 u90 90) u114 114),(R (R (R Z5070 u56 56) u84 84) u120 120),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1835,Z5954,Z1835,Z1835⟩,⟨Z2680,Z7096,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4039 u56 56) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1121,Z5248,Z1121,Z1121⟩,⟨(R u71 Z2012 71),Z6422,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z7407 u108 108),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨Z559,(R Z4311 u90 90),Z559,Z559⟩,⟨(R u91 Z1379 91),(R (R (R Z5416 u56 56) u90 90) u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2257,Z6779,Z2257,Z2257⟩,⟨Z3341,Z7586,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z723 7),(R Z4751 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1634,Z5710,Z1634,Z1634⟩,⟨Z2451,Z6911,Z2451,Z2451⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z783,(R Z4797 u90 90),Z783,Z783⟩,⟨Z1659,(R Z5762 u114 114),Z1659,Z1659⟩,⟨(R Z2503 u108 108),(R Z6961 u28 28),(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3824,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z983,(R Z5136 u84 84),Z983,Z983⟩,⟨(R Z1895 u53 53),Z6074,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7182,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z387,(R (R Z4168 u84 84) u114 114),Z387,Z387⟩,⟨(R u71 Z1163 71),Z5306,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2069,Z6574,Z2069,Z2069⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7491 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z599,(R Z4492 u114 114),Z599,Z599⟩,⟨Z1485,Z5570,Z1485,Z1485⟩,⟨(R Z2344 u125 125),Z6811,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3413,(R Z7649 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3663,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z811,Z4852,Z811,Z811⟩,⟨(R u98 Z1753 98),Z5788,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2619,(R Z6992 u28 28),Z2619,Z2619⟩⟩,⟨⟨(R u7 Z302 7),Z3874,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u117 Z1056 117),(R (R Z5172 u84 84) u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1949 u34 34),Z6226,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z7244 u108 108),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R Z462 u14 14),Z4223,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1207 u56 56),(R (R (R Z5360 u56 56) u90 90) u120 120),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6713,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7517,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u78 Z682 78),Z4587,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1563,Z5637,Z1563,Z1563⟩,⟨(R u126 (R u78 Z2390 78) 126),(R (R Z6844 u28 28) u108 108),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3469,(R Z7739 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3725,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z873,(R Z4893 u114 114),Z873,Z873⟩,⟨Z1797,(R (R Z5850 u56 56) u120 120),Z1797,Z1797⟩,⟨(R Z2660 u123 123),Z7039,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u71 Z324 71),(R Z3986 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1101 u30 30),(R (R Z5202 u90 90) u114 114),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1981 7),Z6374,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2943 57),Z7347,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4274 u90 90),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1296,(R (R (R Z5394 u56 56) u90 90) u120 120),Z1296,Z1296⟩,⟨(R u107 Z2228 107),Z6750,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3302 126),Z7559,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4688 u114 114),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u91 Z1591 91),(R (R Z5690 u56 56) u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u107 Z2432 107),Z6892,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3519,(R Z7851 u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z165,Z3759,Z165,Z165⟩,⟨(R Z938 u27 27),(R (R Z5078 u84 84) u90 90),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1839 u34 34),Z5974,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2700,Z7105,Z2700,Z2700⟩⟩,⟨⟨(R u7 Z340 7),(R Z4123 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1126,(R (R Z5265 u56 56) u120 120),Z1126,Z1126⟩,⟨(R u71 Z2019 71),Z6450,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7418,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z572 u28 28),Z4382,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R (R u91 Z1390 91) u123 123),(R (R Z5529 u56 56) u120 120),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2261,(R Z6783 u28 28),Z2261,Z2261⟩,⟨Z3355,(R Z7592 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z739 71),(R Z4757 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1639,Z5725,Z1639,Z1639⟩,⟨Z2461,Z6923,Z2461,Z2461⟩,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z748 71),(R Z4766 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1646,(R Z5732 u114 114),Z1646,Z1646⟩,⟨(R Z2477 u64 64),Z6931,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨Z189,Z3775,Z189,Z189⟩,⟨(R u91 Z954 91),(R Z5104 u84 84),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1850,Z6002,Z1850,Z1850⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7124 u108 108),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4136 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1135 7),Z5276,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2030,Z6506,Z2030,Z2030⟩,⟨(R u57 Z3029 57),Z7442,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z578,(R (R Z4411 u56 56) u120 120),Z578,Z578⟩,⟨(R u91 Z1427 91),Z5537,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2310,Z6795,Z2310,Z2310⟩,⟨Z3375,Z7603,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3619,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z794,(R (R Z4823 u56 56) u120 120),Z794,Z794⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R Z5771 u56 56) u120 120),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6973,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z270,Z3854,Z270,Z270⟩,⟨(R Z995 u28 28),(R (R (R Z5145 u56 56) u84 84) u120 120),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u117 Z1905 117),Z6114,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2772,Z7202,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1172 71),(R Z5330 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2079 u120 120),Z6642,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7498,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u78 Z626 78),Z4523,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R Z1497 u125 125),Z5586,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u62 Z2354 62),Z6816,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3427,(R Z7695 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3690,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z843 65),(R (R Z4865 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u98 Z1762 98) u114 114),(R (R (R Z5825 u56 56) u114 114) u120 120),(R (R u98 Z1762 98) u114 114),(R (R u98 Z1762 98) u114 114)⟩,⟨Z2637,Z7003,Z2637,Z2637⟩⟩,⟨⟨(R u7 Z309 7),Z3879,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1070,(R (R (R (R Z5180 u56 56) u84 84) u114 114) u120 120),Z1070,Z1070⟩,⟨Z1954,(R Z6310 u28 28),Z1954,Z1954⟩,⟨(R u117 Z2864 117),Z7295,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u78 Z479 78),(R (R Z4243 u56 56) u120 120),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5370 u56 56) u90 90) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2140,Z6725,Z2140,Z2140⟩,⟨(R Z3234 u64 64),(R Z7526 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z687 78),Z4647,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1579 u27 27),Z5653,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2404,Z6876,Z2404,Z2404⟩,⟨Z3475,(R (R Z7755 u28 28) u108 108),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3735,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z879,(R (R Z5057 u84 84) u90 90),Z879,Z879⟩,⟨Z1818,(R Z5856 u114 114),Z1818,Z1818⟩,⟨Z2666,Z7077,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z329 71),Z4020,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1106,Z5225,Z1106,Z1106⟩,⟨(R u7 Z1992 7),Z6390,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2948 57),Z7364,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z547,(R (R Z4292 u90 90) u114 114),Z547,Z547⟩,⟨(R u91 Z1368 91),(R Z5401 u90 90),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),(R Z6760 u108 108),(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,⟨Z3319,Z7564,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4699 u56 56) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u91 Z1598 91),(R Z5696 u114 114),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u107 Z2438 107),Z6898,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3596,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z758,Z4774,Z758,Z758⟩,⟨Z1652,(R (R (R Z5740 u56 56) u114 114) u120 120),Z1652,Z1652⟩,⟨Z2488,Z6935,Z2488,Z2488⟩⟩,⟨⟨Z194,Z3782,Z194,Z194⟩,⟨Z971,(R (R (R Z5112 u56 56) u84 84) u120 120),Z971,Z971⟩,⟨(R u98 Z1857 98),Z6018,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u117 Z2751 117),Z7153,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4144 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1143 7),(R (R Z5295 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2053 u56 56),(R Z6519 u108 108),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z7449 u28 28) u108 108),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z586,Z4421,Z586,Z586⟩,⟨Z1447,(R Z5545 u114 114),Z1447,Z1447⟩,⟨Z2320,Z6801,Z2320,Z2320⟩,⟨Z3382,(R Z7628 u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3645,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u78 Z798 78),Z4838,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u65 Z1703 65),(R (R (R Z5776 u56 56) u114 114) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6978 u108 108),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u78 Z288 78),Z3861,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R Z1046 u53 53),(R (R Z5151 u84 84) u114 114),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1919,(R Z6154 u108 108),Z1919,Z1919⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7211 u108 108),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4203,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1183,(R (R Z5346 u90 90) u114 114),Z1183,Z1183⟩,⟨Z2083,(R Z6658 u108 108),Z2083,Z2083⟩,⟨(R u126 Z3203 126),Z7503,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u78 Z632 78),Z4559,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u126 Z1535 126),(R Z5611 u114 114),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 Z2365 62),Z6833,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3437,Z7718,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3696,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z851 65),(R (R Z4880 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1787 u43 43),Z5837,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2645,(R Z7023 u108 108),Z2645,Z2645⟩⟩,⟨⟨(R u7 Z316 7),Z3883,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1080,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1080,Z1080⟩,⟨(R u98 Z1962 98),Z6342,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2869,Z7320,Z2869,Z2869⟩⟩,⟨⟨Z493,Z4250,Z493,Z493⟩,⟨Z1235,(R Z5375 u90 90),Z1235,Z1235⟩,⟨(R Z2160 u34 34),Z6734,(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨(R (R Z3258 u123 123) u125 125),(R Z7535 u108 108),(R (R Z3258 u123 123) u125 125),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4662 u56 56) u120 120),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1583,Z5665,Z1583,Z1583⟩,⟨Z2425,Z6885,Z2425,Z2425⟩,⟨Z3503,(R Z7762 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3741,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5063 u84 84),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1826,(R (R Z5867 u56 56) u120 120),Z1826,Z1826⟩,⟨Z2674,Z7084,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z333 71),(R Z4027 u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1115,(R Z5241 u114 114),Z1115,Z1115⟩,⟨(R u7 Z1997 7),(R Z6409 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),Z7385,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z553,(R Z4306 u90 90),Z553,Z553⟩,⟨(R u91 Z1373 91),(R (R Z5407 u90 90) u114 114),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2254,Z6767,Z2254,Z2254⟩,⟨Z3328,Z7582,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4724 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5706 u56 56) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2443,Z6904,Z2443,Z2443⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3610,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z779 u14 14),Z4783,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1656,(R (R Z5751 u56 56) u120 120),Z1656,Z1656⟩,⟨Z2500,Z6947,Z2500,Z2500⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3821,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z977,(R Z5131 u84 84),Z977,Z977⟩,⟨Z1871,Z6055,Z1871,Z1871⟩,⟨(R u117 Z2758 117),Z7166,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4162 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1149 7),(R Z5301 u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2058,(R Z6550 u28 28),Z2058,Z2058⟩,⟨(R (R Z3120 u108 108) u123 123),(R Z7484 u108 108),(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z4458 u56 56) u120 120),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1471 u30 30),(R (R Z5563 u56 56) u120 120),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2336,Z6805,Z2336,Z2336⟩,⟨Z3388,Z7641,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3653,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z803,(R (R Z4846 u56 56) u120 120),Z803,Z803⟩,⟨(R u98 Z1743 98),Z5782,(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨(R Z2585 u34 34),Z6986,(R Z2585 u34 34),(R Z2585 u34 34)⟩⟩,⟨⟨Z292,Z3866,Z292,Z292⟩,⟨Z1051,(R Z5165 u84 84),Z1051,Z1051⟩,⟨Z1939,Z6182,Z1939,Z1939⟩,⟨Z2842,(R Z7223 u108 108),Z2842,Z2842⟩⟩,⟨⟨Z440,Z4213,Z440,Z440⟩,⟨Z1199,(R Z5353 u90 90),Z1199,Z1199⟩,⟨(R u121 Z2117 121),(R Z6694 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3207 126),Z7513,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u78 Z679 78),Z4582,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5632 u114 114),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6838,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3446,(R Z7735 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3712,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z859,Z4888,Z859,Z859⟩,⟨(R Z1791 u43 43),(R Z5842 u114 114),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2652,(R Z7032 u108 108),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z320 71),(R Z3978 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1092,(R Z5197 u90 90),Z1092,Z1092⟩,⟨(R u98 Z1969 98),Z6359,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u57 Z2940 57),(R Z7333 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R Z4263 u90 90),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5380 u90 90),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u98 Z2180 98),(R Z6744 u108 108),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u126 Z3291 126),Z7551,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u78 Z699 78),(R (R (R Z4683 u56 56) u114 114) u120 120),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1588,Z5671,Z1588,Z1588⟩,⟨Z2429,Z6889,Z2429,Z2429⟩,⟨Z3510,(R Z7766 u28 28),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z162,Z3754,Z162,Z162⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z5071 u84 84),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1836,Z5958,Z1836,Z1836⟩,⟨Z2681,(R Z7097 u28 28),Z2681,Z2681⟩⟩,⟨⟨(R u7 Z337 7),Z4042,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1123,(R (R Z5255 u56 56) u120 120),Z1123,Z1123⟩,⟨(R u71 Z2013 71),(R Z6434 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7409,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z561,Z4371,Z561,Z561⟩,⟨(R u91 Z1381 91),(R Z5417 u90 90),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2258,Z6780,Z2258,Z2258⟩,⟨Z3351,(R Z7588 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4752 u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1635,(R Z5711 u114 114),Z1635,Z1635⟩,⟨Z2454,Z6919,Z2454,Z2454⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u78 Z785 78),Z4815,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u1 Z1672 1),(R (R Z5765 u56 56) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2505 u108 108),Z6965,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3825,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z986,(R Z5138 u84 84),Z986,Z986⟩,⟨(R Z1897 u53 53),Z6078,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7188,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4172 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1165 71),(R (R Z5310 u56 56) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2071,(R Z6586 u108 108),Z2071,Z2071⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7492,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z615,(R (R Z4504 u56 56) u120 120),Z615,Z615⟩,⟨Z1487,(R (R (R Z5574 u56 56) u114 114) u120 120),Z1487,Z1487⟩,⟨(R Z2345 u125 125),Z6812,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3420,(R Z7690 u28 28),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z35,Z3665,Z35,Z35⟩,⟨(R u1 Z814 1),(R (R Z4856 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u98 Z1756 98),(R Z5817 u114 114),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2620,(R Z6995 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R u7 Z304 7),Z3875,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u117 Z1058 117),(R Z5173 u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1950 u34 34),Z6286,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R Z2850 u56 56),(R Z7252 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u78 Z467 78),Z4227,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1210,(R Z5361 u90 90),Z1210,Z1210⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6717,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3211,(R Z7518 u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z683 78),(R Z4627 u114 114),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1569,(R (R (R Z5640 u56 56) u114 114) u120 120),Z1569,Z1569⟩,⟨(R u126 Z2391 126),(R Z6846 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3470,(R Z7749 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z88,Z3727,Z88,Z88⟩,⟨Z875,(R (R Z4895 u56 56) u120 120),Z875,Z875⟩,⟨(R u107 Z1799 107),(R (R Z5851 u56 56) u120 120),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2661 u123 123),Z7040,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u71 Z325 71),Z3994,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1102 u30 30),(R (R (R Z5205 u56 56) u90 90) u120 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1984 7),Z6378,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2944 57),Z7348,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u107 (R u91 Z529 91) 107),(R Z4275 u90 90),(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5395 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 Z2230 107),Z6751,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3303 126),Z7560,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4690 u114 114),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u91 Z1592 91),Z5691,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u107 Z2433 107),Z6894,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3521⟩⟩,⟨⟨⟨Z166,Z3760,Z166,Z166⟩,⟨Z940,(R (R Z5081 u84 84) u90 90),Z940,Z940⟩,⟨(R Z1844 u34 34),Z5978,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R (R Z2713 u114 114) u120 120),Z7107,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4124 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1127,Z5267,Z1127,Z1127⟩,⟨(R u71 Z2021 71),Z6466,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7419 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z573,Z4383,Z573,Z573⟩,⟨(R (R u91 Z1391 91) u123 123),Z5530,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2262,(R Z6789 u108 108),Z2262,Z2262⟩,⟨Z3357,(R (R Z7593 u28 28) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z740 71),(R Z4758 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1640,(R Z5726 u114 114),Z1640,Z1640⟩,⟨Z2463,Z6925,Z2463,Z2463⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3591,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z749 71),(R Z4768 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1649,(R (R Z5735 u56 56) u120 120),Z1649,Z1649⟩,⟨(R Z2479 u64 64),Z6932,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R Z190 u84 84),Z3776,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u91 Z958 91),(R Z5105 u84 84),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1851,Z6006,Z1851,Z1851⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z7126,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4138 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1137 7),(R (R Z5289 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2032,Z6510,Z2032,Z2032⟩,⟨Z3071,(R Z7444 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z580,Z4414,Z580,Z580⟩,⟨(R u91 Z1430 91),(R (R Z5539 u56 56) u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2316,(R Z6796 u28 28),Z2316,Z2316⟩,⟨Z3376,Z7618,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3620,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u78 Z795 78),Z4827,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u65 Z1698 65),Z5772,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2547 121),Z6975,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R Z271 u14 14),Z3858,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R Z996 u28 28),(R Z5147 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u117 Z1909 117),Z6126,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u62 Z2789 62),Z7203,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4187 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1174 71),(R Z5333 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2080 u120 120),Z6646,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3200 126),Z7499,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u78 Z628 78),(R (R Z4541 u56 56) u120 120),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R Z1498 u125 125),(R (R Z5595 u56 56) u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u62 Z2356 62),Z6818,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3428,(R Z7696 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3691,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z845 65),Z4866,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u98 Z1763 98) u114 114),(R (R Z5829 u56 56) u120 120),(R (R u98 Z1763 98) u114 114),(R (R u98 Z1763 98) u114 114)⟩,⟨Z2640,(R Z7005 u108 108),Z2640,Z2640⟩⟩,⟨⟨(R u7 Z310 7),Z3880,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1076,(R (R Z5181 u84 84) u114 114),Z1076,Z1076⟩,⟨(R u98 Z1956 98),Z6322,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u117 Z2865 117),Z7301,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z481,(R (R Z4244 u56 56) u120 120),Z481,Z481⟩,⟨(R Z1232 u120 120),(R Z5371 u90 90),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2149,Z6729,Z2149,Z2149⟩,⟨(R Z3235 u64 64),(R (R Z7527 u28 28) u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4649 u114 114),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u91 Z1580 91),Z5656,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2409,(R Z6879 u108 108),Z2409,Z2409⟩,⟨Z3498,(R (R Z7759 u28 28) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3737,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z880,(R Z5059 u84 84),Z880,Z880⟩,⟨Z1823,(R (R (R Z5860 u56 56) u114 114) u120 120),Z1823,Z1823⟩,⟨Z2668,(R Z7078 u108 108),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z330 71),Z4022,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1108,(R (R Z5232 u56 56) u120 120),Z1108,Z1108⟩,⟨(R u7 Z1993 7),Z6394,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2951 121),Z7365,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z548,(R (R (R Z4302 u56 56) u90 90) u120 120),Z548,Z548⟩,⟨(R u91 Z1369 91),(R Z5402 u90 90),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),Z6762,(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,⟨Z3322,(R Z7568 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4700 u56 56) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1603,(R (R Z5699 u56 56) u120 120),Z1603,Z1603⟩,⟨(R u107 Z2439 107),Z6899,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3606,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z764,(R Z4778 u114 114),Z764,Z764⟩,⟨Z1653,(R Z5742 u114 114),Z1653,Z1653⟩,⟨Z2489,Z6940,Z2489,Z2489⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3783,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z973,(R (R Z5121 u84 84) u114 114),Z973,Z973⟩,⟨(R u98 Z1860 98),Z6022,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u117 Z2752 117),(R Z7163 u108 108),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4147 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1145 7),Z5297,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2054 u56 56),Z6526,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7451 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z589,Z4441,Z589,Z589⟩,⟨Z1461,(R (R Z5548 u56 56) u120 120),Z1461,Z1461⟩,⟨Z2330,(R Z6802 u108 108),Z2330,Z2330⟩,⟨Z3384,Z7630,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3647,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u78 Z799 78),Z4839,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u65 Z1704 65),(R Z5777 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2581 u34 34),Z6979,(R Z2581 u34 34),(R Z2581 u34 34)⟩⟩,⟨⟨Z289,Z3862,Z289,Z289⟩,⟨(R Z1047 u53 53),(R (R (R Z5154 u56 56) u84 84) u120 120),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1924,Z6162,Z1924,Z1924⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7216,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4207,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1184,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1184,Z1184⟩,⟨(R u57 Z2089 57),Z6666,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3204 126),(R Z7508 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4567 u114 114),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u126 (R u78 Z1536 78) 126),(R (R Z5614 u56 56) u120 120),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u126 Z2377 126),Z6834,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3441,(R Z7723 u108 108),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3707,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u65 Z853 65),(R Z4883 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1788,(R Z5838 u114 114),Z1788,Z1788⟩,⟨Z2646,Z7024,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z317 7),Z3885,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1082,(R (R (R Z5191 u56 56) u84 84) u120 120),Z1082,Z1082⟩,⟨(R u98 Z1963 98),Z6350,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R Z2876 u120 120),(R Z7322 u28 28),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R Z514 u27 27),Z4251,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u57 Z1242 57),(R (R Z5376 u90 90) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2161 u34 34),Z6735,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R (R Z3259 u123 123) u125 125),Z7537,(R (R Z3259 u123 123) u125 125),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨(R u78 Z693 78),(R (R Z4663 u56 56) u120 120),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u91 Z1584 91),(R Z5666 u114 114),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2426 u43 43),Z6886,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3505,(R (R Z7763 u28 28) u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z141,Z3750,Z141,Z141⟩,⟨(R (R Z913 u84 84) u114 114),(R Z5066 u84 84),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1827,(R (R Z5872 u56 56) u120 120),Z1827,Z1827⟩,⟨Z2675,Z7090,Z2675,Z2675⟩⟩,⟨⟨Z334,(R Z4028 u114 114),Z334,Z334⟩,⟨Z1118,(R (R Z5244 u56 56) u120 120),Z1118,Z1118⟩,⟨(R u71 Z2007 71),(R Z6410 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2962 121),Z7398,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z555,(R Z4308 u90 90),Z555,Z555⟩,⟨(R u91 Z1375 91),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2255,Z6768,Z2255,Z2255⟩,⟨Z3333,Z7583,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4726 u56 56) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5707,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2444 107),Z6905,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3611,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z780 u14 14),(R (R Z4793 u90 90) u114 114),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1657,Z5752,Z1657,Z1657⟩,⟨(R Z2501 u108 108),(R Z6955 u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3822,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z980,(R (R Z5132 u84 84) u114 114),Z980,Z980⟩,⟨Z1893,Z6058,Z1893,Z1893⟩,⟨(R u117 Z2761 117),(R Z7168 u108 108),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4163 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1158 71),(R Z5302 u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2061,(R (R Z6554 u28 28) u108 108),Z2061,Z2061⟩,⟨(R (R Z3121 u108 108) u123 123),Z7486,(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩⟩,⟨⟨(R Z597 u108 108),(R (R Z4459 u56 56) u120 120),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z1472 u30 30),(R Z5566 u114 114),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2339,Z6807,Z2339,Z2339⟩,⟨Z3390,(R Z7646 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3656,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z804,Z4847,Z804,Z804⟩,⟨(R u98 Z1749 98),(R (R Z5786 u56 56) u120 120),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R Z2586 u34 34),(R Z6988 u108 108),(R Z2586 u34 34),(R Z2586 u34 34)⟩⟩,⟨⟨(R u78 Z293 78),Z3868,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u117 Z1053 117),(R (R Z5166 u84 84) u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1940,Z6190,Z1940,Z1940⟩,⟨Z2843,Z7227,Z2843,Z2843⟩⟩,⟨⟨Z456,Z4214,Z456,Z456⟩,⟨Z1203,(R Z5356 u90 90),Z1203,Z1203⟩,⟨(R u121 Z2119 121),Z6702,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3208 126),Z7515,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u78 Z680 78),Z4585,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1553,(R (R Z5635 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u126 Z2386 126),(R Z6841 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3447,(R Z7736 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3713,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z864,(R (R (R Z4891 u56 56) u114 114) u120 120),Z864,Z864⟩,⟨(R u107 Z1793 107),(R (R Z5844 u56 56) u120 120),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2655,(R Z7033 u108 108),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z321 71),(R Z3979 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1095,(R Z5198 u90 90),Z1095,Z1095⟩,⟨Z1974,(R Z6362 u28 28),Z1974,Z1974⟩,⟨(R u57 Z2941 57),Z7337,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R Z4268 u90 90),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R u121 Z1279 121),(R Z5381 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2185 u108 108),Z6746,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3293 126),Z7552,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u78 Z700 78),(R (R (R Z4684 u56 56) u114 114) u120 120),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1589,(R (R Z5684 u56 56) u120 120),Z1589,Z1589⟩,⟨Z2430,Z6890,Z2430,Z2430⟩,⟨Z3512,(R Z7792 u108 108),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z163,Z3756,Z163,Z163⟩,⟨Z917,(R Z5072 u84 84),Z917,Z917⟩,⟨Z1837,Z5962,Z1837,Z1837⟩,⟨Z2682,Z7102,Z2682,Z2682⟩⟩,⟨⟨(R u7 Z338 7),Z4046,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1124,Z5256,Z1124,Z1124⟩,⟨(R u71 Z2016 71),(R Z6435 u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7412,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z564,Z4375,Z564,Z564⟩,⟨(R u91 Z1384 91),(R (R Z5518 u56 56) u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2259,Z6781,Z2259,Z2259⟩,⟨Z3352,(R Z7590 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z733 71),(R Z4754 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1637,(R (R Z5714 u56 56) u120 120),Z1637,Z1637⟩,⟨Z2458,Z6920,Z2458,Z2458⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u78 Z787 78),Z4816,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z5766,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R Z2506 u108 108),Z6969,(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨Z247,Z3830,Z247,Z247⟩,⟨Z989,(R Z5141 u84 84),Z989,Z989⟩,⟨Z1899,Z6079,Z1899,Z1899⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7192 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4177 u56 56) u84 84) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1167 71),(R (R Z5311 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2074,Z6594,Z2074,Z2074⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7494,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z620 u14 14),Z4508,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1490,(R Z5576 u114 114),Z1490,Z1490⟩,⟨(R Z2346 u125 125),Z6813,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3422,(R Z7691 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3672,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z817 1),Z4858,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u98 Z1759 98) u114 114),(R (R Z5820 u56 56) u120 120),(R (R u98 Z1759 98) u114 114),(R (R u98 Z1759 98) u114 114)⟩,⟨Z2623,(R Z6996 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z305 7),Z3876,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u117 Z1062 117),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u98 Z1951 98),Z6294,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R Z2851 u53 53),(R (R Z7253 u28 28) u108 108),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z470,Z4228,Z470,Z470⟩,⟨Z1222,(R Z5363 u90 90),Z1222,Z1222⟩,⟨(R u121 Z2126 121),Z6718,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3231,Z7519,Z3231,Z3231⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4639 u56 56) u120 120),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R Z1574 u27 27),(R (R Z5644 u56 56) u120 120),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z6847 u28 28),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3471,(R (R Z7750 u28 28) u108 108),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3729,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z876,(R (R Z4901 u56 56) u120 120),Z876,Z876⟩,⟨(R u107 Z1805 107),Z5852,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2663 u123 123),Z7042,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u71 Z326 71),Z3997,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1103,(R Z5206 u90 90),Z1103,Z1103⟩,⟨(R u7 Z1986 7),Z6379,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2945 57),(R Z7356 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u107 (R u91 Z535 91) 107),(R Z4283 u90 90),(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5397 u90 90) u114 114),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u107 Z2233 107),Z6752,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3306 126),(R Z7561 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u78 Z704 78),(R Z4691 u114 114),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1594,Z5692,Z1594,Z1594⟩,⟨(R u107 Z2434 107),Z6895,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3522⟩⟩,⟨⟨⟨Z182,Z3762,Z182,Z182⟩,⟨(R Z941 u27 27),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u98 Z1845 98),Z5986,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z7108 u28 28),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4126 u84 84) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1128,(R Z5271 u114 114),Z1128,Z1128⟩,⟨(R u71 Z2022 71),Z6486,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7421,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z574,Z4391,Z574,Z574⟩,⟨(R (R u91 Z1392 91) u123 123),Z5532,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R Z2264 u43 43),Z6791,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3359,(R Z7594 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z742 71),(R Z4761 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1641,(R (R Z5729 u56 56) u120 120),Z1641,Z1641⟩,⟨Z2467,Z6926,Z2467,Z2467⟩,Z3568⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42381 ok42381)
